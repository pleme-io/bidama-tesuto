@moduledoc """
tansaku (探索) — exploration: every state a machine can reach, checked, with the shortest path to the first broken claim.

A machine is a map: `start`, the states it may begin in; `moves`, the messages
that may arrive in a state; and `step`, which takes a message and a state and
answers the next state, or nil when the message is not legal there. `step` has
a server's handler shape, so the handler a program ships is the one explored:
there is no second model to keep true. `always` names claims that hold in every
state, and `sometimes` names claims that some state must meet, so a claim that
is never exercised cannot pass in silence. `eventually` names promises, each
`[name, from, to]`: once a state meets `from`, every run goes on to one that
meets `to`. `fair` lists tests of a message; a message that stays legal and
passes one is not put off forever.

A verdict never rounds up: `:proved` needs every reachable state, a stop at a
bound is `:bounded`, and a machine that claims nothing is `:unknown`.

    explore({start: [0], moves: (_s) -> [:up], step: (_m, s) -> (s + 1) % 3, always: [["small", (s) -> s < 3]]}, {})[:verdict] #=> :proved
"""

use("gurafu", %i[graph scc])
use("moji", [:checked])
use("ran", %i[seeds take_ints])
use("retsu", %i[first is_empty push size update_at])

@doc """
state_key: the one text of a state, its blue literal; two states share it exactly when they are written the same.

    state_key({b: 1, a: "1"}) == state_key({a: "1", b: 1}) #=> true
"""
def state_key(state)
  to_s([state])
end

@doc """
broken_claim: the name of the first claim a state does not meet, or nil when it meets them all.

    broken_claim([["small", (s) -> s < 3], ["even", (s) -> s % 2 == 0]], 5) #=> "small"
"""
def broken_claim(claims, state)
  broken = filter((c) -> not c[1](state), claims or [])
  if not is_empty(broken)
    first(first(broken))
  end
end

@doc """
path_to: the steps from a start state to the state under a key, oldest first, each the message taken and the state it gave; the first step's message is nil.

    path_to({"[0]" => {state: 0}}, "[0]") #=> [{message: nil, state: 0}]
"""
def path_to(seen, key)
  walk_back(seen, key, [])
end

def walk_back(seen, key, acc)
  here = get(seen, key)
  steps = cons({message: here[:message], state: here[:state]}, acc)
  if here[:from].nil?
    steps
  else
    walk_back(seen, here[:from], steps)
  end
end

def found(w, key, claim, why)
  assoc(w, :found, {claim:, why:, trace: path_to(w[:seen], key)})
end

def met(w, m, state)
  reduce(
    fn(acc, c)
      if get(acc, first(c)) or not c[1](state)
        acc
      else
        assoc(acc, first(c), true)
      end
    end,
    w[:met],
    m[:sometimes] or []
  )
end

def admit(m, w, state, from, message)
  key = state_key(state)
  if get(w[:seen], key) != nil
    w
  elsif w[:states] >= w[:limit]
    assoc(w, :stopped, :states)
  else
    grown = {
      **w,
      seen: assoc(w[:seen], key, {state:, from:, message:}),
      states: w[:states] + 1,
      frontier: push(w[:frontier], key),
      met: met(w, m, state)
    }
    claim = broken_claim(m[:always], state)
    if claim.nil?
      grown
    else
      found(grown, key, claim, "a reachable state breaks it")
    end
  end
end

def take_step(m, w, key, message)
  if w[:found] != nil or w[:stopped] != nil
    w
  else
    take_legal(m, w, key, message)
  end
end

def take_legal(m, w, key, message)
  next = m[:step](message, get(w[:seen], key)[:state])
  if next.nil?
    w
  else
    went = push(get(w[:out], key) or [], {message:, to: state_key(next)})
    walked = {
      **w,
      edges: w[:edges] + 1,
      moved: true,
      out: assoc(w[:out], key, went)
    }
    admit(m, walked, next, key, message)
  end
rescue e
  raised_at(w, key, message, e)
end

def raised_at(w, key, message, e)
  broken = found(w, key, "step", "it raised #{to_s(e.kind)}: #{e.message}")
  hit = broken[:found]
  last_step = {message:, state: nil}
  assoc(broken, :found, assoc(hit, :trace, push(hit[:trace], last_step)))
end

def expand(m, w, key, deadlock)
  if w[:found] != nil or w[:stopped] != nil
    w
  else
    after = reduce(
      (acc, message) -> take_step(m, acc, key, message),
      assoc(w, :moved, false),
      m[:moves](get(w[:seen], key)[:state])
    )
    if after[:moved] or after[:found] != nil or deadlock != :refused
      after
    else
      found(after, key, "deadlock", "no message is legal here")
    end
  end
end

def layers_of(m, w, depth, opts)
  if w[:found] != nil or w[:stopped] != nil or is_empty(w[:frontier])
    assoc(w, :depth, depth)
  elsif depth == opts[:depth]
    {**w, depth:, stopped: :depth}
  else
    after = reduce(
      (acc, key) -> expand(m, acc, key, opts[:deadlock]),
      assoc(w, :frontier, []),
      w[:frontier]
    )
    layers_of(m, after, depth + 1, opts)
  end
end

@doc """
explore: every state a machine reaches, breadth first, as an outcome that never raises for a broken claim. `verdict` is `:proved`, `:bounded`, `:violated` or `:unknown`, with `claim`, `why` and the shortest `trace` for a violation, and the `states`, `edges` and `depth` walked. Options: `states`, the most states to hold (100000); `depth`, the most messages in a row (no bound); `deadlock: :refused`, which makes a state with no legal message a violation.

    explore({start: [0], moves: (_s) -> [:up], step: (_m, s) -> s + 1, always: [["small", (s) -> s < 3]]}, {})[:claim] #=> "small"
"""
def explore(machine, opts)
  checked(opts, %i[states depth deadlock])
  empty = {
    seen: {},
    out: {},
    states: 0,
    edges: 0,
    frontier: [],
    met: {},
    found: nil,
    stopped: nil,
    moved: false,
    limit: opts[:states] or 100_000
  }
  begun = reduce(
    fn(acc, s)
      if acc[:found] != nil
        acc
      else
        admit(machine, acc, s, nil, nil)
      end
    end,
    empty,
    machine[:start]
  )
  outcome(machine, layers_of(machine, begun, 0, opts), opts)
end

def unmet(machine, w)
  filter(
    (name) -> get(w[:met], name).nil?,
    map(first, machine[:sometimes] or [])
  )
end

def claims_nothing?(machine, opts)
  is_empty(machine[:always] or []) and
    is_empty(machine[:sometimes] or []) and
    is_empty(machine[:eventually] or []) and
    opts[:deadlock] != :refused
end

def outcome(machine, w, opts)
  walked = {
    states: w[:states],
    edges: w[:edges],
    depth: w[:depth],
    claim: nil,
    why: nil,
    trace: [],
    cycle: []
  }
  missing = unmet(machine, w)
  if w[:found] != nil
    {**walked, **w[:found], verdict: :violated}
  elsif w[:states] == 0
    {**walked, verdict: :unknown, why: "the machine has no start state"}
  elsif w[:stopped] != nil
    {
      **walked,
      verdict: :bounded,
      why: "stopped at the #{to_s(w[:stopped])} bound"
    }
  elsif not is_empty(missing)
    {
      **walked,
      verdict: :violated,
      claim: first(missing),
      why: "no reachable state meets it"
    }
  elsif claims_nothing?(machine, opts)
    {**walked, verdict: :unknown, why: "the machine claims nothing"}
  else
    settle_later(machine, w, walked)
  end
end

def settle_later(machine, w, walked)
  broken = filter(
    (late) -> late != nil,
    map((p) -> never_comes(machine, w, p), machine[:eventually] or [])
  )
  if is_empty(broken)
    {**walked, verdict: :proved}
  else
    {**walked, **first(broken), verdict: :violated}
  end
end

def never_comes(machine, w, promise)
  waits = (key) -> not promise[2](get(w[:seen], key)[:state])
  owed = filter(
    (key) -> waits(key) and promise[1](get(w[:seen], key)[:state]),
    map(first, map_entries(w[:seen]))
  )
  begun = reduce(
    fn(acc, key)
      assoc(
        acc,
        key,
        {state: get(w[:seen], key)[:state], from: nil, message: nil}
      )
    end,
    {},
    owed
  )
  waiting = wait_on(w, waits, owed, begun)
  stuck = filter(
    (key) -> is_empty(get(w[:out], key) or []),
    map(first, map_entries(waiting))
  )
  if not is_empty(stuck)
    late(w, waiting, promise, [first(stuck)], "it can stop before this holds")
  else
    loops = filter(
      (part) -> stays?(machine, w, part),
      scc(waiting_graph(w, waiting))
    )
    if not is_empty(loops)
      late(
        w,
        waiting,
        promise,
        first(loops),
        "it can go round forever before this holds"
      )
    end
  end
end

def wait_on(w, waits, frontier, waiting)
  if is_empty(frontier)
    waiting
  else
    grown = reduce(
      fn(acc, key)
        reduce(
          fn(inner, edge)
            if get(inner[:waiting], edge[:to]) != nil or not waits(edge[:to])
              inner
            else
              arrived = {
                state: get(w[:seen], edge[:to])[:state],
                from: key,
                message: edge[:message]
              }
              {
                next: push(inner[:next], edge[:to]),
                waiting: assoc(inner[:waiting], edge[:to], arrived)
              }
            end
          end,
          acc,
          get(w[:out], key) or []
        )
      end,
      {next: [], waiting:},
      frontier
    )
    wait_on(w, waits, grown[:next], grown[:waiting])
  end
end

def waiting_graph(w, waiting)
  keys = map(first, map_entries(waiting))
  edges = retsu::flat_map(
    keys,
    fn(key)
      map(
        (edge) -> [key, edge[:to]],
        filter((edge) -> get(waiting, edge[:to]) != nil, get(w[:out], key))
      )
    end
  )
  graph(edges, {nodes: keys})
end

def stays?(machine, w, part)
  inside = reduce((acc, key) -> assoc(acc, key, true), {}, part)
  kept = retsu::flat_map(
    part,
    (key) -> filter((e) -> get(inside, e[:to]) != nil, get(w[:out], key))
  )
  unfair = filter(
    fn(claim)
      taken = filter((e) -> claim(e[:message]), kept)
      idle = filter(
        (key) -> is_empty(filter((e) -> claim(e[:message]), get(w[:out], key))),
        part
      )
      is_empty(taken) and is_empty(idle)
    end,
    machine[:fair] or []
  )
  not is_empty(kept) and is_empty(unfair)
end

def late(w, waiting, promise, part, why)
  tail = path_to(waiting, first(part))
  source = state_key(first(tail)[:state])
  {
    claim: first(promise),
    why:,
    trace: append(path_to(w[:seen], source), drop(1, tail)),
    cycle: map((key) -> get(w[:seen], key)[:state], part)
  }
end

@doc """
outcome_text: an outcome as a person reads it: the verdict and what was walked, then the shortest trace, one message a line.

    outcome_text(explore({start: [], moves: (_s) -> [], step: (_m, s) -> s}, {})) #=> "unknown: the machine has no start state (0 states, 0 edges, depth 0)"
"""
def outcome_text(o)
  said = filter((t) -> t != nil, [o[:claim], o[:why]])
  head = join(cons(to_s(o[:verdict]), said), ": ")
  walked = "(#{o[:states]} states, #{o[:edges]} edges, depth #{o[:depth]})"
  join(cons("#{head} #{walked}", map(step_text, o[:trace])), line_break)
end

def step_text(s)
  if s[:message].nil?
    "  start #{state_key(s[:state])}"
  else
    "  #{state_key(s[:message])} -> #{state_key(s[:state])}"
  end
end

@doc """
prove: explore as an assertion: the outcome when it is `:proved`, else an `:unproved` error whose message is the outcome's text and whose data is the outcome.

    prove({start: [0], moves: (_s) -> [], step: (_m, s) -> s, always: [["zero", (s) -> s == 0]]}, {})[:states] #=> 1
"""
def prove(machine, opts)
  o = explore(machine, opts)
  if o[:verdict] != :proved
    raise(:unproved, outcome_text(o), {data: o})
  end
  o
end

@doc """
messages: the messages of an outcome's trace in order, ready to send to the real server.

    messages({trace: [{message: nil, state: 0}, {message: :up, state: 1}]}) #=> [:up]
"""
def messages(o)
  filter((m) -> m != nil, map((s) -> s[:message], o[:trace]))
end

@doc """
linearizable: whether some one-at-a-time order of a recorded history explains every answer in it, as an outcome of explore. A call is `{message:, answer:, from:, to:}`, with the times it began and returned; `to: nil` is a call that never returned, which may or may not have happened (it can always be placed last). `step` takes a message and a state and answers `[answer, next state]`.

    linearizable([{message: :get, answer: 0, from: 0, to: 1}], 0, (_m, s) -> [s, s])[:verdict] #=> :proved
"""
def linearizable(history, start, step)
  numbered = map((i) -> assoc(history[i], :n, i), range(0, size(history)))
  backwards = filter((c) -> c[:to] != nil and c[:to] < c[:from], numbered)
  if not is_empty(backwards)
    raise(:bad_history, "call #{first(backwards)[:n]} returned before it began")
  end
  explore(
    {
      start: [{state: start, left: map((c) -> c[:n], numbered)}],
      moves: (s) -> could_be_next(numbered, s[:left]),
      step: (n, s) -> placed_next(history[n], n, s, step),
      sometimes: [
        ["one order explains every answer", (s) -> is_empty(s[:left])]
      ]
    },
    {}
  )
end

@doc """
linearizable_by: linearizable for a history over many things at once, such as the keys of a store: `key` names the thing a message is about, and each one's calls are ordered alone, from its own `start`. A history over independent things is linearizable exactly when each part is, so a long one stays cheap. The outcome is the first part that fails, with the thing it is about in `key`, or the whole walked together.

    linearizable_by((m) -> m[1], [{message: [:get, "a"], answer: 0, from: 0, to: 1}], 0, (_m, s) -> [s, s])[:verdict] #=> :proved
"""
def linearizable_by(key, history, start, step)
  names = distinct(map((c) -> key(c[:message]), history))
  parts = map(
    fn(name)
      assoc(
        linearizable(
          filter((c) -> key(c[:message]) == name, history),
          start,
          step
        ),
        :key,
        name
      )
    end,
    names
  )
  broken = filter((o) -> o[:verdict] != :proved, parts)
  if is_empty(broken)
    whole = linearizable([], start, step)
    reduce(
      fn(acc, o)
        {
          **acc,
          states: acc[:states] + o[:states],
          edges: acc[:edges] + o[:edges],
          depth: blue::max(acc[:depth], o[:depth])
        }
      end,
      {**whole, key: nil},
      parts
    )
  else
    first(broken)
  end
end

def could_be_next(numbered, left)
  open = filter((c) -> member?(c[:n], left), numbered)
  ends = map((c) -> c[:to], filter((c) -> c[:to] != nil, open))
  first_end = reduce(blue::min, first(ends), ends)
  map(
    (c) -> c[:n],
    filter((c) -> first_end.nil? or c[:from] <= first_end, open)
  )
end

def placed_next(call, n, s, step)
  went = step(call[:message], s[:state])
  if call[:to].nil? or went[0] == call[:answer]
    {state: went[1], left: filter((m) -> m != n, s[:left])}
  end
end

def peterson(m, s)
  who = m[1]
  other = 1 - who
  if m[0] == :want and s[:pc][who] == 0
    {**s, pc: update_at(s[:pc], who, 1), flag: update_at(s[:flag], who, true)}
  elsif m[0] == :yield and s[:pc][who] == 1
    {**s, pc: update_at(s[:pc], who, 2), turn: other}
  else
    peterson_enter(m, s, who, other)
  end
end

def peterson_enter(m, s, who, other)
  free = not s[:flag][other] or s[:turn] == who
  if m[0] == :enter and s[:pc][who] == 2 and free
    {**s, pc: update_at(s[:pc], who, 3)}
  elsif m[0] == :leave and s[:pc][who] == 3
    {**s, pc: update_at(s[:pc], who, 0), flag: update_at(s[:flag], who, false)}
  end
end

def lock_machine(step)
  words = %i[want yield enter leave]
  {
    start: [{pc: [0, 0], flag: [false, false], turn: 0}],
    moves: (_s) -> append(map((w) -> [w, 0], words), map((w) -> [w, 1], words)),
    step:,
    always: [["one holder", (s) -> s[:pc] != [3, 3]]],
    sometimes: [
      ["zero holds", (s) -> s[:pc][0] == 3],
      ["one holds", (s) -> s[:pc][1] == 3]
    ]
  }
end

def rude(m, s)
  peterson(m, {**s, flag: [false, false]})
end

test "Peterson's lock is proved over every state, with no deadlock"
  o = prove(lock_machine(peterson), {deadlock: :refused})
  assert o[:verdict] == :proved
  assert o[:edges] > o[:states]
end

test "a lock that ignores the other's flag is refuted by a shortest trace that replays on the same step"
  o = explore(lock_machine(rude), {})
  assert o[:verdict] == :violated
  assert o[:claim] == "one holder"
  assert size(messages(o)) == 6
  start = first(o[:trace])[:state]
  assert reduce((s, m) -> rude(m, s), start, messages(o))[:pc] == [3, 3]
end

test "a machine with no start, or with no claim, is unknown and never proved"
  idle = {start: [], moves: (_s) -> [], step: (_m, s) -> s}
  assert explore(idle, {})[:verdict] == :unknown
  assert explore({**idle, start: [0]}, {})[:verdict] == :unknown
end

test "a walk stopped at a bound is bounded, and a broken claim past the bound is not called proved"
  up = {
    start: [0],
    moves: (_s) -> [:up],
    step: (_m, s) -> s + 1,
    always: [["under ten", (s) -> s < 10]]
  }
  assert explore(up, {states: 5})[:verdict] == :bounded
  assert explore(up, {depth: 5})[:verdict] == :bounded
  assert explore(up, {depth: 5})[:states] == 6
  hit = explore(up, {})
  assert hit[:verdict] == :violated
  assert size(messages(hit)) == 10
end

test "a deadlock is a violation only when it is refused"
  stop = {
    start: [0],
    moves: (_s) -> [:up],
    step: fn(_m, s)
      if s < 2
        s + 1
      end
    end,
    always: [["small", (s) -> s < 3]]
  }
  assert explore(stop, {})[:verdict] == :proved
  o = explore(stop, {deadlock: :refused})
  assert o[:claim] == "deadlock"
  assert messages(o) == %i[up up]
end

test "a sometimes claim no state meets is a violation, so a pass is never vacuous"
  still = {
    start: [0],
    moves: (_s) -> [],
    step: (_m, s) -> s,
    sometimes: [["moves", (s) -> s > 0]]
  }
  o = explore(still, {})
  assert o[:verdict] == :violated
  assert o[:claim] == "moves"
end

test "a step that raises is a violation naming the message that did it"
  o = explore(
    {
      start: [2],
      moves: (_s) -> [:down],
      step: fn(_m, s)
        if s == 0
          raise(:empty, "nothing left")
        end
        s - 1
      end,
      always: [["counted", (s) -> s >= 0]]
    },
    {}
  )
  assert o[:verdict] == :violated
  assert o[:why] == "it raised empty: nothing left"
  assert messages(o) == %i[down down down]
end

test "prove raises the shortest trace as its message, and a misspelt option is refused"
  up = {
    start: [0],
    moves: (_s) -> [:up],
    step: (_m, s) -> s + 1,
    always: [["under two", (s) -> s < 2]]
  }
  e = begin
    prove(up, {})
  rescue err
    err
  end
  assert e.kind == :unproved
  assert contains?(e.message, "[:up] -> [2]")
  assert (explore(up, {state: 5}) rescue :refused) == :refused
end

test "Peterson's lock serves whoever asks, and an idle side only when it keeps moving"
  held = (s) -> s[:pc][0] == 3
  asked = [["asker served", (s) -> s[:pc][0] == 1, held]]
  idle = [["idle side served", (s) -> s[:pc][0] == 0, held]]
  lock = lock_machine(peterson)
  assert explore({**lock, eventually: asked}, {})[:verdict] == :proved
  stalled = explore({**lock, eventually: idle}, {})
  assert stalled[:verdict] == :violated
  assert stalled[:claim] == "idle side served"
  assert is_empty(filter(held, stalled[:cycle]))
  moving = [(m) -> m[1] == 0]
  assert explore({**lock, eventually: idle, fair: moving}, {})[:verdict] ==
    :proved
end

test "a promise is broken by a run that stops first, and its trace never meets the promise on the way"
  walk = {
    start: [0],
    moves: (_s) -> %i[up jump],
    step: fn(m, s)
      if m == :up and s < 3
        s + 1
      elsif m == :jump and s == 1
        9
      end
    end,
    eventually: [["three", (s) -> s == 0, (s) -> s == 3]]
  }
  o = explore(walk, {})
  assert o[:claim] == "three"
  assert messages(o) == %i[up jump]
  assert map((s) -> s[:state], o[:trace]) == [0, 1, 9]
  assert explore({**walk, moves: (_s) -> [:up]}, {})[:verdict] == :proved
end

test "a promise nothing owes is kept, and one past a bound is not called proved"
  up = {
    start: [0],
    moves: (_s) -> [:up],
    step: (_m, s) -> s + 1,
    eventually: [["far", (s) -> s == 0, (s) -> s == 50]]
  }
  assert explore(up, {states: 10})[:verdict] == :bounded
  round = {**up, step: (_m, s) -> (s + 1) % 4}
  assert explore(round, {})[:verdict] == :violated
  owed = [["never owed", (s) -> s == 7, (_s) -> false]]
  assert explore({**round, eventually: owed}, {})[:verdict] == :proved
end

def register(m, s)
  if m == :get
    [s, s]
  else
    [:ok, m[1]]
  end
end

def orders(xs)
  if is_empty(xs)
    [[]]
  else
    retsu::flat_map(
      range(0, size(xs)),
      fn(i)
        map(
          (tail) -> cons(xs[i], tail),
          orders(append(take(i, xs), drop(i + 1, xs)))
        )
      end
    )
  end
end

def explains?(order)
  walked = reduce(
    fn(acc, c)
      went = register(c[:message], acc[:state])
      in_time = acc[:latest] <= c[:to]
      {
        state: went[1],
        latest: blue::max(acc[:latest], c[:from]),
        ok: acc[:ok] and in_time and went[0] == c[:answer]
      }
    end,
    {state: 0, latest: 0, ok: true},
    order
  )
  walked[:ok]
end

test "an empty history is linearizable, and a stale read is not"
  assert linearizable([], 0, register)[:verdict] == :proved
  wrote = {message: [:put, 1], answer: :ok, from: 0, to: 1}
  stale = {message: :get, answer: 0, from: 2, to: 3}
  assert linearizable([wrote, stale], 0, register)[:verdict] == :violated
  assert linearizable([wrote, {**stale, from: 1}], 0, register)[:verdict] ==
    :proved
  assert linearizable([wrote, {**stale, answer: 1}], 0, register)[:verdict] ==
    :proved
end

test "a call that never returned may have happened, and need not have"
  lost = {message: [:put, 1], answer: nil, from: 0, to: nil}
  read = {message: :get, answer: 0, from: 5, to: 6}
  assert linearizable([lost, read], 0, register)[:verdict] == :proved
  seen = {**read, answer: 1}
  assert linearizable([lost, seen], 0, register)[:verdict] == :proved
  assert linearizable([lost, {**read, answer: 2}], 0, register)[:verdict] ==
    :violated
end

test "linearizable agrees with trying every order, on 60 seeded histories of both kinds"
  histories = map(
    fn(seed)
      draws = map((d) -> floor(d / 64), take_ints(seed, 1_000_000, 16))
      map(
        fn(i)
          from = draws[i] % 6
          to = from + draws[i + 4] % 4
          if draws[i + 8] % 2 == 0
            {message: [:put, draws[i + 12] % 2], answer: :ok, from:, to:}
          else
            {message: :get, answer: draws[i + 12] % 2, from:, to:}
          end
        end,
        range(0, 4)
      )
    end,
    seeds(5, 60)
  )
  brute = map((h) -> not is_empty(filter(explains?, orders(h))), histories)
  mine = map(
    (h) -> linearizable(h, 0, register)[:verdict] == :proved,
    histories
  )
  assert mine == brute
  assert member?(true, brute) and member?(false, brute)
end

test "a history whose call returns before it began is refused"
  bad = [{message: :get, answer: 0, from: 3, to: 1}]
  refused = begin
    linearizable(bad, 0, register)
  rescue e
    e.kind
  end
  assert refused == :bad_history
end

test "the first start state that breaks a claim is the one reported"
  still = {
    moves: (_s) -> [],
    step: (_m, s) -> s,
    always: [["small", (s) -> s < 3]]
  }
  o = explore({**still, start: [1, 7, 9]}, {})
  assert o[:claim] == "small"
  assert o[:trace] == [{message: nil, state: 7}]
  assert o[:states] == 2
end

def store(m, s)
  if m[0] == :get
    [s, s]
  else
    [:ok, m[2]]
  end
end

def whole_store(m, s)
  went = store(m, get(s, m[1]) or 0)
  [went[0], assoc(s, m[1], went[1])]
end

test "linearizable_by an empty history is proved, and one stale key is named among good ones"
  by = (m) -> m[1]
  assert linearizable_by(by, [], 0, store)[:verdict] == :proved
  wrote = (k, at) -> {message: [:put, k, 1], answer: :ok, from: at, to: at + 1}
  read = (k, v, at) -> {message: [:get, k], answer: v, from: at, to: at + 1}
  good = [wrote("a", 0), wrote("b", 0), read("a", 1, 2)]
  assert get(
    linearizable_by(by, append(good, [read("b", 1, 2)]), 0, store),
    :verdict
  ) == :proved
  o = linearizable_by(by, append(good, [read("b", 0, 2)]), 0, store)
  assert o[:verdict] == :violated
  assert o[:key] == "b"
end

test "linearizable_by agrees with ordering the whole store at once, on 60 seeded histories of both kinds"
  histories = map(
    fn(seed)
      draws = map((d) -> floor(d / 64), take_ints(seed, 1_000_000, 25))
      map(
        fn(i)
          from = draws[i] % 8
          to = from + draws[i + 5] % 4
          name = "k#{draws[i + 10] % 2}"
          if draws[i + 15] % 2 == 0
            {message: [:put, name, draws[i + 20] % 2], answer: :ok, from:, to:}
          else
            {message: [:get, name], answer: draws[i + 20] % 2, from:, to:}
          end
        end,
        range(0, 5)
      )
    end,
    seeds(9, 60)
  )
  whole = map(
    (h) -> linearizable(h, {}, whole_store)[:verdict] == :proved,
    histories
  )
  parts = map(
    (h) -> linearizable_by((m) -> m[1], h, 0, store)[:verdict] == :proved,
    histories
  )
  assert parts == whole
  assert member?(true, whole) and member?(false, whole)
end
