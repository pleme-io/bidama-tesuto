# bidama-tesuto

tesuto (テスト): testing — the checks a test makes beyond `assert`: whether a function raises a kind of error, and a value compared with its stored snapshot

tesuto (テスト): a blue bidama: testing — the checks a test makes beyond `assert`

## Use

In a project's Bluefile:

```
source("bidama-tesuto", "github:pleme-io/bidama-tesuto", "bidamas")
```

Then run `blue lock .` and load it from a `.b` file:

```
use("tesuto", ...)
```

## Develop

```
nix flake check
BLUE_PATH=bidamas blue test bidamas/tesuto/tesuto.b
```

`nix flake update blue` takes a new blue.

## History

Split from pleme-io/blue's `bidamas/tesuto` with its history.
