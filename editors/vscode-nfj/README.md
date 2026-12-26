# NewfoundJSON for VS Code (`vscode-nfj`)

First-class editor support for braced stratified NewfoundJSON (`.nfj`) and optional tab-layout NewfoundJSON (`.nfjt`).

## Features

- **Braced Stratified `.nfj` (`Column = Stratum`)**:
  - **`4`-space `{ ... }` / `0`-shift `(` & `[` `Enter` rules**: pressing `Enter` after `{` indents `+4` spaces (`+1` stratum), while pressing `Enter` after `(` or `[` adds `+0` spaces (staying pinned to the active `4 * depth` stratum column).
  - **Single-pass Stratum Semantic Tokens (`D0`–`D4`)**: tracks `{`/`}` (`+1`/`-1`) and `<`/`>` (`-1`/`+1`) outside strings and `--` comments, coloring `$high` binders and uses by stratum depth (`D0`–`D4`) while distinguishing `low` Cantorian variables, `UPPER` globals, and built-ins, and flagging `$high` stratum mismatches immediately as you type.
  - **`0`-Shift `( ... )` Scope Rail Decorations**: renders subtle left-border scope rails on multi-line `( ... )` blocks (`nfj.decorateParenBlocks`).
  - **Format Document / Format on Save (`--fmt`)**: wires VS Code's standard `Format Document` (`Shift+Alt+F`) and `editor.formatOnSave` on `.nfj` files to `nfj --fmt` (with standalone `NewfoundJSON.py --fmt` fallback).
- **Optional `.nfjt` Tab-Layout Support**:
  - Preserves literal `\t` stratification (`"editor.insertSpaces": false`, `"editor.renderWhitespace": "boundary"`, `"files.trimTrailingWhitespace": false`) and `0`-shift `(` / `[` `Enter` rules.
  - `NewfoundJSON: Paste & Re-Align to Current Tab Column` (`Ctrl+Shift+V` / `Cmd+Shift+V` in `.nfjt` editors) via `nfj --paste-tabs COL`.
- **CLI-backed diagnostics & commands**:
  - `NewfoundJSON: Check Current File (--check-only)` (runs automatically on save when `nfj.checkOnSave` is enabled)
  - `NewfoundJSON: Format Braced .nfj (--fmt)`
  - `NewfoundJSON: Convert .nfj to Tab Layout (--to-tabs)`
  - `NewfoundJSON: Expand Tab Layout to .nfj (--to-nfj)`
  - `NewfoundJSON: Infer Minimum Duplication Depth (nfj-depth --infer)`

## Local Development

Build the native CLI at the repository root (`./native/build.sh`), then launch VS Code with:

```sh
code --extensionDevelopmentPath=editors/vscode-nfj .
```

Or symlink/copy `editors/vscode-nfj` into `~/.vscode/extensions/vscode-nfj`.
