# NewfoundJSON for VS Code (`vscode-nfj`)

Lightweight editor support for NewfoundJSON (`.nfj`) and tab-stratified NewfoundJSON (`.nfjt`).

## Features

- **File associations & TextMate grammars** for `.nfj` and `.nfjt`, including highlighting for `--` comments, JSON escapes, `$`-prefixed higher-order bindings, uppercase globals/built-ins, `λ` binders, and illegal tabs after spaces in `.nfjt`.
- **Safe `[nfjt]` editor defaults**:
  - `"editor.insertSpaces": false` so pressing `Tab` inserts a literal stratification `\t`.
  - `"editor.renderWhitespace": "boundary"` so leading stratification tabs remain visible.
  - `"files.trimTrailingWhitespace": false` so tabs-only priming lines in `--to-tabs` output are never stripped on save.
- **Stratification-preserving `Enter` rules for `.nfjt`**: pressing `Enter` after `(` or `[` keeps the current line's exact `\t` prefix and appends `+2` spaces instead of inserting an extra `\t`.
- **CLI-backed diagnostics & commands**:
  - `NewfoundJSON: Check Current File (--check-only)` (also runs automatically on save when `nfj.checkOnSave` is enabled)
  - `NewfoundJSON: Convert .nfj to Tab Layout (--to-tabs)`
  - `NewfoundJSON: Expand Tab Layout to .nfj (--to-nfj)`
  - `NewfoundJSON: Infer Minimum Duplication Depth (nfj-depth --infer)`
  - `NewfoundJSON: Paste & Re-Align to Current Tab Column` (`Ctrl+Shift+V` / `Cmd+Shift+V` in `.nfjt` editors) — converts `.nfj` snippets or shifts `.nfjt` snippets to the cursor's active tab column via `nfj --paste-tabs COL` while preserving post-tab spaces.

## Local Development

Build the native CLI at the repository root (`./native/build.sh`), then launch VS Code with:

```sh
code --extensionDevelopmentPath=editors/vscode-nfj .
```

Or symlink/copy `editors/vscode-nfj` into `~/.vscode/extensions/vscode-nfj`.
