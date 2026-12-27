# NewfoundJSON for VS Code (`vscode-nfj`)

The extension supports braced NewfoundJSON (`.nfj`) and the optional tab layout (`.nfjt`).

Both grammars highlight `Keys`, `Join` and `Flatten` as built-ins. For example,
`<Join> [", ", <Keys> {"lon": 1, "fra": 2}]` gives `"lon, fra"`.
Use `<Flatten> [[1], [], [2, 3]]` as the entire result or the entire
right-hand side of a global definition. The file checker reports nested uses.
In braced files, semantic highlighting follows a user-defined `Keys`, `Join`
or `Flatten` from the end of its definition.

## Features

- **Braced syntax** (`.nfj`)
  - **Signed depth highlighting** tracks `{` and `}` (+1 and −1), and `<` and `>` (−1 and +1). Each high variable must have the same depth at its binder and uses. Negative depths are valid. Colours distinguish negative depths as a group, D0 through D3 individually and D4 or higher as a group.
  - **Live diagnostics** flag likely unbound high variables, duplicate pattern names and depth mismatches. This is an editor approximation. Run `--check-only` for the language checker.
  - **Indentation** adds four spaces after `{` and no additional spaces after `(` or `[`. Multi-line parentheses get optional scope guides (`nfj.decorateParenBlocks`).
  - **Format Document** and **Format on Save** call `nfj --fmt`, with a fallback to `NewfoundJSON.py --fmt`.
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
