import Lake
open Lake DSL

package «lean-tui»

/-- The raw terminal of `Tui.Term`, the user's own library, pinned by commit. -/
require «lean-posix» from git "https://github.com/lean-utils/lean-posix" @ "3cfa0929624d80fa00d64a38157df3fc2dd921e7"

/-- The library: `Tui` and its pure modules, and `Tui.Term`, the only one that
does I/O, which `Tui` does not import. -/
@[default_target]
lean_lib Tui where
  globs := #[.andSubmodules `Tui]

/-- `lake test`: the decoder and the layout against examples and their laws. -/
@[test_driver]
lean_exe tests where
  srcDir := "Tests"
  root := `Main
