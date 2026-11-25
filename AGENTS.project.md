# lean-tui's own rules for agents

- Everything is Lean: the library, its tests, its checks (`lake build`,
  `lake test`) and any helper or stand-in a test needs. No shell, bash, perl
  or Python files in this repository.
- The queue is `issues/ORDER` with one `issues/ID.md` per item, in rr's
  format: sections `## Next, in order`, `## Proposed`, `## Needs a decision`;
  one `ID TITLE` line per item, ID six characters of a-z and 2-7; the item's
  file starts with its title. It changes only through `rr2 issue
  add|move|edit|finish` (rr2's `lake -d <rr2> exe rr2 issue ...`), which takes
  the queue's lock and commits each change at once; never by hand or with
  `ad todo`, which edits without the lock. An agent rr2 runs on an item
  changes no file under `issues/`: rr2 finishes the item and adds its
  proposals.
- What the library offers, what is proved and the toolchain are in
  `README.md`; keep its module table and its list of theorems true when a
  module or a theorem changes.
- The one dependency is lean-posix (https://github.com/lean-utils/lean-posix, the
  owner's own POSIX bindings), pinned by commit in `lakefile.lean`; its
  modules' doc comments are its contract. A new pin must carry a
  `pin/<sha12>` tag in that repository (AGENTS.md, Rule 6). What lean-posix
  supports bounds this library's platforms: its kqueue calls make `Tui.Term`
  macOS/BSD only; the pure modules have no platform dependence.
- The API is what its consumers use and no more, and it may change; consumers
  pin it by commit (below), so a change of a public name or contract is
  followed by updating each consumer's pin in that consumer's own repository,
  through its own queue.

## Architecture map

- The core is the shared count of columns: `Tui/Width.lean` (`charWidth`,
  `cols`, `cut`, `spaces`). Every module that lays out text (Words, Rows,
  Seg and through it Frame and Widgets), and lean-markdown through
  `Tui.Words`, counts columns through it, so a change to `charWidth` changes
  every consumer's layout. Its `#guard` checks the binary search against a scan of the
  Unicode 17.0.0 East Asian Width ranges.
- `Tui/Words.lean` (imports Width): text whose characters carry the caller's
  attributes, broken between words (`Words.wrap`) or wherever the width is
  passed (`Words.hard`), and `Words.rows` / `Words.count`, the same rows of a
  `String` made and counted in a loop, with the theorems that they agree
  (`Words.rows_wrap`, `Words.count_wrap`, `Words.count_rows`,
  `Words.wrap_spec`, `Words.hard_spec`).
- `Tui/Rows.lean` (imports Width, Words): `wrap` and `rowsOf` (break
  wherever a row is full; `rowsOf_wrap`), and `Counted`, a viewport over many
  lines holding each line's row count as running totals and breaking only the
  lines on screen (`recount`, `lineOf`, `slice`, `rowsFrom`).
- `Tui/Seg.lean` (imports Width): `Color`, `Style`, `Seg`, a line's `width`,
  `fitLine` with its theorems. The library has no palette; a program names
  its own `Style`s.
- `Tui/Frame.lean` (imports Seg): `Size`, `Frame` and `Frame.toAnsi`, the
  bytes of a frame, writing a style only where it changes and no control
  character of the text.
- `Tui/Widgets.lean` (imports Seg): rows of a list, each exactly the width
  asked (`stateRow`, `bandRow`, `withTag`, `ellipsis`, `pad`) and the window
  over a list's rows (`windowFirst`, `centered`), with width theorems.
- `Tui/Input.lean` (imports nothing): `Input`, `InputState`, `decodeInput`,
  `readInput`: a terminal's bytes into keys and mouse inputs, a sequence cut
  by a read handed back as pending bytes, with no timer.
- `Tui.lean` imports the pure modules above; it does not import `Tui.Term`.
- `Tui/Term.lean` (imports `Posix`, Frame): the terminal session, the only
  module that does I/O: `isTerminal`, `guardSignals`, `enter`, `restore`,
  `handOver`, `cancelHandOver`, `resume`, `size`, `watch`, `read`. Allowed dependency directions: the pure modules
  never import `Tui.Term` or `Posix`; `Tui.Term` may import the pure ones.
- Tests: `Tests/Main.lean`, the `tests` executable (`lake test`), which
  imports `Tui` only.

## Trust, effects and privileged operations

- The pure modules do no I/O. `Input` decodes untrusted bytes from the
  terminal; `decodeInput` is a total function (structural recursion, no
  `partial`) and turns a sequence it does not know into no input.
  `Frame.toAnsi`, by its docstring, keeps the text's control characters from
  reaching the terminal; what reaches the terminal otherwise is the program's own
  styles.
- `Tui.Term` changes process-wide state through lean-posix's C, by number
  (meanings as `Tui/Term.lean`'s docstrings state lean-posix's contract):
  `Posix.termCtl` 0 (enter raw mode, the alternate screen, SGR mouse
  reports), 1000 (restore), 1001 (signal handlers that restore before the
  process ends; SIGCONT ignored), 1002 (resume a handed-over terminal), 1003
  (put the terminal as found into the environment for a new build run by
  `Posix.execResume`), 1004 (take that back). The state of the session (found,
  entered, handed over) lives in lean-posix's C, not in a Lean type. It also
  reads stdin (`Posix.read 0 4096`), the window size
  (`Posix.winSize`) and registers stdin and SIGWINCH on a caller's kqueue
  (`Posix.kqSetup`, reported by `Posix.kqWait` as 1 and 2).
- No processes are started here; `exec` belongs to the program that uses
  `handOver`. No files, network or secrets.
- Uncertain: lean-tui's own checks do not exercise `Tui.Term`; it is checked
  only on a pty by its consumers (rr's tests) and lean-posix's own tests
  check `termCtl`.

## Consumers

Pinned by commit, each in its own `lakefile.lean`:

- rr (https://github.com/rofrol/rr): `require «lean-tui»` in its
  `lakefile.lean`, for rrtuilean, its terminal viewer, which uses
  `Tui.Term` too.
- lean-markdown (https://github.com/lean-utils/lean-markdown): `require
  «lean-tui»` in its `lakefile.lean`, the pure modules only, so a Markdown
  page and the viewer count columns the same; rr pins lean-markdown too.
- rr2 does not depend on lean-tui (it pins only lean-posix).

## Checks

- `lake build`: the library, with every theorem checked. No `sorry`
  occurs in the sources (a `sorry` would only warn, so check for it).
- `lake test`: the tests of `Tests/Main.lean`.

## Types for lifecycles and invariants (Lean)

Source: the principles of Guyingjie's post "Thinking in types"
(https://x.com/guyingjie129/status/2116885870049714505), as rr's
`docs/types.md` applied them. The rules below are normative; the post is not
required reading.

- Think in algebraic data types, not state diagrams: a lifecycle is a sum
  whose constructors carry only the data valid in that phase (no bag of
  flags and Options), as `InputState` does for the decoder; decisions are
  pure functions (`State → Input → State × outputs`), effects done by a thin
  IO shell, as `Tui.Term` is for the pure modules.
- Make illegal states unrepresentable where the type says it plainly;
  otherwise state the guarantee as a theorem next to the function, its
  docstring saying what it guarantees and what it assumes (about the
  terminal or the OS, where it touches them). A contract kept only in a
  docstring is a candidate for a type or a theorem. Tests cover what neither
  reaches (the terminal, lean-posix's C) and that the model reaches its
  states (no vacuous theorems).
- This refines AGENTS.md Rule 4: an inductive with payloads is its "explicit
  state type"; a transition the type rules out needs no rejection test.
- Theorem statements and the definitions they rest on are the owner's
  decision; never weaken one to make a proof pass. `README.md`, "What is
  proved", lists them.
- Not for linear, single-owner or ephemeral code, nor for parsing at the I/O
  boundary: a plain function or enum is enough there.
