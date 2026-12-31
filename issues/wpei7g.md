Tui.Input: the left and right arrows and the mouse's motions are inputs

Question: publish commit a835073fb4d5c574641419eb3eb5835b4795060b of branch `arrows-motions` (integrate into `main`, tag `pin/a835073fb4d5`, push)?
Options: publish it | drop the branch

Implemented and committed locally; the run of agent-deck issue 7 (http://127.0.0.1:3300/rofrol/agent-deck/issues/7) may not publish. `lake build` and `lake test` passed, and agent-deck's `lake test` passed with this tree as its dependency. `main` has moved on by queue commits only: a rebase gives a new commit, and the checks are run again on the one that gets tagged.

Consumers: agent-deck adapts and pins in its own issue; rr's `toKey` in `Viewer/View.lean` matches `Tui.Input` exhaustively, so it needs the new cases at its own next pin update, as its own item.
