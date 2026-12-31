Tui.Input: the left and right arrows and the mouse's motions are inputs

Asked for by the owner in agent-deck, http://127.0.0.1:3300/rofrol/agent-deck/issues/7: agent-deck's `AgentDeck/Keys.lean` decodes these two kinds itself because `Tui.readInput` at pin 4a7495ce7070 gives nothing for them.

Do: add to `Tui.Input` the constructors `left`, `right` and `motion (button : Option Nat) (col row : Nat)` (`none` when no button is held); decode CSI and SS3 `C`/`D` and SGR motion reports; update the module's documentation, `README.md` and `Tests/Main.lean`.

Consumers: agent-deck adapts and pins in its issue 7; rr's `toKey` in `Viewer/View.lean` matches `Tui.Input` exhaustively, so it needs the new cases at its own next pin update, as its own item.

Checks: `lake build`, `lake test`; agent-deck's `lake test` with the candidate as the dependency.
