import Posix
import Tui.Frame

/-!
# The terminal session

A full-screen program's terminal at stdin and stdout, through lean-posix's
`Posix.termCtl`, which holds the terminal as found and puts it back however the
program ends: on its own, on an error, and on every signal that ends a process and
can be caught. The terminal can also be handed, as found, to a new build of the
program that it executes in the same process (`Posix.execResume`).

This is the one module of the library that does I/O; the others are pure.

A program that watches its keys on a kqueue registers stdin there only once the
terminal is raw: on macOS, keys typed before wait as a partial line of the
canonical queue, which turning ICANON off makes readable without waking a kevent
registered before; one registered after reports them at once.
-/

namespace Tui.Term

/-- Whether stdin and stdout are both a terminal. -/
def isTerminal : IO Bool := do
  return (← Posix.isatty 0) && (← Posix.isatty 1)

/-- Makes every signal that ends a process and can be caught restore the terminal
before it ends the process, and ignores SIGCONT. Call it before `enter`. -/
def guardSignals : IO Unit := discard <| Posix.termCtl 1001

/-- Enters the full screen (the alternate screen, no cursor, no autowrap,
cleared) in raw mode with SGR mouse reports; false when stdin is no terminal. -/
def enter : IO Bool := return (← Posix.termCtl 0) == 0

/-- Leaves the full screen and puts the terminal back as found; nothing when it
was not entered. -/
def restore : IO Unit := discard <| Posix.termCtl 1000

/-- Puts the terminal as found into the environment, for the new build about to
be executed in this process; false when the full screen was not entered. -/
def handOver : IO Bool := return (← Posix.termCtl 1003) == 0

/-- Takes back what `handOver` put into the environment, when the new build did
not start. -/
def cancelHandOver : IO Unit := discard <| Posix.termCtl 1004

/-- In the new build, takes the terminal as the last build found it, the full
screen being entered already, so nothing is written and nothing cleared; false
when no terminal was handed over. -/
def resume : IO Bool := return (← Posix.termCtl 1002) == 0

/-- The terminal's size. -/
def size : IO Size := do
  let (rows, cols) ← Posix.winSize
  return ⟨rows.toNat, cols.toNat⟩

/-- Watches stdin for input and the window for a new size on the kqueue `kq`
(`Posix.kqOpen`): `Posix.kqWait` reports them as 1 and 2. -/
def watch (kq : UInt32) : IO Unit := Posix.kqSetup kq

/-- What the terminal sent, at most 4096 bytes, waiting for some; empty when the
terminal is gone. -/
def read : IO ByteArray := Posix.read 0 4096

end Tui.Term
