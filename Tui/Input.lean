/-!
# Keys and the mouse, from a terminal's bytes

`decodeInput` turns what a terminal in raw mode sends into inputs: every plain
byte as itself, the cursor and paging keys of `CSI` and `SS3` sequences, and the
steps of the mouse wheel, the presses and releases of its buttons and its motions
from SGR mouse reports (`CSI < b ; x ; y M`, a release ending in `m`); a program
maps them to what they mean to it.

A lone ESC means nothing here, so no timer tells it from the start of a sequence:
a sequence cut by the end of a read is handed back as pending bytes, to be put
before the next read, and an ESC followed by anything but `[` or `O` is dropped,
the byte after it counting as itself. Any other mouse report (a button past the
third) is no input. A
terminal without SGR reports sends `CSI M` and three raw bytes, which are
skipped, never taken as input.
-/

namespace Tui

inductive Input where
  /-- A byte outside any sequence: a character's byte, or a control such as 3 for
  Ctrl-C. -/
  | byte (b : UInt8)
  | up | down | left | right | pageUp | pageDown | home | «end»
  /-- A step of the mouse wheel at a column and row, from 1, as the terminal
  reports it. -/
  | wheel (down : Bool) (col row : Nat)
  /-- A press (`press`) or a release of mouse button `button` (0 the left, 1 the
  middle, 2 the right) at a column and row, from 1. -/
  | mouse (button : Nat) (press : Bool) (col row : Nat)
  /-- A motion of the mouse to a column and row, from 1, with button `button` held
  (numbered as in `mouse`), or none. A terminal reports motions only when its
  program asked for them. -/
  | motion (button : Option Nat) (col row : Nat)
  deriving DecidableEq, Inhabited

inductive InputState where
  | text | esc | csi (intro : UInt8) (params : List UInt8)
  /-- The raw bytes of a mouse report without SGR read so far, the last first. -/
  | x10 (got : List UInt8)

/-- The decimal numbers between the `;`s, none for a part that is no number. -/
def numbers (ps : List UInt8) : List (Option Nat) :=
  (ps.splitOn ';'.toUInt8).map fun ds =>
    if ds.isEmpty || ds.any (fun d => d < '0'.toUInt8 || d > '9'.toUInt8) then none
    else some (ds.foldl (fun n d => n * 10 + (d - '0'.toUInt8).toNat) 0)

/-- An SGR mouse report's parameters after `<` and its final byte (`M` a press,
`m` a release): a wheel press (button 64 up, 65 down) and a press or release of
buttons 0 to 2, and a motion (32 added, ending in `M`) with one of them held or
with none (button 3), each with any of Shift, Meta and Control, are inputs. -/
def mouseInput (params : List UInt8) (final : UInt8) : Option Input :=
  let press := final == 'M'.toUInt8
  if !press && final != 'm'.toUInt8 then none else
  match numbers params with
  | [some b, some x, some y] =>
    let b := b - (b &&& 28)
    if !press then (if b < 3 then some (.mouse b false x y) else none)
    else if b == 64 then some (.wheel false x y) else if b == 65 then some (.wheel true x y)
    else if b < 3 then some (.mouse b true x y)
    else if 32 ≤ b && b < 35 then some (.motion (some (b - 32)) x y)
    else if b == 35 then some (.motion none x y)
    else none
  | _ => none

def csiInput (params : List UInt8) (final : UInt8) : Option Input :=
  if params.head? == some '<'.toUInt8 then mouseInput params.tail final else
  let p := String.ofList (params.map (Char.ofNat ·.toNat))
  match Char.ofNat final.toNat, p with
  | 'A', _ => some .up
  | 'B', _ => some .down
  | 'C', _ => some .right
  | 'D', _ => some .left
  | 'H', _ => some .home
  | 'F', _ => some .end
  | '~', "5" => some .pageUp
  | '~', "6" => some .pageDown
  | '~', "1" => some .home
  | '~', "4" => some .end
  | _, _ => none

/-- The inputs of `bytes` read from state `st`, after those of `acc` (held last
first), and the bytes of a sequence the bytes ended inside, to be put before the
next read's. -/
def decodeInput : InputState → List UInt8 → List Input → List Input × List UInt8
  | .text, [], acc => (acc.reverse, [])
  | .esc, [], acc => (acc.reverse, [27])
  | .csi i ps, [], acc => (acc.reverse, 27 :: i :: ps.reverse)
  | .x10 got, [], acc => (acc.reverse, 27 :: '['.toUInt8 :: 'M'.toUInt8 :: got.reverse)
  | .text, b :: rest, acc =>
    if b == 27 then decodeInput .esc rest acc
    else decodeInput .text rest (.byte b :: acc)
  | .esc, b :: rest, acc =>
    if b == '['.toUInt8 || b == 'O'.toUInt8 then decodeInput (.csi b []) rest acc
    else if b == 27 then decodeInput .esc rest acc
    else decodeInput .text rest (.byte b :: acc)
  | .csi i ps, b :: rest, acc =>
    -- Parameter and intermediate bytes; the final byte ends the sequence.
    if 0x20 ≤ b && b ≤ 0x3F then decodeInput (.csi i (b :: ps)) rest acc
    else if i == '['.toUInt8 && ps.isEmpty && b == 'M'.toUInt8 then decodeInput (.x10 []) rest acc
    else decodeInput .text rest ((csiInput ps.reverse b).toList ++ acc)
  | .x10 got, b :: rest, acc =>
    if got.length < 2 then decodeInput (.x10 (b :: got)) rest acc
    else decodeInput .text rest acc

/-- The inputs of a read, after the pending bytes of the last one: the inputs, and
the bytes now pending. -/
def readInput (pending bytes : List UInt8) : List Input × List UInt8 :=
  decodeInput .text (pending ++ bytes) []

end Tui
