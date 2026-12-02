import Tap.Moves
import Tap.Rows.R00
import Tap.Rows.R01
import Tap.Rows.R02
import Tap.Rows.R03
import Tap.Rows.R04
import Tap.Rows.R05
import Tap.Rows.R06
import Tap.Rows.R07
import Tap.Rows.R08
import Tap.Rows.R09
import Tap.Rows.R10
import Tap.Rows.R11
import Tap.Rows.R12
import Tap.Rows.R13
import Tap.Rows.R14
import Tap.Rows.R15
import Tap.Rows.R16
import Tap.Rows.R17
import Tap.Rows.R18
import Tap.Rows.R19
import Tap.Rows.R20
import Tap.Rows.R21
import Tap.Rows.R22
import Tap.Rows.R23
import Tap.Rows.R24
import Tap.Rows.R25
import Tap.Rows.R26
import Tap.Rows.R27
import Tap.Rows.R28
import Tap.Rows.R29
import Tap.Rows.R30
import Tap.Rows.R31
import Tap.Rows.R32
import Tap.Rows.R33
import Tap.Rows.R34
import Tap.Rows.R35
import Tap.Rows.R36
import Tap.Rows.R37
import Tap.Rows.R38
import Tap.Rows.R39
import Tap.Rows.R40
import Tap.Rows.R41
import Tap.Rows.R42
import Tap.Rows.R43

/-!
# The table, and what is asked of it

The table is the published list of smallest circuits for "at least 2 of the 5 inputs are true": 13836 circuits,
one of each family, and with them every circuit that differs from one of those only in a table entry no input reaches:
22338 rows. A row is one number, twelve bits a gate (`unpack 10`). The rows are kept in 44 chunks of 512 (the last has 322),
each chunk in blocks of 8, and the chunks in 4 groups, because a cut has at most twelve children.
-/

namespace Circuits

/-- Chunks 0 to 11. -/
def group0 : List (List (List Nat)) := [rows00, rows01, rows02, rows03, rows04, rows05, rows06, rows07, rows08, rows09, rows10, rows11]

/-- Chunks 12 to 23. -/
def group1 : List (List (List Nat)) := [rows12, rows13, rows14, rows15, rows16, rows17, rows18, rows19, rows20, rows21, rows22, rows23]

/-- Chunks 24 to 35. -/
def group2 : List (List (List Nat)) := [rows24, rows25, rows26, rows27, rows28, rows29, rows30, rows31, rows32, rows33, rows34, rows35]

/-- Chunks 36 to 43. -/
def group3 : List (List (List Nat)) := [rows36, rows37, rows38, rows39, rows40, rows41, rows42, rows43]

/-- Every chunk. -/
def chunks : List (List (List Nat)) := group0 ++ group1 ++ group2 ++ group3

/-- Every row of the table. -/
def tableRows : List Nat := chunks.flatten.flatten

/-- The 32 inputs of five bits, each with the value of "at least 3 of the 5 are true" on it. The inputs with exactly two
true bits come first: there the function differs from "at least 2 of 5", so they rule out the most pairs of taps. -/
def farRows5 : List (Nat × Bool) := [(3, false), (5, false), (6, false), (9, false), (10, false), (12, false), (17, false), (18, false), (20, false), (24, false), (0, false), (31, true), (1, false), (2, false), (4, false), (8, false), (16, false), (7, true), (11, true), (13, true), (14, true), (19, true), (21, true), (22, true), (25, true), (26, true), (28, true), (15, true), (23, true), (27, true), (29, true), (30, true)]

/-- The check for one row: no two taps make the circuit compute "at least 3 of 5". -/
def rowFree (x : Nat) : Bool := unpackK 10 x fun gs => tapFreeB 5 gs 14 farRows5

/-- The check for a block of rows. -/
def blockFree (b : List Nat) : Bool := b.all rowFree

/-- **The first hypothesis of this goal, which is not proved here.** Every circuit of ten gates that computes "at least 2 of 5"
at its last gate can be rearranged into a row of the table. A computation supports it: a solver listed every such circuit,
and each ending of the listing was replayed from a proof by a separate checker. The record of that computation is public;
the README says where, and what could be wrong with it. -/
def ListComplete : Prop :=
  ∀ D : List Gate, D.length = 10 → Computes 5 D 14 (sym 0b111100) → ∃ x, x ∈ tableRows ∧ Reach 5 D (unpack 10 x)

end Circuits
