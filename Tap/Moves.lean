import Tap.Taps

/-!
# Circuits that are the same up to a rearrangement

Five ways to rewrite a circuit without changing what it is: exchange two inputs, exchange the two wires
of a gate, drop the unused bits of a table, complement an inner gate, and exchange two neighbouring
gates. `Reach n D D'` says that `D'` is got from `D` by such steps. The list of smallest circuits in
this goal holds one circuit of each family under these steps, so a statement about every circuit of the
list reaches every smallest circuit only through `Reach`.
-/

namespace Circuits

/-- `i` and `j` exchanged, every other number left alone. -/
def swapNat (i j x : Nat) : Nat := if x = i then j else if x = j then i else x

/-- The circuit with wires `i` and `j` exchanged wherever a gate reads them. With `i` and `j` inputs,
that is the circuit with the two inputs exchanged. -/
def swapWires (i j : Nat) (gs : List Gate) : List Gate :=
  gs.map fun g => ⟨g.op, swapNat i j g.a, swapNat i j g.b⟩

/-- A table with its two wires exchanged: entries 1 and 2 change places. Bits above the fourth go. -/
def transposeOp (op : Nat) : Nat := (op &&& 9) ||| ((op &&& 2) <<< 1) ||| ((op &&& 4) >>> 1)

/-- Gate number `k` with its two wires exchanged. -/
def swapSides (k : Nat) (gs : List Gate) : List Gate :=
  gs.mapIdx fun i g => if i = k then ⟨transposeOp g.op, g.b, g.a⟩ else g

/-- Gate number `k` with the bits of its table above the fourth dropped. They are never read. -/
def trimTable (k : Nat) (gs : List Gate) : List Gate :=
  gs.mapIdx fun i g => if i = k then ⟨g.op % 16, g.a, g.b⟩ else g

/-- A table for a gate whose first wire is now the complement of what it was. -/
def flipA (op : Nat) : Nat := ((op &&& 3) <<< 2) ||| ((op >>> 2) &&& 3)

/-- A table for a gate whose second wire is now the complement of what it was. -/
def flipB (op : Nat) : Nat := ((op &&& 5) <<< 1) ||| ((op >>> 1) &&& 5)

/-- Gate number `k` of a circuit on `n` inputs complemented, and every gate that reads its wire given
the table that undoes it. -/
def complementGate (n k : Nat) (gs : List Gate) : List Gate :=
  gs.mapIdx fun i g =>
    if i = k then ⟨(g.op % 16) ^^^ 15, g.a, g.b⟩
    else ⟨(if g.b = n + k then flipB else id) ((if g.a = n + k then flipA else id) g.op), g.a, g.b⟩

/-- Entries `k` and `k + 1` of a list exchanged. -/
def swapAt : Nat → List Gate → List Gate
  | 0, a :: b :: rest => b :: a :: rest
  | k + 1, a :: rest => a :: swapAt k rest
  | _, gs => gs

/-- Gates number `k` and `k + 1` of a circuit on `n` inputs exchanged: they change places, and so do
their two wires wherever a gate reads them. -/
def swapGates (n k : Nat) (gs : List Gate) : List Gate :=
  swapAt k (swapWires (n + k) (n + k + 1) gs)

/-- One step. The last two need a circuit in which every gate reads earlier wires, and they leave the
last gate where it is and as it is. -/
inductive Move (n : Nat) : List Gate → List Gate → Prop
  | inputs (gs : List Gate) (i j : Nat) : i < n → j < n → Move n gs (swapWires i j gs)
  | sides (gs : List Gate) (k : Nat) : Move n gs (swapSides k gs)
  | table (gs : List Gate) (k : Nat) : Move n gs (trimTable k gs)
  | complement (gs : List Gate) (k : Nat) : wiredFrom n gs = true → k + 1 < gs.length →
      Move n gs (complementGate n k gs)
  | gates (gs : List Gate) (k : Nat) : wiredFrom n gs = true → k + 2 < gs.length →
      (gs.getD (k + 1) ⟨0, 0, 0⟩).a ≠ n + k → (gs.getD (k + 1) ⟨0, 0, 0⟩).b ≠ n + k →
      Move n gs (swapGates n k gs)

/-- `D'` is got from `D` by some number of steps. -/
inductive Reach (n : Nat) : List Gate → List Gate → Prop
  | here (gs : List Gate) : Reach n gs gs
  | next {a b c : List Gate} : Move n a b → Reach n b c → Reach n a c

/-- Some two taps make the circuit, read at its last wire, compute `f`. -/
def HasTaps (n : Nat) (gs : List Gate) (f : List Bool → Bool) : Prop :=
  ∃ a b : Tap, ComputesTapped n gs (n + gs.length - 1) [a, b] f

-- The majority of three bits, rearranged each way, is still the majority of three bits.
example : Computes 3 (swapWires 0 2 [⟨8, 0, 1⟩, ⟨6, 0, 1⟩, ⟨8, 2, 4⟩, ⟨14, 3, 5⟩]) 6 (atLeast 2) := by decide
example : Computes 3 (swapSides 2 [⟨8, 0, 1⟩, ⟨6, 0, 1⟩, ⟨8, 2, 4⟩, ⟨14, 3, 5⟩]) 6 (atLeast 2) := by decide
example : Computes 3 (complementGate 3 1 [⟨8, 0, 1⟩, ⟨6, 0, 1⟩, ⟨8, 2, 4⟩, ⟨14, 3, 5⟩]) 6 (atLeast 2) := by decide
example : Computes 3 (swapGates 3 0 [⟨8, 0, 1⟩, ⟨6, 0, 1⟩, ⟨8, 2, 4⟩, ⟨14, 3, 5⟩]) 6 (atLeast 2) := by decide
-- Exchanging the first two gates: they change places, and the gates that read them follow.
example : (swapGates 3 0 [⟨8, 0, 1⟩, ⟨6, 0, 1⟩, ⟨8, 2, 4⟩, ⟨14, 3, 5⟩]).map (fun g => (g.op, g.a, g.b))
    = [(6, 0, 1), (8, 0, 1), (8, 2, 3), (14, 4, 5)] := by decide

end Circuits
