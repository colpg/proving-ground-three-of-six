import Tap.Table
open Circuits

/-!
# One named statement per problem

Written by the maintainer's generator. The definitions are in `Tap/Defs.lean` (circuits), `Tap/Taps.lean` (taps and the check),
`Tap/Moves.lean` (rearrangements) and `Tap/Table.lean` (the table, and the hypothesis `ListComplete`).
-/

/-- `withNat v k` is `k v`: it only makes the kernel work the number out once. -/
abbrev Tap.with_nat.Statement : Prop :=
  ∀ (α : Type) (v : Nat) (k : Nat → α), withNat v k = k v

/-- `unpackK` hands on the same circuit that `unpack` gives. -/
abbrev Tap.unpack_k.Statement : Prop :=
  ∀ (α : Type) (n x : Nat) (k : List Gate → α), unpackK n x k = k (unpack n x)

/-- The list `farRows5` holds, for each input it names, the value of "at least 3 of 5" on that input. -/
abbrev Tap.far_rows.Statement : Prop :=
  ∀ p : Nat × Bool, p ∈ farRows5 → sym 0b111000 (bits 5 p.1) = p.2

/-- Two circuits of four gates that differ in one table entry both compute the majority of three bits. -/
abbrev Tap.example_same.Statement : Prop :=
  Computes 3 [⟨6, 0, 1⟩, ⟨2, 2, 3⟩, ⟨14, 0, 3⟩, ⟨2, 4, 5⟩] 6 (atLeast 2) ∧ Computes 3 [⟨6, 0, 1⟩, ⟨2, 2, 3⟩, ⟨14, 0, 3⟩, ⟨6, 4, 5⟩] 6 (atLeast 2)

/-- The first of the two circuits passes the check: no two taps make it compute "1 or 2 of the 3 inputs are true". -/
abbrev Tap.example_free.Statement : Prop :=
  tapFreeB 3 [⟨6, 0, 1⟩, ⟨2, 2, 3⟩, ⟨14, 0, 3⟩, ⟨2, 4, 5⟩] 6 (rowsOf 3 (sym 0b0110) (List.range 8)) = true

/-- The second of the two circuits does not pass: two taps make it compute "1 or 2 of the 3 inputs are true". -/
abbrev Tap.example_taps.Statement : Prop :=
  HasTaps 3 [⟨6, 0, 1⟩, ⟨2, 2, 3⟩, ⟨14, 0, 3⟩, ⟨6, 4, 5⟩] (sym 0b0110)

/-- Some circuit of at most 13 gates decides whether at least 3 of the 6 inputs are true. -/
abbrev Tap.up_six.Statement : Prop :=
  HasSize 6 (sym 0b1111000) 13

/-- Every one of the 512 circuits in chunk 0 of the table passes the check: no two taps make it compute "at least 3 of 5". -/
abbrev Tap.rows_00.Statement : Prop :=
  rows00.all blockFree = true

/-- Every one of the 512 circuits in chunk 1 of the table passes the check: no two taps make it compute "at least 3 of 5". -/
abbrev Tap.rows_01.Statement : Prop :=
  rows01.all blockFree = true

/-- Every one of the 512 circuits in chunk 2 of the table passes the check: no two taps make it compute "at least 3 of 5". -/
abbrev Tap.rows_02.Statement : Prop :=
  rows02.all blockFree = true

/-- Every one of the 512 circuits in chunk 3 of the table passes the check: no two taps make it compute "at least 3 of 5". -/
abbrev Tap.rows_03.Statement : Prop :=
  rows03.all blockFree = true

/-- Every one of the 512 circuits in chunk 4 of the table passes the check: no two taps make it compute "at least 3 of 5". -/
abbrev Tap.rows_04.Statement : Prop :=
  rows04.all blockFree = true

/-- Every one of the 512 circuits in chunk 5 of the table passes the check: no two taps make it compute "at least 3 of 5". -/
abbrev Tap.rows_05.Statement : Prop :=
  rows05.all blockFree = true

/-- Every one of the 512 circuits in chunk 6 of the table passes the check: no two taps make it compute "at least 3 of 5". -/
abbrev Tap.rows_06.Statement : Prop :=
  rows06.all blockFree = true

/-- Every one of the 512 circuits in chunk 7 of the table passes the check: no two taps make it compute "at least 3 of 5". -/
abbrev Tap.rows_07.Statement : Prop :=
  rows07.all blockFree = true

/-- Every one of the 512 circuits in chunk 8 of the table passes the check: no two taps make it compute "at least 3 of 5". -/
abbrev Tap.rows_08.Statement : Prop :=
  rows08.all blockFree = true

/-- Every one of the 512 circuits in chunk 9 of the table passes the check: no two taps make it compute "at least 3 of 5". -/
abbrev Tap.rows_09.Statement : Prop :=
  rows09.all blockFree = true

/-- Every one of the 512 circuits in chunk 10 of the table passes the check: no two taps make it compute "at least 3 of 5". -/
abbrev Tap.rows_10.Statement : Prop :=
  rows10.all blockFree = true

/-- Every one of the 512 circuits in chunk 11 of the table passes the check: no two taps make it compute "at least 3 of 5". -/
abbrev Tap.rows_11.Statement : Prop :=
  rows11.all blockFree = true

/-- Every one of the 512 circuits in chunk 12 of the table passes the check: no two taps make it compute "at least 3 of 5". -/
abbrev Tap.rows_12.Statement : Prop :=
  rows12.all blockFree = true

/-- Every one of the 512 circuits in chunk 13 of the table passes the check: no two taps make it compute "at least 3 of 5". -/
abbrev Tap.rows_13.Statement : Prop :=
  rows13.all blockFree = true

/-- Every one of the 512 circuits in chunk 14 of the table passes the check: no two taps make it compute "at least 3 of 5". -/
abbrev Tap.rows_14.Statement : Prop :=
  rows14.all blockFree = true

/-- Every one of the 512 circuits in chunk 15 of the table passes the check: no two taps make it compute "at least 3 of 5". -/
abbrev Tap.rows_15.Statement : Prop :=
  rows15.all blockFree = true

/-- Every one of the 512 circuits in chunk 16 of the table passes the check: no two taps make it compute "at least 3 of 5". -/
abbrev Tap.rows_16.Statement : Prop :=
  rows16.all blockFree = true

/-- Every one of the 512 circuits in chunk 17 of the table passes the check: no two taps make it compute "at least 3 of 5". -/
abbrev Tap.rows_17.Statement : Prop :=
  rows17.all blockFree = true

/-- Every one of the 512 circuits in chunk 18 of the table passes the check: no two taps make it compute "at least 3 of 5". -/
abbrev Tap.rows_18.Statement : Prop :=
  rows18.all blockFree = true

/-- Every one of the 512 circuits in chunk 19 of the table passes the check: no two taps make it compute "at least 3 of 5". -/
abbrev Tap.rows_19.Statement : Prop :=
  rows19.all blockFree = true

/-- Every one of the 512 circuits in chunk 20 of the table passes the check: no two taps make it compute "at least 3 of 5". -/
abbrev Tap.rows_20.Statement : Prop :=
  rows20.all blockFree = true

/-- Every one of the 512 circuits in chunk 21 of the table passes the check: no two taps make it compute "at least 3 of 5". -/
abbrev Tap.rows_21.Statement : Prop :=
  rows21.all blockFree = true

/-- Every one of the 512 circuits in chunk 22 of the table passes the check: no two taps make it compute "at least 3 of 5". -/
abbrev Tap.rows_22.Statement : Prop :=
  rows22.all blockFree = true

/-- Every one of the 512 circuits in chunk 23 of the table passes the check: no two taps make it compute "at least 3 of 5". -/
abbrev Tap.rows_23.Statement : Prop :=
  rows23.all blockFree = true

/-- Every one of the 512 circuits in chunk 24 of the table passes the check: no two taps make it compute "at least 3 of 5". -/
abbrev Tap.rows_24.Statement : Prop :=
  rows24.all blockFree = true

/-- Every one of the 512 circuits in chunk 25 of the table passes the check: no two taps make it compute "at least 3 of 5". -/
abbrev Tap.rows_25.Statement : Prop :=
  rows25.all blockFree = true

/-- Every one of the 512 circuits in chunk 26 of the table passes the check: no two taps make it compute "at least 3 of 5". -/
abbrev Tap.rows_26.Statement : Prop :=
  rows26.all blockFree = true

/-- Every one of the 512 circuits in chunk 27 of the table passes the check: no two taps make it compute "at least 3 of 5". -/
abbrev Tap.rows_27.Statement : Prop :=
  rows27.all blockFree = true

/-- Every one of the 512 circuits in chunk 28 of the table passes the check: no two taps make it compute "at least 3 of 5". -/
abbrev Tap.rows_28.Statement : Prop :=
  rows28.all blockFree = true

/-- Every one of the 512 circuits in chunk 29 of the table passes the check: no two taps make it compute "at least 3 of 5". -/
abbrev Tap.rows_29.Statement : Prop :=
  rows29.all blockFree = true

/-- Every one of the 512 circuits in chunk 30 of the table passes the check: no two taps make it compute "at least 3 of 5". -/
abbrev Tap.rows_30.Statement : Prop :=
  rows30.all blockFree = true

/-- Every one of the 512 circuits in chunk 31 of the table passes the check: no two taps make it compute "at least 3 of 5". -/
abbrev Tap.rows_31.Statement : Prop :=
  rows31.all blockFree = true

/-- Every one of the 512 circuits in chunk 32 of the table passes the check: no two taps make it compute "at least 3 of 5". -/
abbrev Tap.rows_32.Statement : Prop :=
  rows32.all blockFree = true

/-- Every one of the 512 circuits in chunk 33 of the table passes the check: no two taps make it compute "at least 3 of 5". -/
abbrev Tap.rows_33.Statement : Prop :=
  rows33.all blockFree = true

/-- Every one of the 512 circuits in chunk 34 of the table passes the check: no two taps make it compute "at least 3 of 5". -/
abbrev Tap.rows_34.Statement : Prop :=
  rows34.all blockFree = true

/-- Every one of the 512 circuits in chunk 35 of the table passes the check: no two taps make it compute "at least 3 of 5". -/
abbrev Tap.rows_35.Statement : Prop :=
  rows35.all blockFree = true

/-- Every one of the 512 circuits in chunk 36 of the table passes the check: no two taps make it compute "at least 3 of 5". -/
abbrev Tap.rows_36.Statement : Prop :=
  rows36.all blockFree = true

/-- Every one of the 512 circuits in chunk 37 of the table passes the check: no two taps make it compute "at least 3 of 5". -/
abbrev Tap.rows_37.Statement : Prop :=
  rows37.all blockFree = true

/-- Every one of the 512 circuits in chunk 38 of the table passes the check: no two taps make it compute "at least 3 of 5". -/
abbrev Tap.rows_38.Statement : Prop :=
  rows38.all blockFree = true

/-- Every one of the 512 circuits in chunk 39 of the table passes the check: no two taps make it compute "at least 3 of 5". -/
abbrev Tap.rows_39.Statement : Prop :=
  rows39.all blockFree = true

/-- Every one of the 512 circuits in chunk 40 of the table passes the check: no two taps make it compute "at least 3 of 5". -/
abbrev Tap.rows_40.Statement : Prop :=
  rows40.all blockFree = true

/-- Every one of the 512 circuits in chunk 41 of the table passes the check: no two taps make it compute "at least 3 of 5". -/
abbrev Tap.rows_41.Statement : Prop :=
  rows41.all blockFree = true

/-- Every one of the 512 circuits in chunk 42 of the table passes the check: no two taps make it compute "at least 3 of 5". -/
abbrev Tap.rows_42.Statement : Prop :=
  rows42.all blockFree = true

/-- Every one of the 322 circuits in chunk 43 of the table passes the check: no two taps make it compute "at least 3 of 5". -/
abbrev Tap.rows_43.Statement : Prop :=
  rows43.all blockFree = true

/-- Every circuit in chunks 0 to 11 of the table passes the check. -/
abbrev Tap.rows_g0.Statement : Prop :=
  group0.all (fun c => c.all blockFree) = true

/-- Every circuit in chunks 12 to 23 of the table passes the check. -/
abbrev Tap.rows_g1.Statement : Prop :=
  group1.all (fun c => c.all blockFree) = true

/-- Every circuit in chunks 24 to 35 of the table passes the check. -/
abbrev Tap.rows_g2.Statement : Prop :=
  group2.all (fun c => c.all blockFree) = true

/-- Every circuit in chunks 36 to 43 of the table passes the check. -/
abbrev Tap.rows_g3.Statement : Prop :=
  group3.all (fun c => c.all blockFree) = true

/-- Every one of the 22,338 circuits of the table passes the check: no two taps make any of them compute "at least 3 of 5". -/
abbrev Tap.table_free.Statement : Prop :=
  chunks.all (fun c => c.all blockFree) = true

/-- If the check says yes, and the listed values are values of f, then no two taps make the circuit compute f. -/
abbrev Tap.tap_free_sound.Statement : Prop :=
  ∀ (n : Nat) (gs : List Gate) (out : Nat) (f : List Bool → Bool) (rows : List (Nat × Bool)),
    tapFreeB n gs out rows = true → (∀ p : Nat × Bool, p ∈ rows → f (bits n p.1) = p.2) →
    TapFree n gs out f

/-- A circuit with two gates more than what fixing one input leaves needs is a smallest circuit of that, and with the input at its other value it is that circuit with at most two taps. -/
abbrev Tap.tap_reduction.Statement : Prop :=
  ∀ (n L v : Nat) (c : Bool) (C : List Gate) (out : Nat), 2 ≤ n → 1 ≤ L →
    v % 2 ^ n ≠ v / 2 % 2 ^ n → v / 2 % 2 ^ n ≠ v / 4 % 2 ^ n → v % 2 ^ n ≠ v / 4 % 2 ^ n →
    C.length ≤ L + 2 → Computes (n + 1) C out (sym v) →
    ¬ HasSize n (sym (if c then v / 2 else v % 2 ^ (n + 1))) (L - 1) →
    ∃ D : List Gate, D.length = L ∧ Computes n D (n + L - 1) (sym (if c then v / 2 else v % 2 ^ (n + 1))) ∧ HasTaps n D (sym (if c then v % 2 ^ (n + 1) else v / 2))

/-- Exchanging two inputs of a circuit keeps "some two taps make it compute f", for a function f of the number of true inputs. -/
abbrev Tap.move_inputs.Statement : Prop :=
  ∀ (n : Nat) (gs : List Gate) (i j w : Nat), i < n → j < n →
    HasTaps n gs (sym w) → HasTaps n (swapWires i j gs) (sym w)

/-- Exchanging the two wires of one gate, with its table turned to match, keeps "some two taps make it compute f". -/
abbrev Tap.move_sides.Statement : Prop :=
  ∀ (n : Nat) (gs : List Gate) (k w : Nat),
    HasTaps n gs (sym w) → HasTaps n (swapSides k gs) (sym w)

/-- Dropping the bits of a gate's table above the fourth keeps "some two taps make it compute f". -/
abbrev Tap.move_table.Statement : Prop :=
  ∀ (n : Nat) (gs : List Gate) (k w : Nat),
    HasTaps n gs (sym w) → HasTaps n (trimTable k gs) (sym w)

/-- Complementing an inner gate, with the gates that read it told so, keeps "some two taps make it compute f". -/
abbrev Tap.move_complement.Statement : Prop :=
  ∀ (n : Nat) (gs : List Gate) (k w : Nat), wiredFrom n gs = true → k + 1 < gs.length →
    HasTaps n gs (sym w) → HasTaps n (complementGate n k gs) (sym w)

/-- Exchanging two neighbouring gates, the second of which does not read the first, keeps "some two taps make it compute f". -/
abbrev Tap.move_gates.Statement : Prop :=
  ∀ (n : Nat) (gs : List Gate) (k w : Nat), wiredFrom n gs = true → k + 2 < gs.length →
    (gs.getD (k + 1) ⟨0, 0, 0⟩).a ≠ n + k → (gs.getD (k + 1) ⟨0, 0, 0⟩).b ≠ n + k →
    HasTaps n gs (sym w) → HasTaps n (swapGates n k gs) (sym w)

/-- Rearranging a circuit by any number of the five steps keeps "some two taps make it compute f". -/
abbrev Tap.reach_keeps_taps.Statement : Prop :=
  ∀ (n : Nat) (D D' : List Gate) (w : Nat), Reach n D D' → HasTaps n D (sym w) → HasTaps n D' (sym w)

/-- If the list of smallest circuits for "at least 2 of 5" is complete and that function needs 10 gates, then no circuit of 12 gates decides whether at least 3 of 6 inputs are true. -/
abbrev Tap.three_of_six.Statement : Prop :=
  ListComplete → ¬ HasSize 5 (sym 0b111100) 9 →
    ¬ HasSize 6 (sym 0b1111000) 12

/-- Under the same two hypotheses, the smallest circuit that decides whether at least 3 of 6 inputs are true has exactly 13 gates. -/
abbrev Tap.three_of_six_exact.Statement : Prop :=
  ListComplete → ¬ HasSize 5 (sym 0b111100) 9 →
    HasSize 6 (sym 0b1111000) 13 ∧ ¬ HasSize 6 (sym 0b1111000) 12

/-- No circuit of 9 gates decides whether at least 2 of 5 inputs are true. -/
abbrev Tap.two_of_five_low.Statement : Prop :=
  ¬ HasSize 5 (sym 0b111100) 9

/-- Every circuit of ten gates that computes "at least 2 of 5" at its last gate can be rearranged into a row of the table. -/
abbrev Tap.list_complete.Statement : Prop :=
  ListComplete

/-- The smallest circuit that decides whether at least 3 of 6 inputs are true has exactly 13 gates. -/
abbrev Tap.three_of_six_proved.Statement : Prop :=
  HasSize 6 (sym 0b1111000) 13 ∧ ¬ HasSize 6 (sym 0b1111000) 12


/-! ## The statements of cut proposal `951380ac-6c55-45c3-adc0-448f89340a18` (a cut of `tap_free_sound`), as kardashev filed them on 2026-12-02, from here to the next such heading or the end of the file.
Its first two lines are left out: `import Tap.Statements`, because this is that file, and `open Circuits`, because this file opens that namespace at its top.
Nothing else of the text is changed. sha256 of the text as filed: 5cada6a116b421ca2fbaa6f0976dd859d483dee335efaee9928549e6a7bd00cc -/
abbrev Tap.tap_normalize_pair.Statement : Prop :=
  ∀ (n : Nat) (gs : List Gate) (out : Nat) (f : List Bool → Bool) (a b : Circuits.Tap),
    wiredFrom n gs = true → out < n + gs.length → ComputesTapped n gs out [a,b] f →
    ∃ u ∈ tapsOf gs out (n+gs.length), ∃ v ∈ tapsOf gs out (n+gs.length), ComputesTapped n gs out [u,v] f

abbrev Tap.tap_listed_sound.Statement : Prop :=
  ∀ (n : Nat) (gs : List Gate) (out : Nat) (f : List Bool → Bool) (rows : List (Nat × Bool)),
    tapFreeB n gs out rows = true → (∀ p ∈ rows, f (bits n p.1) = p.2) →
    ∀ u ∈ tapsOf gs out (n+gs.length), ∀ v ∈ tapsOf gs out (n+gs.length), ¬ComputesTapped n gs out [u,v] f


/-! ## Added by the maintainer after the goal went live (batch 3), from here to the next such heading or the end of the file. -/

/-- Some circuit of one gate decides whether at least one of its two inputs is true, and with at most two taps it decides whether not both of the two are true. -/
abbrev Tap.small_or_nand.Statement : Prop :=
  ∃ D : List Gate, D.length = 1 ∧ Computes 2 D 2 (sym 6) ∧ HasTaps 2 D (sym 3)

/-- Some circuit of one gate decides whether not both of its two inputs are true, and with at most two taps it decides whether at least one of the two is true. -/
abbrev Tap.small_nand_or.Statement : Prop :=
  ∃ D : List Gate, D.length = 1 ∧ Computes 2 D 2 (sym 3) ∧ HasTaps 2 D (sym 6)

/-- Some circuit of one gate decides whether neither of its two inputs is true, and with at most two taps it decides whether both of the two are true. -/
abbrev Tap.small_nor_and.Statement : Prop :=
  ∃ D : List Gate, D.length = 1 ∧ Computes 2 D 2 (sym 1) ∧ HasTaps 2 D (sym 4)

/-- Some circuit of one gate decides whether both of its two inputs are true, and with at most two taps it decides whether neither of the two is true. -/
abbrev Tap.small_and_nor.Statement : Prop :=
  ∃ D : List Gate, D.length = 1 ∧ Computes 2 D 2 (sym 4) ∧ HasTaps 2 D (sym 1)


/-! ## The library and the statements of cut proposal `af0f13f4-195f-4921-9e98-cc9f6b625fd7` (a cut of `tap_reduction`), as kardashev filed them on 2026-12-02, from here to the next such heading or the end of the file.
Each is without its import line and without a line `open Circuits`: this file is what they imported, and it opens that namespace at its top. `Tap/TwoReaders.lean` only imports this file.
Nothing else of the texts is changed. sha256 of the texts as filed: library c0a33c40154f39b9188738602f48f7d47e4d8863dd47e05b6fa1f6ca03c1ecef, statements 90008fde1c580729ca20032051bf6ec246b7d6dd986b01213704a631d2a94301 -/
namespace TapSplice

/-- A wire read after a prefix, with input i fixed to c and the remaining inputs drawn from x. -/
def wireOnFace (n i : Nat) (c : Bool) (pre : List Gate) (w : Nat) (x : Nat → Bool) : Bool :=
  let input := (List.range (n+1)).map (fun j => if j<i then x j else if j=i then c else x (j-1))
  (run pre input).getD w false

/-- Each gate kept when the two readers of i are erased has two nonconstant arguments on the near face. -/
def regular (n i : Nat) (c : Bool) (C : List Gate) : Prop :=
  ∀ (pre : List Gate) (g : Gate) (post : List Gate), C = pre++g::post →
    g.a ≠ i → g.b ≠ i → ∀ w, w=g.a ∨ w=g.b →
    ¬ ∃ b : Bool, ∀ x, wireOnFace n i c pre w x = b

end TapSplice

abbrev Tap.tight_two_readers.Statement : Prop :=
  ∀ (n L v : Nat) (c : Bool) (C : List Gate) (out : Nat), 2 ≤ n → 1 ≤ L →
    v % 2^n ≠ v/2 % 2^n → v/2 % 2^n ≠ v/4 % 2^n → v % 2^n ≠ v/4 % 2^n →
    C.length ≤ L+2 → Computes (n+1) C out (sym v) →
    ¬ HasSize n (sym (if c then v/2 else v%2^(n+1))) (L-1) →
    C.length=L+2 ∧ out=n+1+(L+2)-1 ∧ ∃ i ≤ n,
      C.countP (fun g => g.a==i || g.b==i)=2 ∧
      (∃ first rest, C=first::rest ∧ (first.a=i ∨ first.b=i)) ∧ TapSplice.regular n i c C

abbrev Tap.splice_two_readers.Statement : Prop :=
  ∀ (n L v i : Nat) (c : Bool) (C : List Gate) (out : Nat), 2 ≤ n → 1 ≤ L → i ≤ n →
    C.length=L+2 → out=n+1+(L+2)-1 → Computes (n+1) C out (sym v) →
    ¬ HasSize n (sym (if c then v/2 else v%2^(n+1))) (L-1) →
    C.countP (fun g => g.a==i || g.b==i)=2 →
    (∃ first rest, C=first::rest ∧ (first.a=i ∨ first.b=i)) → TapSplice.regular n i c C →
    (∃ k, k<n ∧ (if c then v/2 else v%2^(n+1)).testBit k ≠ (if c then v/2 else v%2^(n+1)).testBit (k+1)) →
    ∃ D : List Gate, D.length=L ∧ Computes n D (n+L-1) (sym (if c then v/2 else v%2^(n+1))) ∧
      HasTaps n D (sym (if c then v%2^(n+1) else v/2))
