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


/-! ## The library and the statements of cut proposal `09790503-e9bc-46e5-be32-44158921e760` (a cut of `two_of_five_low`), as kardashev filed them on 2026-12-02, from here to the next such heading or the end of the file.
Each is without its import line and without a line `open Circuits`: this file is what they imported, and it opens that namespace at its top. `Tap/FourThresholdBase.lean` only imports this file.
Nothing else of the texts is changed. sha256 of the texts as filed: library 04e5adbab594714c9b2f4c643f1acee51406cb6f76aeadcbc991fe272ebb1c92, statements 0d3a66692a3b5a461d5f4ff9195368a0732f2905a56e4a8a29a586292fa64036 -/
namespace TapFourBase
def testRows : List (Nat × Bool) := rowsOf 4 (sym 30) [0,1,2,4,8,15,3,5,9,6,10,12,7,11,13,14]
def safe (x : Nat) : Bool := unpackK 7 x (fun gs => tapFreeB 4 gs 10 testRows)

def part0 : List Nat := [0x90687860654e32e328106, 0x90687864e50632832e106, 0x91687861654e32e328106, 0x91687864e51632832e106, 0x92686474253652610e108, 0x92686474653e42610810e, 0x92686475243642610810e, 0x92686872653e42610810e, 0x92687864e52632610e108, 0x92687865e42632610810e, 0x93687464253652610e108, 0x93687464663652e10810e, 0x93687465243642610810e, 0x93687465653642e10e108, 0x93687465663642e10e108, 0x93687863653642e10e108, 0x93687864e53632610e108, 0x93687865e43632610810e, 0x94685276242632610810e, 0x94685276243632610810e, 0x94685276843642610810e, 0x94685e762426326108106, 0x94685e762436326108106, 0x94685e768436426108106]
def part1 : List Nat := [0x94685e768436426404106, 0x94685e768436426414106, 0x94686274652e32610810e, 0x94686274653e32610810e, 0x94686275242632610810e, 0x94686275243632610810e, 0x94686472653e42610810e, 0x94686874653e42610810e, 0x94686875243642610810e, 0x94686e752426404326106, 0x94686e752426414326106, 0x94686e752436404326106, 0x94686e752436414326106, 0x94687264663652e10810e, 0x94687465e42632610810e, 0x94687465e43632610810e, 0x94687865243642610810e, 0x94e826764536326106108, 0x94e82676453632610e108, 0x94e826764536526106108, 0x94e82676453652610e108, 0x94e826768506326216108, 0x94e826768516326206108, 0x94e826768526326106108]
def part2 : List Nat := [0x94e82676852632610e108, 0x94e836762536526106108, 0x94e83676253652610e108, 0x94e836764506326216108, 0x94e836764516326206108, 0x94e836764526326106108, 0x94e83676452632610e108, 0x94e836768536326106108, 0x94e83676853632610e108, 0x94e85470261232632e108, 0x94e85471260232632e108, 0x94e85670261232632e108, 0x94e85671260232632e108, 0x94e856762526326106108, 0x94e85676252632610e108, 0x94e856762536326106108, 0x94e85676253632610e108, 0x94e856768536526106108, 0x94e85676853652610e108, 0x94e85870e61e32832e108, 0x94e85871e60e32832e108, 0x94e86470251232e326108, 0x94e86471250232e326108, 0x94e86473252652e106108]
def part3 : List Nat := [0x94e86473252652e10e108, 0x94e86475232632e106108, 0x94e86475232632e10e108, 0x94e86670251232e326108, 0x94e86671250232e326108, 0x94e86673252652e106108, 0x94e86673252652e10e108, 0x94e866738526528106108, 0x94e86673852652810e108, 0x94e86675232632e106108, 0x94e86675232632e10e108, 0x94e866758326328106108, 0x94e86675832632810e108, 0x94e86870e51e32e328108, 0x94e86871e50e32e328108, 0x94e86873e52852e106108, 0x94e86873e52852e10e108, 0x94e86875e32832e106108, 0x94e86875e32832e10e108, 0x94e86e738526528106108, 0x94e86e73852652810e108, 0x94e86e73852e528106108, 0x94e86e73852e52810e108, 0x94e86e758326328106108]
def part4 : List Nat := [0x94e86e75832632810e108, 0x94e86e75832e328106108, 0x94e86e75832e32810e108, 0x94e87265e632526106108, 0x94e87265e63252610e108, 0x94e87460252e512326108, 0x94e87460253e512326108, 0x94e87461252e502326108, 0x94e87461253e502326108, 0x94e87463252e526106108, 0x94e87463252e52610e108, 0x94e87463262e506216108, 0x94e87463262e516206108, 0x94e87463262e526106108, 0x94e87463262e52610e108, 0x94e87465232e326106108, 0x94e87465232e32610e108, 0x94e87465262e326106108, 0x94e87465262e32610e108, 0x94e87465263e326106108, 0x94e87465263e32610e108, 0x94e87660252e512326108, 0x94e87660253e512326108, 0x94e87661252e502326108]
def part5 : List Nat := [0x94e87661253e502326108, 0x94e87663252e526106108, 0x94e87663252e52610e108, 0x94e87663262e506216108, 0x94e87663262e516206108, 0x94e87663262e526106108, 0x94e87663262e52610e108, 0x94e876638528526106108, 0x94e87663852852610e108, 0x94e876638624506216108, 0x94e876638624516206108, 0x94e876638624526106108, 0x94e87663862452610e108, 0x94e87665232e326106108, 0x94e87665232e32610e108, 0x94e87665262e326106108, 0x94e87665262e32610e108, 0x94e87665263e326106108, 0x94e87665263e32610e108, 0x94e876654638526106108, 0x94e87665463852610e108, 0x94e876658328326106108, 0x94e87665832832610e108, 0x94e876658624326106108]
def part6 : List Nat := [0x94e87665862432610e108, 0x94e876658634326106108, 0x94e87665863432610e108, 0x94e87665e632526106108, 0x94e87665e63252610e108, 0x94e87863e52e528106108, 0x94e87863e52e52810e108, 0x94e87865e32e328106108, 0x94e87865e32e32810e108, 0x94e87e638528526106108, 0x94e87e63852852610e108, 0x94e87e63852852e106108, 0x94e87e63852852e10e108, 0x94e87e638624506216108, 0x94e87e638624516206108, 0x94e87e638624526106108, 0x94e87e63862452610e108, 0x94e87e654638526106108, 0x94e87e65463852610e108, 0x94e87e658328326106108, 0x94e87e65832832610e108, 0x94e87e65832832e106108, 0x94e87e65832832e10e108, 0x94e87e658624326106108]
def part7 : List Nat := [0x94e87e65862432610e108, 0x94e87e658634326106108, 0x94e87e65863432610e108, 0x95684275660e32832e106, 0x95684275661e32832e106, 0x95684276250632832e106, 0x95684276251632832e106, 0x95684276252632610e108, 0x95684276253632610e108, 0x95684276853652610e108, 0x95684e762526326106108, 0x95684e762536326106108, 0x95684e768536526106108, 0x95686274250632832e106, 0x95686274251632832e106, 0x95686274252632610e108, 0x95686274253632610e108, 0x95686275642e32610e108, 0x95686275643e32610e108, 0x95686874253652610e108, 0x95686e742506328326106, 0x95686e742516328326106, 0x95687264e538506426106, 0x95687264e538516426106]
def part8 : List Nat := [0x95687265663642e10e108, 0x95687463653642e10e108, 0x95687464e50632832e106, 0x95687464e51632832e106, 0x95687464e52632610e108, 0x95687464e53632610e108, 0x95687864253652610e108, 0x95687865653642e10e108, 0x95687e642524506326106, 0x95687e642524516326106, 0x95687e642534506326106, 0x95687e642534516326106, 0x95e806744616326328106, 0x95e80674461632e328106, 0x95e806748606326328106, 0x95e80674860632e328106, 0x95e806768426306218106, 0x95e816744606326328106, 0x95e81674460632e328106, 0x95e816748616326328106, 0x95e81674861632e328106, 0x95e816768426316208106, 0x95e826764436326108106, 0x95e82676443632610810e]
def part9 : List Nat := [0x95e826764436426108106, 0x95e82676443642610810e, 0x95e826764436426404106, 0x95e826764436426414106, 0x95e826768426326108106, 0x95e82676842632610810e, 0x95e836762436426108106, 0x95e83676243642610810e, 0x95e836762436426404106, 0x95e836762436426414106, 0x95e836764426306218106, 0x95e836764426316208106, 0x95e836764426326108106, 0x95e83676442632610810e, 0x95e836768436326108106, 0x95e83676843632610810e, 0x95e846762426326108106, 0x95e84676242632610810e, 0x95e846762436326108106, 0x95e84676243632610810e, 0x95e846768436426108106, 0x95e84676843642610810e, 0x95e846768436426404106, 0x95e846768436426414106]
def part10 : List Nat := [0x95e86472243240e328106, 0x95e86472243241e328106, 0x95e86473242240e328106, 0x95e86473242241e328106, 0x95e86473242642e108106, 0x95e86473242642e10810e, 0x95e86473242642e404106, 0x95e86473242642e414106, 0x95e86474232632e108106, 0x95e86474232632e10810e, 0x95e86672243240e328106, 0x95e86672243241e328106, 0x95e86673242240e328106, 0x95e86673242241e328106, 0x95e86673242642e108106, 0x95e86673242642e10810e, 0x95e86673242642e404106, 0x95e86673242642e414106, 0x95e866738426428108106, 0x95e86673842642810810e, 0x95e866738426428404106, 0x95e866738426428414106, 0x95e86674232632e108106, 0x95e86674232632e10810e]
def part11 : List Nat := [0x95e866742606326328106, 0x95e86674260632e328106, 0x95e866742616326328106, 0x95e86674261632e328106, 0x95e866748326328108106, 0x95e86674832632810810e, 0x95e86873e42842e108106, 0x95e86873e42842e10810e, 0x95e86873e42842e404106, 0x95e86873e42842e414106, 0x95e86874e32832e108106, 0x95e86874e32832e10810e, 0x95e86e738426428108106, 0x95e86e73842642810810e, 0x95e86e738426428404106, 0x95e86e738426428414106, 0x95e86e73842e428108106, 0x95e86e73842e42810810e, 0x95e86e73842e428404106, 0x95e86e73842e428414106, 0x95e86e748326328108106, 0x95e86e74832632810810e, 0x95e86e74832e328108106, 0x95e86e74832e32810810e]
def part12 : List Nat := [0x95e87264e632426108106, 0x95e87264e63242610810e, 0x95e87264e632426404106, 0x95e87264e632426414106, 0x95e87463242e426108106, 0x95e87463242e42610810e, 0x95e87463242e426404106, 0x95e87463242e426414106, 0x95e87463260e426218106, 0x95e87463261e426208106, 0x95e87463262e426108106, 0x95e87463262e42610810e, 0x95e87463262e426404106, 0x95e87463262e426414106, 0x95e87464232e326108106, 0x95e87464232e32610810e, 0x95e87464262e326108106, 0x95e87464262e32610810e, 0x95e87464263e326108106, 0x95e87464263e32610810e, 0x95e87464440e326328106, 0x95e87464440e32e328106, 0x95e87464441e326328106, 0x95e87464441e32e328106]
def part13 : List Nat := [0x95e87663242e426108106, 0x95e87663242e42610810e, 0x95e87663242e426404106, 0x95e87663242e426414106, 0x95e87663260e426218106, 0x95e87663261e426208106, 0x95e87663262e426108106, 0x95e87663262e42610810e, 0x95e87663262e426404106, 0x95e87663262e426414106, 0x95e876638428426108106, 0x95e87663842842610810e, 0x95e876638428426404106, 0x95e876638428426414106, 0x95e876638604426218106, 0x95e876638614426208106, 0x95e876638624426108106, 0x95e87663862442610810e, 0x95e876638624426404106, 0x95e876638624426414106, 0x95e87664232e326108106, 0x95e87664232e32610810e, 0x95e87664262e326108106, 0x95e87664262e32610810e]
def part14 : List Nat := [0x95e87664263e326108106, 0x95e87664263e32610810e, 0x95e87664440e326328106, 0x95e87664440e32e328106, 0x95e87664441e326328106, 0x95e87664441e32e328106, 0x95e876644638426108106, 0x95e87664463842610810e, 0x95e876644638426404106, 0x95e876644638426414106, 0x95e876648328326108106, 0x95e87664832832610810e, 0x95e876648404326328106, 0x95e87664840432e328106, 0x95e876648414326328106, 0x95e87664841432e328106, 0x95e876648624326108106, 0x95e87664862432610810e, 0x95e876648634326108106, 0x95e87664863432610810e, 0x95e87664e632426108106, 0x95e87664e63242610810e, 0x95e87664e632426404106, 0x95e87664e632426414106]
def part15 : List Nat := [0x95e87863e42e428108106, 0x95e87863e42e42810810e, 0x95e87863e42e428404106, 0x95e87863e42e428414106, 0x95e87864e32e328108106, 0x95e87864e32e32810810e, 0x95e87e638428426108106, 0x95e87e63842842610810e, 0x95e87e638428426404106, 0x95e87e638428426414106, 0x95e87e63842842e108106, 0x95e87e63842842e10810e, 0x95e87e63842842e404106, 0x95e87e63842842e414106, 0x95e87e638604426218106, 0x95e87e638614426208106, 0x95e87e638624426108106, 0x95e87e63862442610810e, 0x95e87e638624426404106, 0x95e87e638624426414106, 0x95e87e644638426108106, 0x95e87e64463842610810e, 0x95e87e644638426404106, 0x95e87e644638426414106]
def part16 : List Nat := [0x95e87e648328326108106, 0x95e87e64832832610810e, 0x95e87e64832832e108106, 0x95e87e64832832e10810e, 0x95e87e648404326328106, 0x95e87e64840432e328106, 0x95e87e648414326328106, 0x95e87e64841432e328106, 0x95e87e648624326108106, 0x95e87e64862432610810e, 0x95e87e648634326108106, 0x95e87e64863432610810e, 0x96480271253653e42e108, 0x96481270253653e42e108, 0x96483274252652e10e108, 0x96483274652e42e10810e, 0x96483275242642e10810e, 0x96484273252652e10e108, 0x96485273242642e10810e, 0x96487453e42642e10810e, 0x96680271253653e42e108, 0x96681270253653e42e108, 0x96683274252652e10e108, 0x96683274652e42e10810e]
def part17 : List Nat := [0x96683275242642e10810e, 0x96684273252652e10e108, 0x96684275260632e328106, 0x96684275261632e328106, 0x96684276650e32e328106, 0x96684276651e32e328106, 0x96684e738526528106108, 0x96685273242642e10810e, 0x96685274260632e328106, 0x96685274261632e328106, 0x96685e738426428108106, 0x96685e738426428404106, 0x96685e738426428414106, 0x96685e742606326328106, 0x96685e742616326328106, 0x96687260654e32e328106, 0x96687261654e32e328106, 0x96687263653642e10e108, 0x96687265653642e10e108, 0x96687453e42642e10810e, 0x96687463852642e10e106, 0x96687463852642e40e106, 0x96687463852642e41e106, 0x96687463852e42610610e]
def part18 : List Nat := [0x96687463854e426206106, 0x96687463854e426216106, 0x96687463854e506216106, 0x96687463854e516206106, 0x96687853e42642810810e, 0x96687864663652e10810e, 0x96687865663642e10e108, 0x96880e71e53853e42e108, 0x96881e70e53853e42e108, 0x96883e74452242e10610e, 0x96883e74652242e10610e, 0x96883e74852e42e10810e, 0x96883e74e52852e10e108, 0x96883e75e42842e10810e, 0x96884e73e52852e10e108, 0x96885e73e42842e10810e, 0x96887e53e42842e10810e, 0x96e806744516328326106, 0x96e80674451632832e106, 0x96e806744536328216106, 0x96e806748506328326106, 0x96e80674850632832e106, 0x96e806748536328206106, 0x96e806758436318206106]
def part19 : List Nat := [0x96e816744506328326106, 0x96e81674450632832e106, 0x96e816744536328206106, 0x96e816748516328326106, 0x96e81674851632832e106, 0x96e816748536328216106, 0x96e816758436308216106, 0x96e826754436308216106, 0x96e826754436318206106, 0x96e826754436404326106, 0x96e826754436414326106, 0x96e826758426404326106, 0x96e826758426414326106, 0x96e836754426404326106, 0x96e836754426414326106, 0x96e836758436404326106, 0x96e836758436414326106, 0x96e84472253232810610e, 0x96e84473252232810610e, 0x96e84475432632810610e, 0x96e84475432e32810610e, 0x96e84672253232810610e, 0x96e84673252232810610e, 0x96e846752426404326106]
def part20 : List Nat := [0x96e846752426414326106, 0x96e846752436404326106, 0x96e846752436414326106, 0x96e84675432632810610e, 0x96e84675432e32810610e, 0x96e846758326328106108, 0x96e84675832e328106108, 0x96e84872e53e32810810e, 0x96e84873e52e32810810e, 0x96e84875e32632810810e, 0x96e84875e32e32810810e, 0x96e84e738526528106108, 0x96e84e73852652810e108, 0x96e84e73852e528106108, 0x96e84e73852e52810e108, 0x96e84e758326328106108, 0x96e84e75832632810e108, 0x96e84e75832e328106108, 0x96e84e75832e32810e108, 0x96e85472243232810e106, 0x96e85473242232810e106, 0x96e85474432632810e106, 0x96e85474432e32810e106, 0x96e85672243232810e106]
def part21 : List Nat := [0x96e85673242232810e106, 0x96e856742506328326106, 0x96e85674250632832e106, 0x96e856742516328326106, 0x96e85674251632832e106, 0x96e85674432632810e106, 0x96e85674432e32810e106, 0x96e856748326328108106, 0x96e85674832e328108106, 0x96e85872e43e32810e108, 0x96e85873e42e32810e108, 0x96e85874e32632810e108, 0x96e85874e32e32810e108, 0x96e85e738426428108106, 0x96e85e73842642810810e, 0x96e85e738426428404106, 0x96e85e738426428414106, 0x96e85e73842e428108106, 0x96e85e73842e42810810e, 0x96e85e73842e428404106, 0x96e85e73842e428414106, 0x96e85e748326328108106, 0x96e85e74832632810810e, 0x96e85e74832e328108106]
def part22 : List Nat := [0x96e85e74832e32810810e, 0x96e87454252e404326106, 0x96e87454252e414326106, 0x96e87454253e404326106, 0x96e87454253e414326106, 0x96e87454440e328326106, 0x96e87454440e32832e106, 0x96e87454441e328326106, 0x96e87454441e32832e106, 0x96e87654252e404326106, 0x96e87654252e414326106, 0x96e87654253e404326106, 0x96e87654253e414326106, 0x96e87654440e328326106, 0x96e87654440e32832e106, 0x96e87654441e328326106, 0x96e87654441e32832e106, 0x96e876548404328326106, 0x96e87654840432832e106, 0x96e876548414328326106, 0x96e87654841432832e106, 0x96e876548524404326106, 0x96e876548524414326106, 0x96e876548534404326106]
def part23 : List Nat := [0x96e876548534414326106, 0x96e87853e42642810810e, 0x96e87853e42e42810810e, 0x96e87e548404328326106, 0x96e87e54840432832e106, 0x96e87e548414328326106, 0x96e87e54841432832e106, 0x96e87e548524404326106, 0x96e87e548524414326106, 0x96e87e548534404326106, 0x96e87e548534414326106, 0x97280e61e54432832e106, 0x97280e64e54432832e106, 0x97281e60e54432832e106, 0x97281e64e54432832e106, 0x97282e65e64232610810e, 0x97283e65e64232610810e, 0x97284e60e54432832e106, 0x97284e61e54432832e106, 0x97480261253e53642e108, 0x97480261254e32632e108, 0x97481260253e53642e108, 0x97481260254e32632e108, 0x97482263260e54e328106]
def part24 : List Nat := [0x97482263261e54e328106, 0x97483262260e54e328106, 0x97483262261e54e328106, 0x97483264252e52610e108, 0x97483264262e52610e108, 0x97483264664e52e10810e, 0x97483265242e42610810e, 0x97483265262e42610810e, 0x97483265264e42610810e, 0x97483265652e42e10e108, 0x97483265665e42e10e108, 0x97484263252e52610e108, 0x97484263262e52610e108, 0x97484263663e52e10810e, 0x97485263242e42610810e, 0x97485263262e42610810e, 0x97485263663e42e10e108, 0x97486253653e42e10e108, 0x97486453e42e42610810e, 0x97680261253e53642e108, 0x97680261254e32632e108, 0x97680e61e54432832e106, 0x97680e64e54432832e106, 0x97681260253e53642e108]
def part25 : List Nat := [0x97681260254e32632e108, 0x97681e60e54432832e106, 0x97681e64e54432832e106, 0x97682263260e54e328106, 0x97682263261e54e328106, 0x97682e65e64232610810e, 0x97683262260e54e328106, 0x97683262261e54e328106, 0x97683264252e52610e108, 0x97683264262e52610e108, 0x97683264664e52e10810e, 0x97683265242e42610810e, 0x97683265262e42610810e, 0x97683265264e42610810e, 0x97683265652e42e10e108, 0x97683265665e42e10e108, 0x97683864664852e10810e, 0x97683865665842e10e108, 0x97683e65e64232610810e, 0x97684260e54832832e106, 0x97684261e54832832e106, 0x97684263252e52610e108, 0x97684263262e52610e108, 0x97684263663e52e10810e]
def part26 : List Nat := [0x97684863663852e10810e, 0x97684875660e32832e106, 0x97684875661e32832e106, 0x97684876650e32e328106, 0x97684876651e32e328106, 0x97684e60e54432832e106, 0x97684e61e54432832e106, 0x97684e638528526106108, 0x97684e638624506216108, 0x97684e638624516206108, 0x97684e638624526106108, 0x97684e704652426326106, 0x97684e704652436326106, 0x97684e704658436426106, 0x97684e714652426326106, 0x97684e714652436326106, 0x97684e714658436426106, 0x97685263242e42610810e, 0x97685263262e42610810e, 0x97685263663e42e10e108, 0x97685473864e506426106, 0x97685473864e516426106, 0x97685863663842e10e108, 0x97685e638428426108106]
def part27 : List Nat := [0x97685e638428426404106, 0x97685e638428426414106, 0x97685e638604426218106, 0x97685e638614426208106, 0x97685e638624426108106, 0x97685e638624426404106, 0x97685e638624426414106, 0x97685e724642506326106, 0x97685e724642516326106, 0x97685e734642506326106, 0x97685e734642516326106, 0x97686253653e42e10e108, 0x97686272653e42610810e, 0x97686274653e42610810e, 0x97686453e42e42610810e, 0x97686473852642e10e106, 0x97686473852642e40e106, 0x97686473852642e41e106, 0x97686473852e42610610e, 0x97686473854e426206106, 0x97686473854e426216106, 0x97686473854e506216106, 0x97686473854e516206106, 0x97686853653842e10e108]
def part28 : List Nat := [0x97686853e42842610810e, 0x97686874652e32610810e, 0x97686874653e32610810e, 0x97686875642e32610e108, 0x97686875643e32610e108, 0x97880e61e53e53842e108, 0x97880e61e54e32832e108, 0x97881e60e53e53842e108, 0x97881e60e54e32832e108, 0x97883e64864e52e10810e, 0x97883e64e52e52810e108, 0x97883e65452e42210e106, 0x97883e65452e42240e106, 0x97883e65452e42241e106, 0x97883e65652e42210e106, 0x97883e65652e42240e106, 0x97883e65652e42241e106, 0x97883e65852e42e10e108, 0x97883e65865e42e10e108, 0x97883e65e42e42810810e, 0x97884e63863e52e10810e, 0x97884e63e52e52810e108, 0x97885e63863e42e10e108, 0x97885e63e42e42810810e]
def part29 : List Nat := [0x97886e53853e42e10e108, 0x97886e53e42e42810810e, 0x97e806644524516326106, 0x97e806644534516326106, 0x97e806644538506426106, 0x97e806648524506326106, 0x97e806648534506326106, 0x97e806648538516426106, 0x97e80665263854e216106, 0x97e80665663854e216106, 0x97e816644524506326106, 0x97e816644534506326106, 0x97e816644538516426106, 0x97e816648524516326106, 0x97e816648534516326106, 0x97e816648538506426106, 0x97e81665263854e206106, 0x97e81665663854e206106, 0x97e826642538506426106, 0x97e82664253850642e106, 0x97e826642538516426106, 0x97e82664253851642e106, 0x97e82664263852610e106, 0x97e82664263852640e106]
def part30 : List Nat := [0x97e82664263852641e106, 0x97e82664263854e206106, 0x97e82664263854e216106, 0x97e82664663852e10610e, 0x97e82664663854e206106, 0x97e82664663854e216106, 0x97e82665263842610610e, 0x97e82665663842e10e106, 0x97e82665663842e40e106, 0x97e82665663842e41e106, 0x97e838646626542206106, 0x97e838646626542216106, 0x97e83864664852e10810e, 0x97e83864e626542206106, 0x97e83864e626542216106, 0x97e83864e64852e10810e, 0x97e838656606544216106, 0x97e838656616544206106, 0x97e83865665842e10e108, 0x97e83865e606544216106, 0x97e83865e616544206106, 0x97e83865e65842e10e108, 0x97e84260e54832832e106, 0x97e84261e54832832e106]
def part31 : List Nat := [0x97e84465263842610810e, 0x97e84465432832610610e, 0x97e84465432832e10610e, 0x97e84465462432610610e, 0x97e84465463432610610e, 0x97e84465863842610610e, 0x97e84465863852610610e, 0x97e84665432832610610e, 0x97e84665432832e10610e, 0x97e84665462432610610e, 0x97e84665463432610610e, 0x97e846654638526106108, 0x97e846658328326106108, 0x97e84665832832e106108, 0x97e846658624326106108, 0x97e846658634326106108, 0x97e84665863842610610e, 0x97e84665863852610610e, 0x97e84863663852e10810e, 0x97e84863e63852e10810e, 0x97e84865e32832610810e, 0x97e84865e32832e10810e, 0x97e84865e62432610810e, 0x97e84865e63432610810e]
def part32 : List Nat := [0x97e84e638528526106108, 0x97e84e63852852610e108, 0x97e84e63852852e106108, 0x97e84e63852852e10e108, 0x97e84e638624506216108, 0x97e84e638624516206108, 0x97e84e638624526106108, 0x97e84e63862452610e108, 0x97e84e654638526106108, 0x97e84e65463852610e108, 0x97e84e658328326106108, 0x97e84e65832832610e108, 0x97e84e65832832e106108, 0x97e84e65832832e10e108, 0x97e84e658624326106108, 0x97e84e65862432610e108, 0x97e84e658634326106108, 0x97e84e65863432610e108, 0x97e85464240432632e106, 0x97e85464241432632e106, 0x97e85464263852610e108, 0x97e85464432832610e106, 0x97e85464432832e10e106, 0x97e85464462432610e106]
def part33 : List Nat := [0x97e85464463432610e106, 0x97e85464863842610e106, 0x97e85464863842640e106, 0x97e85464863842641e106, 0x97e85464863852610e106, 0x97e85464863852640e106, 0x97e85464863852641e106, 0x97e85664240432632e106, 0x97e85664241432632e106, 0x97e856642524506326106, 0x97e856642524516326106, 0x97e856642534506326106, 0x97e856642534516326106, 0x97e85664432832610e106, 0x97e85664432832e10e106, 0x97e85664462432610e106, 0x97e85664463432610e106, 0x97e856644638426108106, 0x97e856644638426404106, 0x97e856644638426414106, 0x97e856648328326108106, 0x97e85664832832e108106, 0x97e856648404326328106, 0x97e856648414326328106]
def part34 : List Nat := [0x97e856648624326108106, 0x97e856648634326108106, 0x97e85664863842610e106, 0x97e85664863842640e106, 0x97e85664863842641e106, 0x97e85664863852610e106, 0x97e85664863852640e106, 0x97e85664863852641e106, 0x97e85664e538506426106, 0x97e85664e538516426106, 0x97e85863663842e10e108, 0x97e85863e63842e10e108, 0x97e85864e32832610e108, 0x97e85864e32832e10e108, 0x97e85864e40432832e106, 0x97e85864e41432832e106, 0x97e85864e62432610e108, 0x97e85864e63432610e108, 0x97e85e638428426108106, 0x97e85e63842842610810e, 0x97e85e638428426404106, 0x97e85e638428426414106, 0x97e85e63842842e108106, 0x97e85e63842842e10810e]
def part35 : List Nat := [0x97e85e63842842e404106, 0x97e85e63842842e414106, 0x97e85e638604426218106, 0x97e85e638614426208106, 0x97e85e638624426108106, 0x97e85e63862442610810e, 0x97e85e638624426404106, 0x97e85e638624426414106, 0x97e85e644638426108106, 0x97e85e64463842610810e, 0x97e85e644638426404106, 0x97e85e644638426414106, 0x97e85e648328326108106, 0x97e85e64832832610810e, 0x97e85e64832832e108106, 0x97e85e64832832e10810e, 0x97e85e648404326328106, 0x97e85e64840432e328106, 0x97e85e648414326328106, 0x97e85e64841432e328106, 0x97e85e648624326108106, 0x97e85e64862432610810e, 0x97e85e648634326108106, 0x97e85e64863432610810e]
def part36 : List Nat := [0x97e86454240432e326106, 0x97e86454241432e326106, 0x97e86454452440e326106, 0x97e86454452441e326106, 0x97e86454453440e326106, 0x97e86454453441e326106, 0x97e86654240432e326106, 0x97e86654241432e326106, 0x97e86654452440e326106, 0x97e86654452441e326106, 0x97e86654453440e326106, 0x97e86654453441e326106, 0x97e866548404328326106, 0x97e866548414328326106, 0x97e866548524404326106, 0x97e866548524414326106, 0x97e866548534404326106, 0x97e866548534414326106, 0x97e86853653842e10e108, 0x97e86853e42842610810e, 0x97e86853e42842e10810e, 0x97e86853e53842e10e108, 0x97e86854e40432e328106, 0x97e86854e41432e328106]
def part37 : List Nat := [0x97e86e548404328326106, 0x97e86e54840432832e106, 0x97e86e548414328326106, 0x97e86e54841432832e106, 0x97e86e548524404326106, 0x97e86e548524414326106, 0x97e86e548534404326106, 0x97e86e548534414326106, 0x98270e62251e432328106, 0x98270e62254e432328106, 0x98270e63251e422328106, 0x98270e63254e422328106, 0x98270e64451e32e328106, 0x98270e64454e32e328106, 0x98271e62250e432328106, 0x98271e62254e432328106, 0x98271e63250e422328106, 0x98271e63254e422328106, 0x98271e64450e32e328106, 0x98271e64454e32e328106, 0x98272e60254e512326108, 0x98272e61254e502326108, 0x98272e64253e32610810e, 0x98272e65243e32610e108]
def part38 : List Nat := [0x98272e65264e32610e108, 0x98273e60254e512326108, 0x98273e61254e502326108, 0x98273e64252e32610810e, 0x98273e65242e32610e108, 0x98273e65264e32610e108, 0x98274e60252e512326108, 0x98274e60253e512326108, 0x98274e61252e502326108, 0x98274e61253e502326108, 0x98274e62250e432328106, 0x98274e62251e432328106, 0x98274e63250e422328106, 0x98274e63251e422328106, 0x98274e64450e32e328106, 0x98274e64451e32e328106, 0x98274e65232e32610e108, 0x98274e65262e32610e108, 0x98274e65263e32610e108, 0x98274e65432832e10610e, 0x98274e73264652e10810e, 0x98274e73265242610810e, 0x98275e64232e32610810e, 0x98275e64262e32610810e]
def part39 : List Nat := [0x98275e64263e32610810e, 0x98275e64432832e10e106, 0x98275e64440e32e328106, 0x98275e64441e32e328106, 0x98275e73264252610e108, 0x98275e73265642e10e108, 0x98276e54440e32832e106, 0x98276e54441e32832e106, 0x98276e64252e32610810e, 0x98276e64253e32610810e, 0x98276e65242e32610e108, 0x98276e65243e32610e108, 0x98276e73264652e10810e, 0x98276e73265642e10e108, 0x98276e74263652e10810e, 0x98276e75263642e10e108, 0x98470262e51243e326108, 0x98470262e61254e326108, 0x98470263e51242e326108, 0x98470263e61253642e108, 0x98470263e61254e326108, 0x98470264e51232e326108, 0x98470265e51242e326108, 0x98470265e51243e326108]
def part40 : List Nat := [0x98470265e61253642e108, 0x98471262e50243e326108, 0x98471262e60254e326108, 0x98471263e50242e326108, 0x98471263e60253642e108, 0x98471263e60254e326108, 0x98471264e50232e326108, 0x98471265e50242e326108, 0x98471265e50243e326108, 0x98471265e60253642e108, 0x98472264e53232810610e, 0x98472265e43232810e106, 0x98472265e43240e328106, 0x98472265e43241e328106, 0x98473264e52232810610e, 0x98473264e64652e10810e, 0x98473265e42232810e106, 0x98473265e42240e328106, 0x98473265e42241e328106, 0x98473265e64252610e108, 0x98473265e65642e10e108, 0x98474263e63652e10810e, 0x98474265e32632e10810e, 0x98474265e63252610e108]
def part41 : List Nat := [0x98474272e65e32610810e, 0x98474273e63652e10810e, 0x98474273e65e32610810e, 0x98474465e32e32810e106, 0x98475263e63642e10e108, 0x98475264e32632e10e108, 0x98475264e63242610810e, 0x98475270e64e32832e106, 0x98475271e64e32832e106, 0x98475272e64e32610e108, 0x98475273e63642e10e108, 0x98475273e64e32610e108, 0x98475464e32e32810610e, 0x98476253e53642e10e108, 0x98476270e54e32e328106, 0x98476271e54e32e328106, 0x98476273e53642e10e108, 0x98476275e53642e10e108, 0x98476462e53e42610810e, 0x98476464e53e42610810e, 0x98670262e51243e326108, 0x98670262e61254e326108, 0x98670263e51242e326108, 0x98670263e61253642e108]
def part42 : List Nat := [0x98670263e61254e326108, 0x98670264e51232e326108, 0x98670265e51242e326108, 0x98670265e51243e326108, 0x98670265e61253642e108, 0x98670e62251e432328106, 0x98670e62254e432328106, 0x98670e63251e422328106, 0x98670e63254e422328106, 0x98670e64451e32e328106, 0x98670e64454e32e328106, 0x98671262e50243e326108, 0x98671262e60254e326108, 0x98671263e50242e326108, 0x98671263e60253642e108, 0x98671263e60254e326108, 0x98671264e50232e326108, 0x98671265e50242e326108, 0x98671265e50243e326108, 0x98671265e60253642e108, 0x98671e62250e432328106, 0x98671e62254e432328106, 0x98671e63250e422328106, 0x98671e63254e422328106]
def part43 : List Nat := [0x98671e64450e32e328106, 0x98671e64454e32e328106, 0x98672264e53232810610e, 0x98672265e43232810e106, 0x98672265e43240e328106, 0x98672265e43241e328106, 0x98672e60254e512326108, 0x98672e61254e502326108, 0x98672e64253e32610810e, 0x98672e65243e32610e108, 0x98672e65264e32610e108, 0x98673264e52232810610e, 0x98673264e64652e10810e, 0x98673265e42232810e106, 0x98673265e42240e328106, 0x98673265e42241e328106, 0x98673265e64252610e108, 0x98673265e65642e10e108, 0x98673864864652e10810e, 0x98673865865642e10e108, 0x98673e60254e512326108, 0x98673e61254e502326108, 0x98673e64252e32610810e, 0x98673e65242e32610e108]
def part44 : List Nat := [0x98673e65264e32610e108, 0x98674263e63652e10810e, 0x98674264850e32e328106, 0x98674264851e32e328106, 0x98674265e32632e10810e, 0x98674265e63252610e108, 0x98674272e65e32610810e, 0x98674273e63652e10810e, 0x98674273e65e32610810e, 0x98674465e32e32810e106, 0x98674473864652e10810e, 0x98674473865242610810e, 0x98674863863652e10810e, 0x98674865e326328108106, 0x98674872465e32610810e, 0x98674873463652e10810e, 0x98674873465e32610810e, 0x98674e60252e512326108, 0x98674e60253e512326108, 0x98674e61252e502326108, 0x98674e61253e502326108, 0x98674e62250e432328106, 0x98674e62251e432328106, 0x98674e63250e422328106]
def part45 : List Nat := [0x98674e63251e422328106, 0x98674e64450e32e328106, 0x98674e64451e32e328106, 0x98674e65232e32610e108, 0x98674e65262e32610e108, 0x98674e65263e32610e108, 0x98674e65432832e10610e, 0x98674e654638526106108, 0x98674e658328326106108, 0x98674e658624326106108, 0x98674e658634326106108, 0x98674e73264652e10810e, 0x98674e73265242610810e, 0x98675263e63642e10e108, 0x98675264e32632e10e108, 0x98675264e63242610810e, 0x98675270e64e32832e106, 0x98675271e64e32832e106, 0x98675272e64e32610e108, 0x98675273e63642e10e108, 0x98675273e64e32610e108, 0x98675464e32e32810610e, 0x98675473864252610e108, 0x98675473865642e10e108]
def part46 : List Nat := [0x98675863863642e10e108, 0x98675864e326328106108, 0x98675870464e32832e106, 0x98675871464e32832e106, 0x98675872464e32610e108, 0x98675873463642e10e108, 0x98675873464e32610e108, 0x98675e64232e32610810e, 0x98675e64262e32610810e, 0x98675e64263e32610810e, 0x98675e64432832e10e106, 0x98675e64440e32e328106, 0x98675e64441e32e328106, 0x98675e644638426108106, 0x98675e644638426404106, 0x98675e644638426414106, 0x98675e648328326108106, 0x98675e648404326328106, 0x98675e648414326328106, 0x98675e648624326108106, 0x98675e648634326108106, 0x98675e73264252610e108, 0x98675e73265642e10e108, 0x98676253e53642e10e108]
def part47 : List Nat := [0x98676264852e32610810e, 0x98676264853e32610810e, 0x98676265842e32610e108, 0x98676265843e32610e108, 0x98676270e54e32e328106, 0x98676271e54e32e328106, 0x98676273e53642e10e108, 0x98676275e53642e10e108, 0x98676462e53e42610810e, 0x98676464e53e42610810e, 0x98676473864652e10810e, 0x98676473865642e10e108, 0x98676474863652e10810e, 0x98676475863642e10e108, 0x98676853853642e10e108, 0x98676862453e42610810e, 0x98676864453e42610810e, 0x98676870454e32e328106, 0x98676871454e32e328106, 0x98676873453642e10e108, 0x98676875453642e10e108, 0x98676e54440e32832e106, 0x98676e54441e32832e106, 0x98676e548404328326106]
def part48 : List Nat := [0x98676e548414328326106, 0x98676e548524404326106, 0x98676e548524414326106, 0x98676e548534404326106, 0x98676e548534414326106, 0x98676e64252e32610810e, 0x98676e64253e32610810e, 0x98676e65242e32610e108, 0x98676e65243e32610e108, 0x98676e73264652e10810e, 0x98676e73265642e10e108, 0x98676e74263652e10810e, 0x98676e75263642e10e108, 0x98870e62e51e43e328108, 0x98870e63e51e42e328108, 0x98870e64e51e32e328108, 0x98871e62e50e43e328108, 0x98871e63e50e42e328108, 0x98871e64e50e32e328108, 0x98872e64e53e32810810e, 0x98872e65e43e32810e108, 0x98873e64e52e32810810e, 0x98873e64e64852e10810e, 0x98873e65e42e32810e108]
def part49 : List Nat := [0x98873e65e65842e10e108, 0x98874e63e63852e10810e, 0x98874e65e32832e10810e, 0x98874e65e32e32810e108, 0x98875e63e63842e10e108, 0x98875e64e32832e10e108, 0x98875e64e32e32810810e, 0x98876e53e53842e10e108, 0x98e706638544426216106, 0x98e70663854442e216106, 0x98e706638544506216106, 0x98e70663854450e216106, 0x98e70663854454e216106, 0x98e706638548426206106, 0x98e70663854842e206106, 0x98e706638548516206106, 0x98e70663854851e206106, 0x98e70663854854e206106, 0x98e716638544426206106, 0x98e71663854442e206106, 0x98e716638544516206106, 0x98e71663854451e206106, 0x98e71663854454e206106, 0x98e716638548426216106]
def part50 : List Nat := [0x98e71663854842e216106, 0x98e716638548506216106, 0x98e71663854850e216106, 0x98e71663854854e216106, 0x98e726638542426206106, 0x98e726638542426216106, 0x98e72663854242e206106, 0x98e72663854242e216106, 0x98e726638542506216106, 0x98e72663854250e216106, 0x98e726638542516206106, 0x98e72663854251e206106, 0x98e72663854254e206106, 0x98e72663854254e216106, 0x98e73860654e544216106, 0x98e73860654e548206106, 0x98e73861654e544206106, 0x98e73861654e548216106, 0x98e73862654e542206106, 0x98e73862654e542216106, 0x98e73864452652210610e, 0x98e73864452e52210610e, 0x98e73864462652210610e, 0x98e73864462e52210610e]
def part51 : List Nat := [0x98e73864652652210610e, 0x98e738646526528106108, 0x98e73864652e52210610e, 0x98e73864652e528106108, 0x98e73864662652210610e, 0x98e73864662e52210610e, 0x98e73864864652e10810e, 0x98e73864864e52e10810e, 0x98e73864e526528106108, 0x98e73864e52652810e108, 0x98e73864e52e528106108, 0x98e73864e52e52810e108, 0x98e73865442642210e106, 0x98e73865442642240e106, 0x98e73865442642241e106, 0x98e73865442e42210e106, 0x98e73865442e42240e106, 0x98e73865442e42241e106, 0x98e73865452642210e106, 0x98e73865452642240e106, 0x98e73865452642241e106, 0x98e73865452e42210e106, 0x98e73865452e42240e106, 0x98e73865452e42241e106]
def part52 : List Nat := [0x98e73865462642210e106, 0x98e73865462642240e106, 0x98e73865462642241e106, 0x98e73865462e42210e106, 0x98e73865462e42240e106, 0x98e73865462e42241e106, 0x98e73865642642210e106, 0x98e73865642642240e106, 0x98e73865642642241e106, 0x98e738656426428108106, 0x98e738656426428404106, 0x98e738656426428414106, 0x98e73865642e42210e106, 0x98e73865642e42240e106, 0x98e73865642e42241e106, 0x98e73865642e428108106, 0x98e73865642e428404106, 0x98e73865642e428414106, 0x98e73865652642210e106, 0x98e73865652642240e106, 0x98e73865652642241e106, 0x98e73865652e42210e106, 0x98e73865652e42240e106, 0x98e73865652e42241e106]
def part53 : List Nat := [0x98e73865662642210e106, 0x98e73865662642240e106, 0x98e73865662642241e106, 0x98e73865662e42210e106, 0x98e73865662e42240e106, 0x98e73865662e42241e106, 0x98e73865852642e10e108, 0x98e73865852e42e10e108, 0x98e73865865642e10e108, 0x98e73865865e42e10e108, 0x98e73865e426428108106, 0x98e73865e42642810810e, 0x98e73865e426428404106, 0x98e73865e426428414106, 0x98e73865e42e428108106, 0x98e73865e42e42810810e, 0x98e73865e42e428404106, 0x98e73865e42e428414106, 0x98e74264850e32e328106, 0x98e74264851e32e328106, 0x98e74463852242610610e, 0x98e74463852242e10610e, 0x98e74463852252610610e, 0x98e74463852252e10610e]
def part54 : List Nat := [0x98e74463862250621610e, 0x98e74463862250621e10e, 0x98e74463862251620610e, 0x98e74463862251620e10e, 0x98e74463862252610610e, 0x98e74463862252e10610e, 0x98e74463862652e10610e, 0x98e74473864652e10810e, 0x98e74473865242610810e, 0x98e74663852242610610e, 0x98e74663852242e10610e, 0x98e74663852252610610e, 0x98e74663852252e10610e, 0x98e746638528526106108, 0x98e74663852852e106108, 0x98e74663862250621610e, 0x98e74663862250621e10e, 0x98e74663862251620610e, 0x98e74663862251620e10e, 0x98e74663862252610610e, 0x98e74663862252e10610e, 0x98e746638624506216108, 0x98e746638624516206108, 0x98e746638624526106108]
def part55 : List Nat := [0x98e74663862652e10610e, 0x98e74663862654e206106, 0x98e74663862654e216106, 0x98e74665832832e10e108, 0x98e746704652426326106, 0x98e746704652436326106, 0x98e746704658436426106, 0x98e746714652426326106, 0x98e746714652436326106, 0x98e746714658436426106, 0x98e74863852e42610810e, 0x98e74863852e42e10810e, 0x98e74863863652e10810e, 0x98e74863863e52e10810e, 0x98e74865632e32810810e, 0x98e74865832630e21e106, 0x98e74865832630e21e10e, 0x98e74865832631e20e106, 0x98e74865832631e20e10e, 0x98e74865832e30621610e, 0x98e74865832e30621e10e, 0x98e74865832e30e21610e, 0x98e74865832e30e21e106, 0x98e74865832e30e21e10e]
def part56 : List Nat := [0x98e74865832e31620610e, 0x98e74865832e31620e10e, 0x98e74865832e31e20610e, 0x98e74865832e31e20e106, 0x98e74865832e31e20e10e, 0x98e74865e326328108106, 0x98e74865e32632810810e, 0x98e74865e32e328108106, 0x98e74865e32e32810810e, 0x98e74872465e32610810e, 0x98e74873463652e10810e, 0x98e74873465e32610810e, 0x98e74e638528526106108, 0x98e74e63852852610e108, 0x98e74e63852852e106108, 0x98e74e63852852e10e108, 0x98e74e638624506216108, 0x98e74e638624516206108, 0x98e74e638624526106108, 0x98e74e63862452610e108, 0x98e74e654638526106108, 0x98e74e65463852610e108, 0x98e74e658328326106108, 0x98e74e65832832610e108]
def part57 : List Nat := [0x98e74e65832832e106108, 0x98e74e65832832e10e108, 0x98e74e658624326106108, 0x98e74e65862432610e108, 0x98e74e658634326106108, 0x98e74e65863432610e108, 0x98e75463842242610e106, 0x98e75463842242640e106, 0x98e75463842242641e106, 0x98e75463842242e10e106, 0x98e75463842242e40e106, 0x98e75463842242e41e106, 0x98e75463860242621e106, 0x98e75463860242621e10e, 0x98e75463861242620e106, 0x98e75463861242620e10e, 0x98e75463862242610e106, 0x98e75463862242640e106, 0x98e75463862242641e106, 0x98e75463862242e10e106, 0x98e75463862242e40e106, 0x98e75463862242e41e106, 0x98e75463862642e10e106, 0x98e75463862642e40e106]
def part58 : List Nat := [0x98e75463862642e41e106, 0x98e75473864252610e108, 0x98e75473865642e10e108, 0x98e75663842242610e106, 0x98e75663842242640e106, 0x98e75663842242641e106, 0x98e75663842242e10e106, 0x98e75663842242e40e106, 0x98e75663842242e41e106, 0x98e756638428426108106, 0x98e756638428426404106, 0x98e756638428426414106, 0x98e75663842842e108106, 0x98e75663842842e404106, 0x98e75663842842e414106, 0x98e75663860242621e106, 0x98e75663860242621e10e, 0x98e756638604426218106, 0x98e75663860654e216106, 0x98e75663861242620e106, 0x98e75663861242620e10e, 0x98e756638614426208106, 0x98e75663861654e206106, 0x98e75663862242610e106]
def part59 : List Nat := [0x98e75663862242640e106, 0x98e75663862242641e106, 0x98e75663862242e10e106, 0x98e75663862242e40e106, 0x98e75663862242e41e106, 0x98e756638624426108106, 0x98e756638624426404106, 0x98e756638624426414106, 0x98e75663862642e10e106, 0x98e75663862642e40e106, 0x98e75663862642e41e106, 0x98e75664832832e10810e, 0x98e756724642506326106, 0x98e756724642516326106, 0x98e756734642506326106, 0x98e756734642516326106, 0x98e75673864e506426106, 0x98e75673864e516426106, 0x98e75863863642e10e108, 0x98e75863863e42e10e108, 0x98e75864632e32810e108, 0x98e75864e326328106108, 0x98e75864e32632810e108, 0x98e75864e32e328106108]
def part60 : List Nat := [0x98e75864e32e32810e108, 0x98e75870464e32832e106, 0x98e75871464e32832e106, 0x98e75872464e32610e108, 0x98e75873463642e10e108, 0x98e75873464e32610e108, 0x98e75e638428426108106, 0x98e75e63842842610810e, 0x98e75e638428426404106, 0x98e75e638428426414106, 0x98e75e63842842e108106, 0x98e75e63842842e10810e, 0x98e75e63842842e404106, 0x98e75e63842842e414106, 0x98e75e638604426218106, 0x98e75e638614426208106, 0x98e75e638624426108106, 0x98e75e63862442610810e, 0x98e75e638624426404106, 0x98e75e638624426414106, 0x98e75e644638426108106, 0x98e75e64463842610810e, 0x98e75e644638426404106, 0x98e75e644638426414106]
def part61 : List Nat := [0x98e75e648328326108106, 0x98e75e64832832610810e, 0x98e75e64832832e108106, 0x98e75e64832832e10810e, 0x98e75e648404326328106, 0x98e75e64840432e328106, 0x98e75e648414326328106, 0x98e75e64841432e328106, 0x98e75e648624326108106, 0x98e75e64862432610810e, 0x98e75e648634326108106, 0x98e75e64863432610810e, 0x98e76264852e32610810e, 0x98e76264853e32610810e, 0x98e76265842e32610e108, 0x98e76265843e32610e108, 0x98e76473864652e10810e, 0x98e76473865642e10e108, 0x98e76474863652e10810e, 0x98e76475863642e10e108, 0x98e76663852642e10e106, 0x98e76663852642e40e106, 0x98e76663852642e41e106, 0x98e76663852e42610610e]
def part62 : List Nat := [0x98e76663854e426206106, 0x98e76663854e426216106, 0x98e76663854e506216106, 0x98e76663854e516206106, 0x98e76673852642e10e106, 0x98e76673852642e40e106, 0x98e76673852642e41e106, 0x98e76673852e42610610e, 0x98e76673854e426206106, 0x98e76673854e426216106, 0x98e76673854e506216106, 0x98e76673854e516206106, 0x98e76853853642e10e108, 0x98e76853853e42e10e108, 0x98e76862453e42610810e, 0x98e76864453e42610810e, 0x98e76870454e32e328106, 0x98e76871454e32e328106, 0x98e76873453642e10e108, 0x98e76875453642e10e108, 0x98e76e548404328326106, 0x98e76e54840432832e106, 0x98e76e548414328326106, 0x98e76e54841432832e106]
def part63 : List Nat := [0x98e76e548524404326106, 0x98e76e548524414326106, 0x98e76e548534404326106, 0x98e76e548534414326106]
def rows : List Nat := [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, part18, part19, part20, part21, part22, part23, part24, part25, part26, part27, part28, part29, part30, part31, part32, part33, part34, part35, part36, part37, part38, part39, part40, part41, part42, part43, part44, part45, part46, part47, part48, part49, part50, part51, part52, part53, part54, part55, part56, part57, part58, part59, part60, part61, part62, part63].flatten
end TapFourBase

abbrev Tap.four_threshold_low.Statement : Prop := ¬ HasSize 4 (sym 28) 6
abbrev Tap.four_threshold_cover.Statement : Prop :=
  ∀ D : List Gate, D.length=7 → Computes 4 D 10 (sym 28) →
    ∃ x ∈ TapFourBase.rows, Reach 4 D (unpack 7 x)
abbrev Tap.four_threshold_checks.Statement : Prop := TapFourBase.rows.all TapFourBase.safe = true
