import Tap.Statements
open Circuits

/-- A circuit read from a number has as many gates as were asked for. -/
private theorem unpack_length : ∀ (n x : Nat), (unpack n x).length = n
  | 0, _ => rfl
  | n + 1, x => by simp [unpack, unpack_length n]

/-- A circuit of 12 gates for "at least 3 of 6" would be, by `tap_reduction`, a smallest circuit for
"at least 2 of 5" that two taps turn into "at least 3 of 5". By `ListComplete` that circuit can be
rearranged into a row of the table, and by `reach_keeps_taps` the row then has two such taps. But every
row passes the check (`table_free`), and the check means that no two taps do (`tap_free_sound`). -/
theorem Tap.three_of_six_by_taps (hR : Tap.tap_reduction.Statement) (hI : Tap.reach_keeps_taps.Statement)
    (hT : Tap.table_free.Statement) (hS : Tap.tap_free_sound.Statement) (hF : Tap.far_rows.Statement)
    (hU : Tap.unpack_k.Statement) :
    Tap.three_of_six.Statement := by
  intro hL h10 hC
  obtain ⟨C, out, hlen, hcomp⟩ := hC
  obtain ⟨D, hD, hDc, hDt⟩ :=
    hR 5 10 0b1111000 true C out (by decide) (by decide) (by decide) (by decide) (by decide) hlen hcomp h10
  obtain ⟨x, hx, hreach⟩ := hL D hD hDc
  have ht : HasTaps 5 (unpack 10 x) (sym 0b111000) := hI 5 D (unpack 10 x) 0b111000 hreach hDt
  have hx' : x ∈ chunks.flatten.flatten := hx
  obtain ⟨b, hb, hxb⟩ := List.mem_flatten.mp hx'
  obtain ⟨c, hc, hbc⟩ := List.mem_flatten.mp hb
  have hT' : chunks.all (fun c => c.all blockFree) = true := hT
  have h1 : c.all blockFree = true := List.all_eq_true.mp hT' c hc
  have h2 : b.all rowFree = true := List.all_eq_true.mp h1 b hbc
  have h3 : rowFree x = true := List.all_eq_true.mp h2 x hxb
  have h4 : tapFreeB 5 (unpack 10 x) 14 farRows5 = true := by
    have hu := hU Bool 10 x (fun gs => tapFreeB 5 gs 14 farRows5)
    rw [← hu]; exact h3
  have hfree : TapFree 5 (unpack 10 x) 14 (sym 0b111000) :=
    hS 5 (unpack 10 x) 14 (sym 0b111000) farRows5 h4 hF
  obtain ⟨a, b', hab⟩ := ht
  rw [unpack_length] at hab
  exact hfree a b' hab
