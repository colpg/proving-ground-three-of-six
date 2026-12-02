import Tap.Statements
open Circuits

theorem Tap.tap_reduction_by_two_readers :
    Tap.tight_two_readers.Statement → Tap.splice_two_readers.Statement → Tap.tap_reduction.Statement := by
  intro tight splice n L v c C out hn hL a b d len comp low
  obtain ⟨size,output,i,hi,pair,first,regular⟩ := tight n L v c C out hn hL a b d len comp low
  apply splice n L v i c C out hn hL hi size output comp low pair first regular
  have change : ∀ w : Nat, w%2^n ≠ w/2%2^n → ∃ k, k<n ∧ w.testBit k ≠ w.testBit (k+1) := by
    intro w ne
    apply Classical.byContradiction
    intro no
    apply ne
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [Nat.testBit_mod_two_pow,Nat.testBit_div_two]
    by_cases hk : k<n
    · have eq : w.testBit k = w.testBit (k+1) := by
        apply Classical.byContradiction; intro neq; exact no ⟨k,hk,neq⟩
      simp [hk,eq,Nat.add_comm]
    · simp [hk]
  cases c
  · obtain ⟨k,hk,ne⟩ := change v a
    refine ⟨k,hk,?_⟩
    simpa [Nat.testBit_mod_two_pow,show k<n+1 by omega,show k+1<n+1 by omega] using ne
  · apply change (v/2)
    simpa [Nat.div_div_eq_div_mul] using b
