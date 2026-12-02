import Tap.Statements
open Circuits KardashevSmallRUP KardashevFourRUP KardashevFourNormal KardashevFourBridge
theorem Tap.four_threshold_cover_by_units (h0 : Tap.four_threshold_low.Statement) (h1 : Tap.four_t_normal.Statement) (h2 : Tap.four_tc_basis.Statement) (h3 : Tap.four_t_base_12.Statement) (h4 : Tap.four_t_base_13.Statement) (h5 : Tap.four_t_base_14.Statement) (h6 : Tap.four_t_base_15.Statement) (h7 : Tap.four_tc_s0.Statement) (h8 : Tap.four_tc_s1.Statement) : Tap.four_threshold_cover.Statement := by
  intro D n h
  obtain ⟨C,path,norm⟩ := h1 h0 D n h
  apply Classical.byContradiction
  intro bad
  have missing : ∀ x∈TapFourBase.rows,C≠unpack 7 x := fun x mem e=>bad ⟨x,mem,e ▸ path⟩
  have start : Prefix front 8577 (assignment C) := by
    intro i hi
    by_cases lt0 : i<6480
    · exact h2 C norm missing i (by omega) lt0
    by_cases lt1 : i<7020
    · exact h3 C norm missing i (by omega) lt1
    by_cases lt2 : i<7560
    · exact h4 C norm missing i (by omega) lt2
    by_cases lt3 : i<8100
    · exact h5 C norm missing i (by omega) lt3
    exact h6 C norm missing i (by omega) hi
  have terminal := h8 (assignment C) (h7 (assignment C) start) 62496 (by decide)
  have empty : front 62496=⟨0,0⟩ := rfl
  rw [empty] at terminal
  rcases terminal with ⟨i,z,_⟩ | ⟨i,z,_⟩ <;> simp at z
