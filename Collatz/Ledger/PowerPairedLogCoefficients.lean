import Collatz.Ledger.PowerPairedLogLaurent
import Collatz.Ledger.PowerPairedLogEnvelope

namespace CollatzConjecture.PowerPairedLog

/-! The coefficient certificate uses exact integer evaluation at all
three endpoints. Positivity at −1 makes coefficient bounds multiplicative. -/

set_option maxHeartbeats 2000000 in
theorem expand : Rep 8 F := by
  have t0 : Term 8 975198486528 (-6) := by
    refine ⟨by decide, by norm_num, ?_⟩
    rintro x (rfl|rfl|rfl)
    · exact ⟨20901888, by norm_num⟩
    · exact ⟨3720087, by norm_num⟩
    · exact ⟨1835008, by norm_num⟩
  have t1 : Term 8 (-1927177961472) (-5) := by
    refine ⟨by decide, by norm_num, ?_⟩
    rintro x (rfl|rfl|rfl)
    · exact ⟨-247836672, by norm_num⟩
    · exact ⟨-58812804, by norm_num⟩
    · exact ⟨-32636928, by norm_num⟩
  have t2 : Term 8 1764483637248 (-4) := by
    refine ⟨by decide, by norm_num, ?_⟩
    rintro x (rfl|rfl|rfl)
    · exact ⟨1361484288, by norm_num⟩
    · exact ⟨430782138, by norm_num⟩
    · exact ⟨268935168, by norm_num⟩
  have t3 : Term 8 (-992055859200) (-3) := by
    refine ⟨by decide, by norm_num, ?_⟩
    rintro x (rfl|rfl|rfl)
    · exact ⟨-4592851200, by norm_num⟩
    · exact ⟨-1937609100, by norm_num⟩
    · exact ⟨-1360844800, by norm_num⟩
  have t4 : Term 8 382647084480 (-2) := by
    refine ⟨by decide, by norm_num, ?_⟩
    rintro x (rfl|rfl|rfl)
    · exact ⟨10629085680, by norm_num⟩
    · exact ⟨5978860695, by norm_num⟩
    · exact ⟨4724038080, by norm_num⟩
  have t5 : Term 8 (-107108723520) (-1) := by
    refine ⟨by decide, by norm_num, ?_⟩
    rintro x (rfl|rfl|rfl)
    · exact ⟨-17851453920, by norm_num⟩
    · exact ⟨-13388590440, by norm_num⟩
    · exact ⟨-11900969280, by norm_num⟩
  have t6 : Term 8 22437573264 0 := by
    refine ⟨by decide, by norm_num, ?_⟩
    rintro x (rfl|rfl|rfl)
    · exact ⟨22437573264, by norm_num⟩
    · exact ⟨22437573264, by norm_num⟩
    · exact ⟨22437573264, by norm_num⟩
  have t7 : Term 8 (-3573453888) 1 := by
    refine ⟨by decide, by norm_num, ?_⟩
    rintro x (rfl|rfl|rfl)
    · exact ⟨-21440723328, by norm_num⟩
    · exact ⟨-28587631104, by norm_num⟩
    · exact ⟨-32161084992, by norm_num⟩
  have t8 : Term 8 434785572 2 := by
    refine ⟨by decide, by norm_num, ?_⟩
    rintro x (rfl|rfl|rfl)
    · exact ⟨15652280592, by norm_num⟩
    · exact ⟨27826276608, by norm_num⟩
    · exact ⟨35217631332, by norm_num⟩
  have t9 : Term 8 (-40217956) 3 := by
    refine ⟨by decide, by norm_num, ?_⟩
    rintro x (rfl|rfl|rfl)
    · exact ⟨-8687078496, by norm_num⟩
    · exact ⟨-20591593472, by norm_num⟩
    · exact ⟨-29318889924, by norm_num⟩
  have t10 : Term 8 2784087 4 := by
    refine ⟨by decide, by norm_num, ?_⟩
    rintro x (rfl|rfl|rfl)
    · exact ⟨3608176752, by norm_num⟩
    · exact ⟨11403620352, by norm_num⟩
    · exact ⟨18266394807, by norm_num⟩
  have t11 : Term 8 (-139862) 5 := by
    refine ⟨by decide, by norm_num, ?_⟩
    rintro x (rfl|rfl|rfl)
    · exact ⟨-1087566912, by norm_num⟩
    · exact ⟨-4582998016, by norm_num⟩
    · exact ⟨-8258711238, by norm_num⟩
  have t12 : Term 8 4820 6 := by
    refine ⟨by decide, by norm_num, ?_⟩
    rintro x (rfl|rfl|rfl)
    · exact ⟨224881920, by norm_num⟩
    · exact ⟨1263534080, by norm_num⟩
    · exact ⟨2561545620, by norm_num⟩
  have t13 : Term 8 (-102) 7 := by
    refine ⟨by decide, by norm_num, ?_⟩
    rintro x (rfl|rfl|rfl)
    · exact ⟨-28553472, by norm_num⟩
    · exact ⟨-213909504, by norm_num⟩
    · exact ⟨-487862838, by norm_num⟩
  have t14 : Term 8 1 8 := by
    refine ⟨by decide, by norm_num, ?_⟩
    rintro x (rfl|rfl|rfl)
    · exact ⟨1679616, by norm_num⟩
    · exact ⟨16777216, by norm_num⟩
    · exact ⟨43046721, by norm_num⟩
  refine (((((((((((((((Rep.mono t0).add (Rep.mono t1)).add (Rep.mono t2)).add (Rep.mono t3)).add (Rep.mono t4)).add (Rep.mono t5)).add (Rep.mono t6)).add (Rep.mono t7)).add (Rep.mono t8)).add (Rep.mono t9)).add (Rep.mono t10)).add (Rep.mono t11)).add (Rep.mono t12)).add (Rep.mono t13)).add (Rep.mono t14)).eq ?_
  intro x hx
  unfold F
  norm_num
  field_simp
  ring

theorem expandG (n : ℕ) : Rep (16*n+1) (G n) := by
  have u : Term 1 8 0 := by
    refine ⟨by decide, by norm_num, ?_⟩
    rintro x (rfl|rfl|rfl)
    · exact ⟨8, by norm_num⟩
    · exact ⟨8, by norm_num⟩
    · exact ⟨8, by norm_num⟩
  have v : Term 1 (-1) 1 := by
    refine ⟨by decide, by norm_num, ?_⟩
    rintro x (rfl|rfl|rfl)
    · exact ⟨-6, by norm_num⟩
    · exact ⟨-8, by norm_num⟩
    · exact ⟨-9, by norm_num⟩
  have h : Rep 1 (fun x => 8-x) :=
    ((Rep.mono u).add (Rep.mono v)).eq fun x _ => by norm_num; ring
  rw [show 16*n+1 = 1+8*(2*n) by omega]
  exact h.mul (expand.pow _)

#print axioms expand
#print axioms expandG
end CollatzConjecture.PowerPairedLog
