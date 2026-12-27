import Collatz.Community.Ledger.TriplingMixedMergeStructure
import Collatz.Community.Ledger.TriplingMixedMergeNumericRange0
import Collatz.Community.Ledger.TriplingMixedMergeNumericRange1
import Collatz.Community.Ledger.TriplingMixedMergeNumericRange2
import Collatz.Community.Ledger.TriplingMixedMergeNumericRange3
import Collatz.Community.Ledger.TriplingMixedMergeNumericRange4

namespace CollatzConjecture.TriplingMixedMergeAffine
namespace OrbitScreen
set_option maxRecDepth 32768

/-- Signed endpoints indexed by the number of doubling letters. The final
constructor can be recovered from the parity of any endpoint other than 1. -/
private inductive EndPoint : ℕ → ℕ → Prop
  | root : EndPoint 0 1
  | double {h v} : EndPoint h v → EndPoint (h+1) (2*v)
  | inverse {h v z} : EndPoint h v → 3*z=2*v+1 → EndPoint h z

private theorem append_signed {w : List Letter} {u v : ℕ} (path : Signed w u v)
    {h : ℕ} (start : EndPoint h u) : EndPoint (h+doublings w) v := by
  induction path generalizing h with
  | nil => simpa [doublings] using start
  | double rest ih =>
    simpa [doublings,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (EndPoint.double start)
  | inverse eq rest ih => simpa [doublings] using ih (EndPoint.inverse start eq)

private theorem endpoint_invariant {h v : ℕ} (path : EndPoint h v) :
    0<v ∧ (v=1 → h=0) := by
  induction path with
  | root => exact ⟨by decide,fun _ => rfl⟩
  | double pre ih => omega
  | inverse pre eq ih => omega

private theorem possible_of_endpoint (fuel : ℕ) {h v : ℕ} (vp : EndPoint h v) :
    signedPossible fuel h v=true := by
  induction fuel generalizing h v with
  | zero => rfl
  | succ f ih =>
    by_cases one : v=1
    · have hz := (endpoint_invariant vp).2 one
      simp [signedPossible,one,hz]
    · cases vp with
      | root => contradiction
      | @double h v pre =>
        have hmod : (2*v)%2=0 := by omega
        have half : 2*v/2=v := by omega
        simpa [signedPossible,one,hmod,half] using ih pre
      | @inverse h u _ pre eq =>
        have hmod : v%2≠0 := by omega
        have back : (3*v-1)/2=u := by omega
        simpa [signedPossible,one,hmod,back] using ih pre

/-- The checked unsigned band and signed endpoint filter must reject every
genuine checkpoint from a signed word, at every height. -/
theorem checkpoint_not_clear {w : List Letter} {v : ℕ} (path : Signed w 1 v) :
    clear (2^(doublings w)*9593-v)=false := by
  let h:=doublings w
  let y:=2^h*9593-v
  obtain ⟨vp,vb⟩:=signed_bounds path (by decide)
  have b : v≤2^h := by simpa [h] using vb
  have pp : 0<2^h := by positivity
  have lo : 2^h*9592≤y := by dsimp [y]; omega
  have hi : y<2^h*9593 := by dsimp [y]; omega
  have low : 2^h≤y/9592 := (Nat.le_div_iff_mul_le (by decide)).mpr lo
  have high : y/9592<2^(h+1) := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rw [pow_succ];omega)
  have idx : (y/9592).log2=h := (Nat.log2_eq_iff (by omega)).mpr ⟨low,high⟩
  have amount : 9593*2^h-y=v := by dsimp [y]; omega
  have endpoint : EndPoint h v := by simpa [h] using append_signed path EndPoint.root
  change clear y=false
  simp only [clear,ite_eq_right (show ¬y<9592 by omega),idx,ite_eq_right (show ¬9593*2^h≤y by omega),amount,
    possible_of_endpoint (5*h+1) endpoint]
  rfl

theorem orbitNext_eq (n : ℕ) : orbitNext n=shortcutStep n := by
  simp [orbitNext,shortcutStep,Nat.even_iff]

private theorem small_closed {n : ℕ} (small : n≤2) (i : ℕ) :
    shortcutStep^[i] n ≤ 2 := by
  induction i generalizing n with
  | zero => simpa
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    interval_cases n <;> decide

/-- A successful finite replay either consumes a checked clock, or reaches
the invariant set {0,1,2} and thus covers all subsequently requested clocks. -/
theorem orbitSafe_sound {n fuel : ℕ} (safe : orbitSafe fuel n=true) (i : ℕ) :
    clear (shortcutStep^[i] n)=true := by
  by_cases small : n≤2
  · have later := small_closed small i
    simp [clear,show shortcutStep^[i] n<9592 by omega]
  induction fuel generalizing n i with
  | zero => simp [orbitSafe,small] at safe
  | succ f ih =>
    obtain ⟨now,more⟩ : clear n=true ∧ orbitSafe f (orbitNext n)=true := by
      simpa [orbitSafe,small] using safe
    cases i with
    | zero => simpa using now
    | succ j =>
      rw [Function.iterate_succ_apply,←orbitNext_eq]
      by_cases little : orbitNext n≤2
      · have later:=small_closed little j
        simp [clear,show shortcutStep^[j] (orbitNext n)<9592 by omega]
      · exact ih more j little

/-- CRT in the original target coordinate, together with its literal size cut. -/
theorem target_index {m : ℕ} (cap : 4*m<27*196609*9593)
    (tower : 2048∣m+1) (res : m%243=67) :
    ∃ j, j<25582 ∧ m=20479+497664*j := by
  have tc : m ≡ 20479 [MOD 2048] := by
    obtain ⟨q,hq⟩ := tower
    change m%2048=20479%2048
    omega
  have ac : m ≡ 20479 [MOD 243] := by
    change m%243=20479%243
    simpa using res
  have combined : m ≡ 20479 [MOD 497664] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 2048 243)).mp ⟨tc,ac⟩
  change m%497664=20479%497664 at combined
  exact ⟨m/497664,by omega,by omega⟩

#print axioms checkpoint_not_clear
#print axioms orbitSafe_sound
#print axioms target_index
end OrbitScreen
end CollatzConjecture.TriplingMixedMergeAffine

namespace CollatzConjecture.TriplingMixedMergeAffine.OrbitScreen

theorem all_chunks (j : ℕ) (hj : j < 100) :
    block (j*256) (min 256 (25582-j*256)) = true := by
  interval_cases j
  · exact checked000
  · exact checked001
  · exact checked002
  · exact checked003
  · exact checked004
  · exact checked005
  · exact checked006
  · exact checked007
  · exact checked008
  · exact checked009
  · exact checked010
  · exact checked011
  · exact checked012
  · exact checked013
  · exact checked014
  · exact checked015
  · exact checked016
  · exact checked017
  · exact checked018
  · exact checked019
  · exact checked020
  · exact checked021
  · exact checked022
  · exact checked023
  · exact checked024
  · exact checked025
  · exact checked026
  · exact checked027
  · exact checked028
  · exact checked029
  · exact checked030
  · exact checked031
  · exact checked032
  · exact checked033
  · exact checked034
  · exact checked035
  · exact checked036
  · exact checked037
  · exact checked038
  · exact checked039
  · exact checked040
  · exact checked041
  · exact checked042
  · exact checked043
  · exact checked044
  · exact checked045
  · exact checked046
  · exact checked047
  · exact checked048
  · exact checked049
  · exact checked050
  · exact checked051
  · exact checked052
  · exact checked053
  · exact checked054
  · exact checked055
  · exact checked056
  · exact checked057
  · exact checked058
  · exact checked059
  · exact checked060
  · exact checked061
  · exact checked062
  · exact checked063
  · exact checked064
  · exact checked065
  · exact checked066
  · exact checked067
  · exact checked068
  · exact checked069
  · exact checked070
  · exact checked071
  · exact checked072
  · exact checked073
  · exact checked074
  · exact checked075
  · exact checked076
  · exact checked077
  · exact checked078
  · exact checked079
  · exact checked080
  · exact checked081
  · exact checked082
  · exact checked083
  · exact checked084
  · exact checked085
  · exact checked086
  · exact checked087
  · exact checked088
  · exact checked089
  · exact checked090
  · exact checked091
  · exact checked092
  · exact checked093
  · exact checked094
  · exact checked095
  · exact checked096
  · exact checked097
  · exact checked098
  · exact checked099

theorem all_targets (j : ℕ) (hj : j < 25582) : raySafe j = true := by
  have inside := all_chunks (j/256) (by omega)
  have sub := List.all_eq_true.mp inside (j%256) (List.mem_range.mpr (by omega))
  simpa [show j/256*256+j%256=j by omega] using sub

#print axioms all_targets
end CollatzConjecture.TriplingMixedMergeAffine.OrbitScreen

namespace CollatzConjecture.TriplingMixedMergeAffine

/-- At the corrected mixed point (E, β) = (11, 9592), no positive target
satisfying the endpoint price and address can ever reach a signed checkpoint.
The replay covers every natural iterate, including all clocks after reaching 1. -/
theorem orbit_excludes_signed_checkpoint {m v : ℕ} {w : List Letter}
    (signed : Signed w 1 v) (_hm : 0< m) (cap : 4*m<27*196609*9593)
    (tower : 2048 ∣ m+1) (res : m%243=67) (i : ℕ) :
    shortcutStep^[i] m ≠ 2^(doublings w)*9593-v := by
  obtain ⟨j,hj,rfl⟩ := OrbitScreen.target_index cap tower res
  have safe := OrbitScreen.orbitSafe_sound (fuel:=498) (n:=20479+497664*j)
    (OrbitScreen.all_targets j hj) i
  intro same
  rw [same,OrbitScreen.checkpoint_not_clear signed] at safe
  contradiction

#print axioms orbit_excludes_signed_checkpoint
end CollatzConjecture.TriplingMixedMergeAffine


/-! @mali's finite single-merge certificate model and @konradburnik's
corrected E=11 witness. The finite menu theorem also allows the choice
of a line to depend arbitrarily upon the individual positive input. -/
namespace CollatzConjecture.TriplingMixedMergeObstruction
open TriplingMixedMergeAffine TriplingMixedMergeCover

theorem no_mixed_line {E : ℕ} (hE : 11≤E) :
    ¬ Nonempty (NormalizedLine E 9592 196609) :=
  no_normalized_of_orbit_screen hE orbit_excludes_signed_checkpoint

theorem no_finite_menu {E : ℕ} (hE : 11≤E) (menu : List Line) :
    ¬ FiniteMenuCovers E 196609 menu := fun h => no_mixed_line hE (mixed_of_cover h)

/-- The original congruence cover with K=196609, physical z>0 prime to
three, the literal terminal residue 67 modulo 972, binary tail and node fees. -/
theorem no_finite_congruence_cover {E : ℕ} (hE : 11≤E) (cells : List CellLine) :
    ¬ CongruenceCover E 196609 cells :=
  fun h => no_finite_menu hE _ (menu_of_congruence_cover h)

theorem missed_arithmetic_progression {E : ℕ} (hE : 11≤E) (menu : List Line) (B : ℕ) :
    ∃ R M : ℕ, 0<M ∧ ∀ t : ℕ, B<R+M*t ∧ (R+M*t)%3≠0 ∧
      ∀ l∈menu, ¬ Applies E 196609 (R+M*t) l :=
  missing_progression (no_mixed_line hE) menu B

private def words : ℕ → List (List Letter)
  | 0 => [[]]
  | n+1 => [[]] ++ (words n).map (Letter.D :: ·) ++ (words n).map (Letter.I :: ·)

private theorem word_mem {n : ℕ} {w : List Letter} (h : w.length≤n) : w∈words n := by
  induction n generalizing w with
  | zero => have z : w=[] := List.length_eq_zero_iff.mp (by omega);simp [z,words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons l w =>
      have mem := ih (w:=w) (by simpa using h)
      cases l <;> simp [words,mem]

private def menuAt (I D : ℕ) : List Line :=
  (List.range (I+1)).flatMap (fun i => Line.drop i :: (words D).map (Line.merge i))

/-- No choice rule with bounded forward and reverse clocks succeeds on the
arithmetic progression, even when it selects different words at every input. -/
theorem bounded_clocks_miss_progression {E : ℕ} (hE : 11≤E) (I D B : ℕ) :
    ∃ R M : ℕ, 0<M ∧ ∀ t : ℕ, B<R+M*t ∧ (R+M*t)%3≠0 ∧
      ∀ i≤I, ¬ Applies E 196609 (R+M*t) (.drop i) ∧
        ∀ w : List Letter, w.length≤D → ¬ Applies E 196609 (R+M*t) (.merge i w) := by
  obtain ⟨R,M,pos,ray⟩ := missed_arithmetic_progression hE (menuAt I D) B
  refine ⟨R,M,pos,?_⟩
  intro t
  obtain ⟨sz,unit,absent⟩ := ray t
  refine ⟨sz,unit,fun i hi => ⟨absent _ ?_,fun w hw => absent _ ?_⟩⟩
  · exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),by simp⟩
  · exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),
      List.mem_cons_of_mem _ (List.mem_map.mpr ⟨w,word_mem hw,rfl⟩)⟩

#print axioms no_finite_congruence_cover
#print axioms missed_arithmetic_progression
#print axioms bounded_clocks_miss_progression
end CollatzConjecture.TriplingMixedMergeObstruction
