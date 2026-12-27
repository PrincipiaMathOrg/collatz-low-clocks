import Collatz.Community.Ledger.OriginalSparseSourceWallet
import Collatz.Community.Ledger.TriplingFixedHeightSparse

/-! Row 18717 supplies a live unpriced source near any sufficiently large rank.
Choose the cofactor so its fourteen-step iterate starts a long odd run. The
increase during that run protects the remainder of the original source test.
-/
namespace CollatzConjecture.OriginalSparseUnpricedSources

open Function TriplingOneFamilySparseRequests TriplingMersenneSupport
open OriginalSparseSourceWallet
open private odd_then_reserve from Collatz.Community.Ledger.TriplingFixedHeightSparse

private def ray : RequestRay :=
  ⟨113994523, 107495424, 22412235390346, 21134460321792⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem ray_mem : ray ∈ paperRequests := by
  let chunk := chunks[292]!
  have i : 292 < chunks.length := by decide +kernel
  have cm : chunk ∈ chunks := by
    dsimp only [chunk]
    rw [getElem!_pos chunks 292 i]
    exact List.getElem_mem i
  have row : (OneFamilyPaperRequestBounds.decodeChunk chunk)[27]? = some ray := by
    decide +kernel
  change ray ∈ initialRequests ++ chunks.flatMap OneFamilyPaperRequestBounds.decodeChunk
  exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨chunk, cm, List.mem_of_getElem? row⟩))

private theorem prefix_data : ∀ i : Fin 15,
    113994523 ≤ shortcutStep^[i.val] 113994523 ∧
    2^i.val ≤ shortcutSlope i.val 113994523 := by
  decide +kernel

private theorem ray_prefix (t i : ℕ) (hi : i ≤ 14) :
    source ray t ≤ shortcutStep^[i] (source ray t) := by
  let w := 2^(14-i)*(6561*t)
  have coordinate : source ray t = 113994523+2^i*w := by
    change 113994523+107495424*t = 113994523+2^i*(2^(14-i)*(6561*t))
    rw [← Nat.mul_assoc, ← pow_add, show i+(14-i)=14 by omega]
    norm_num
    ring
  conv_rhs => rw [coordinate, shortcutIterate_add_pow]
  have h := prefix_data ⟨i, by omega⟩
  rw [coordinate]
  exact Nat.add_le_add h.1 (Nat.mul_le_mul_right w h.2)

private theorem ray_tail (t : ℕ) :
    shortcutStep^[14] (source ray t) = 410843669+3^18*t := by
  rw [show source ray t = 113994523+2^14*(6561*t) by
    change 113994523+107495424*t = 113994523+2^14*(6561*t)
    norm_num
    ring, shortcutIterate_add_pow]
  rw [show shortcutStep^[14] 113994523 = 410843669 by decide +kernel,
    show shortcutSlope 14 113994523 = 59049 by decide +kernel]
  norm_num
  ring

private theorem align (a d : ℕ) (odd : d%2=1) (r : ℕ) :
    ∃ u < 2^r, 2^r ∣ a+d*u := by
  induction r with
  | zero => exact ⟨0, by decide, by simp⟩
  | succ r ih =>
    obtain ⟨u, hu, k, hk⟩ := ih
    rw [pow_succ]
    by_cases even : k%2=0
    · have e : 2*(k/2)=k := by omega
      refine ⟨u, by omega, k/2, ?_⟩
      calc
        a+d*u = 2^r*k := hk
        _ = 2^r*(2*(k/2)) := by rw [e]
        _ = (2^r*2)*(k/2) := by ring
    · have e : 2*((k+d)/2)=k+d := by omega
      refine ⟨u+2^r, by omega, (k+d)/2, ?_⟩
      calc
        a+d*(u+2^r) = a+d*u+2^r*d := by ring
        _ = 2^r*(k+d) := by rw [hk]; ring
        _ = 2^r*(2*((k+d)/2)) := congrArg (fun x => 2^r*x) e.symm
        _ = (2^r*2)*((k+d)/2) := by ring

private theorem prepend {n k fuel x : ℕ}
    (above : ∀ i < k, n ≤ shortcutStep^[i] x)
    (tail : drops n fuel (shortcutStep^[k] x)=false) :
    drops n (fuel+k) x = false := by
  induction k generalizing x with
  | zero => simpa using tail
  | succ k ih =>
    have start := above 0 (by omega)
    simp only [iterate_zero_apply] at start
    simp only [drops, Nat.not_lt.mpr start, and_false, decide_false,
      Bool.false_or]
    apply ih
    · intro i hi
      rw [← iterate_succ_apply]
      exact above (i+1) (by omega)
    · rwa [← iterate_succ_apply]

/-- There is a live unpriced source within one congruence period of the
cutoff on the maximal-slope ray. The fuel used is the actual Nat.size n. -/
theorem unpriced_source_near {B r L : ℕ} (clock : r ≤ L) (growth : 2^L ≤ 3^r)
    (room : B/196608 + 113994523+107495424*2^r < 2^L) :
    ∃ n, 0<n ∧ n ≤ B/196608 + 113994523+107495424*2^r ∧
      UnpricedSource B n := by
  let t0 := B/196608/107495424+1
  obtain ⟨u, hu, w, hw⟩ := align (410843670+3^18*t0) (3^18) (by decide) r
  let t := t0+u
  let n := source ray t
  have pn : 0<n := by
    change 0 < 113994523+107495424*t
    omega
  have tf : 107495424*t ≤ B/196608+107495424*2^r := by
    dsimp [t, t0]
    have h : 107495424*(B/196608/107495424) ≤ B/196608 := by
      simpa only [Nat.mul_comm] using Nat.div_mul_le_self (B/196608) 107495424
    have u' := Nat.mul_le_mul_left 107495424 (show 1+u ≤ 2^r by omega)
    rw [show B/196608/107495424+1+u = B/196608/107495424+(1+u) by omega, Nat.mul_add]
    omega
  have cap : n ≤ B/196608 + 113994523+107495424*2^r := by
    change 113994523+107495424*t ≤ B/196608+113994523+107495424*2^r
    omega
  have parent_cut : B ≤ parent ray t := by
    have h₁ := Nat.mod_lt (B/196608) (by decide : 0 < 107495424)
    have h₂ := Nat.mod_lt B (by decide : 0 < 196608)
    have q₁ := Nat.mod_add_div (B/196608) 107495424
    have q₂ := Nat.mod_add_div B 196608
    change B ≤ 22412235390346+21134460321792*((B/196608/107495424+1)+u)
    omega
  have eqn : shortcutStep^[14] n+1 = 2^r*w := by
    dsimp only [n]
    rw [ray_tail]
    calc
      410843669+3^18*t+1 = (410843670+3^18*t0)+3^18*u := by dsimp [t]; ring
      _ = 2^r*w := hw
  have pw : 0<w := by
    by_contra! failed
    have wz : w=0 := by omega
    simp [wz] at eqn
  have start : n ≤ 2^r*w-1 := by
    have h := ray_prefix t 14 le_rfl
    change n ≤ shortcutStep^[14] n at h
    omega
  have fuel : n.size ≤ L := Nat.size_le.mpr (cap.trans_lt room)
  have reserve : 2^(L-r)*n ≤ 3^r*w-1 := by
    have base : n+1 ≤ 2^r*w := by omega
    have mult := Nat.mul_le_mul_left (2^(L-r)) base
    have res : 2^(L-r)*(n+1) ≤ 3^r*w := by
      calc
        _ ≤ 2^(L-r)*(2^r*w) := mult
        _ = 2^L*w := by rw [← Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel clock]
        _ ≤ 3^r*w := Nat.mul_le_mul_right w growth
    rw [Nat.mul_add, Nat.mul_one] at res
    have positive : 0 < (2:ℕ)^(L-r) := by positivity
    omega
  have tail := odd_then_reserve n r (L-r) w pw start reserve
  have loc : shortcutStep^[14] n=2^r*w-1 := by omega
  rw [Nat.sub_add_cancel clock, ← loc] at tail
  have full := prepend (k:=14) (fun i hi => ray_prefix t i (by omega)) tail
  have live : drops n n.size n = false := by
    cases test : drops n n.size n with
    | false => rfl
    | true =>
      have bad := drops_mono n (L+14) n.size n (by omega) test
      rw [full] at bad
      contradiction
  exact ⟨n, pn, cap, ray, ray_mem, t, rfl, parent_cut, live⟩

/-- An explicit source bound for every rank at least 2^96. The witness r
is the least exponent for which 3^r covers the rank's binary size. -/
theorem unpriced_source_of_large_rank {B : ℕ} (large : 2^96 ≤ B) :
    ∃ r, 2^B.size ≤ 3^r ∧ (∀ i < r, 3^i < 2^B.size) ∧
      ∃ n, 0<n ∧ n ≤ B/196608+113994523+107495424*2^r ∧ UnpricedSource B n := by
  let L := B.size
  have Bcap : B < 2^L := Nat.size_le.mp le_rfl
  have Llarge : 97 ≤ L := by
    by_contra! small
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show L ≤ 96 by omega)
    exact (not_lt_of_ge (h.trans large)) Bcap
  have long : (2:ℕ)^L ≤ 3^L := Nat.pow_le_pow_left (by decide) L
  have exists_r : ∃ r : ℕ, (2:ℕ)^L ≤ 3^r := ⟨L, long⟩
  let r := Nat.find exists_r
  have growth : (2:ℕ)^L ≤ 3^r := Nat.find_spec exists_r
  have rL : r ≤ L := Nat.find_min' exists_r long
  have min_r (i : ℕ) (hi : i < r) : 3^i < (2:ℕ)^L :=
    Nat.lt_of_not_ge (Nat.find_min exists_r hi)
  let k := (L+2)/3
  have kcover : L ≤ 3*k := by
    dsimp [k]
    omega
  have ksmall : 2*k+31 ≤ L := by
    dsimp [k]
    omega
  have rsmall : r ≤ 2*k := by
    apply Nat.find_min' exists_r
    calc
      2^L ≤ 2^(3*k) := Nat.pow_le_pow_right (by decide) kcover
      _ = 8^k := by rw [pow_mul]; norm_num
      _ ≤ 9^k := Nat.pow_le_pow_left (by decide) k
      _ = 3^(2*k) := by rw [pow_mul]; norm_num
  have p : 1 ≤ (2:ℕ)^r := Nat.one_le_pow r 2 (by decide)
  have add_safe : 2*(113994523+107495424*2^r) ≤ 2^L := calc
    _ ≤ (2*(113994523+107495424))*2^r := by
      have low := Nat.mul_le_mul_left 113994523 p
      omega
    _ ≤ 2^31*2^r := Nat.mul_le_mul_right _ (by decide)
    _ = 2^(31+r) := (pow_add 2 31 r).symm
    _ ≤ 2^L := Nat.pow_le_pow_right (by decide) (by omega)
  have quo : 2*(B/196608) ≤ B := by omega
  have room : B/196608+113994523+107495424*2^r < 2^L := by omega
  exact ⟨r, growth, min_r, unpriced_source_near rL growth room⟩

#print axioms unpriced_source_near
#print axioms unpriced_source_of_large_rank

end CollatzConjecture.OriginalSparseUnpricedSources
