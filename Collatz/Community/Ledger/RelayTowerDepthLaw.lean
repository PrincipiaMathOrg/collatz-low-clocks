import Collatz.Community.Ledger.RelayTowerDensity

/-!
# The distribution of terminating relay lengths

On the canonical cofactor ray, accepted words with exactly d positive
hops have density (3/64)^d. A prescribed nonempty prefix retains the same
conditional distribution for the number of later hops.
-/

namespace CollatzConjecture.RelayTowerDepthLaw

open Finset Filter RelayTowerWords
open private window mem_window freq wgt ww wgt_add Bounds More Done Branch Long
  branch_diff relax exact_bounds empty_bounds or_bounds or_upper upper_mono lower_mono
  tendsto_of_bounds class_limit done_bounds elapsed_append long_upper big_run mass mass_step estimate
  from Collatz.Community.Ledger.RelayTowerDensity

private def AtLength (g W : ℕ) (xs : List Hop) (d j : ℕ) : Prop :=
  ∃ ys : List Hop, ys.length=d ∧ Accept (xs++ys) (3^g*(W+12*j))

private def Cut (A : Hop → ℕ → Prop) (R j : ℕ) : Prop := ∃ h : Hop, h.run<R ∧ A h j

private theorem cut_step (A : Hop → ℕ → Prop) (r : ℕ) :
    Cut A (r+1)=(fun j => (Cut A r j ∨ A ⟨.six,r⟩ j) ∨ A ⟨.seven,r⟩ j) := by
  funext j;apply propext
  constructor
  · rintro ⟨⟨head,n⟩,lt,a⟩
    change n<r+1 at lt
    by_cases early : n<r
    · exact Or.inl (Or.inl ⟨_,early,a⟩)
    have eq : n=r := by omega
    subst r;cases head
    · exact Or.inl (Or.inr a)
    · exact Or.inr a
  · rintro ((⟨h,lt,a⟩|six)|seven)
    · exact ⟨h,by omega,a⟩
    · exact ⟨⟨.six,r⟩,by dsimp;omega,six⟩
    · exact ⟨⟨.seven,r⟩,by dsimp;omega,seven⟩

private theorem cut_bounds {A : Hop → ℕ → Prop} (R : ℕ) {t : ℝ}
    (uniq : ∀ {j h h'}, A h j → A h' j → h=h')
    (each : ∀ h, Bounds (A h) (wgt h.clock*t) (wgt h.clock*t)) :
    Bounds (Cut A R) (mass R*t) (mass R*t) := by
  induction R with
  | zero =>
    have z:=empty_bounds (A:=Cut A 0) (fun _ ⟨_,h,_⟩ => by omega)
    simpa [mass,wgt] using z
  | succ r ih =>
    have no {h : Hop} (hr : h.run=r) (j : ℕ) (x : Cut A r j) (y : A h j) : False := by
      obtain ⟨b,lt,br⟩:=x
      rw [uniq br y,hr] at lt;omega
    have a:=or_bounds ih (each ⟨.six,r⟩) (no rfl)
    have b:=or_bounds a (each ⟨.seven,r⟩) (fun j ch br => by
      rcases ch with prev|six
      · exact no rfl j prev br
      · have e:=uniq six br;cases e)
    rw [cut_step,mass_step]
    convert b using 1 <;> ring

private theorem next_iff (g W : ℕ) (xs : List Hop) (d j : ℕ) :
    AtLength g W xs (d+1) j ↔ ∃ h : Hop, AtLength g W (xs++[h]) d j := by
  constructor
  · rintro ⟨ys,len,hit⟩
    cases ys with
    | nil => simp at len
    | cons h ts =>
      exact ⟨h,ts,by simpa using len,by simpa only [List.append_assoc,List.cons_append,List.nil_append] using hit⟩
  · rintro ⟨h,ts,len,hit⟩
    exact ⟨h::ts,by simp [len],by simpa only [List.append_assoc,List.cons_append,List.nil_append] using hit⟩

private theorem weight_le (e : ℕ) : wgt e ≤ 1 :=
  pow_le_one₀ (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)

private theorem next_limit (g W : ℕ) (ph : (3^g*W)%4=1) (xs : List Hop) (d : ℕ)
    (ih : ∀ h : Hop, Tendsto (freq (AtLength g W (xs++[h]) d)) atTop
      (nhds (wgt (elapsed (xs++[h]))*(3/64:ℝ)^d))) :
    Tendsto (freq (AtLength g W xs (d+1))) atTop (nhds (wgt (elapsed xs)*(3/64:ℝ)^(d+1))) := by
  let A:=fun (h : Hop) => AtLength g W (xs++[h]) d
  let t:=wgt (elapsed xs)*(3/64:ℝ)^d
  have realBranch {h j} (hit : A h j) : Branch g W xs h j := by
    obtain ⟨ys,_,hit⟩:=hit
    exact ⟨ys,by simpa only [List.append_assoc,List.cons_append,List.nil_append] using hit⟩
  have each (h : Hop) : Bounds (A h) (wgt h.clock*t) (wgt h.clock*t) := by
    have eq : wgt (elapsed (xs++[h]))*(3/64:ℝ)^d=wgt h.clock*t := by
      rw [elapsed_append,wgt_add]
      dsimp only [t,elapsed];rw [Nat.add_zero];ring
    exact exact_bounds (eq ▸ ih h)
  have target : wgt (elapsed xs)*(3/64:ℝ)^(d+1)=(3/64)*t := by dsimp only [t];rw [pow_succ];ring
  have tpos : 0 ≤ t := mul_nonneg (ww _).le (by positivity)
  have tle : t ≤ 1 := by
    have le:=mul_le_mul_of_nonneg_left (pow_le_one₀ (by norm_num : 0 ≤ (3/64:ℝ))
      (by norm_num : (3/64:ℝ) ≤ 1) (n:=d)) (ww (elapsed xs)).le
    simpa only [mul_one] using le.trans (by simpa only [mul_one] using weight_le (elapsed xs))
  rw [target]
  apply tendsto_of_bounds
  intro R
  have short:=cut_bounds (A:=A) R (fun a b => branch_diff (realBranch a) (realBranch b)) each
  have lower:=lower_mono (A:=Cut A R) (B:=AtLength g W xs (d+1)) (fun j ⟨h,_,hit⟩ => (next_iff g W xs d j).mpr ⟨h,hit⟩) short.1
  have cover (j : ℕ) (hit : AtLength g W xs (d+1) j) : Cut A R j ∨
      (Long g W R xs .six j ∨ Long g W R xs .seven j) := by
    obtain ⟨h,br⟩:=(next_iff g W xs d j).mp hit
    by_cases small : h.run<R
    · exact Or.inl ⟨h,small,br⟩
    obtain ⟨ys,path⟩:=realBranch (h:=h) (j:=j) br
    have big:=big_run (g:=g) (W:=W) (xs:=xs) (h:=h) (ys:=ys) (R:=R) (by omega) path
    cases e:h.head with
    | six => exact Or.inr (Or.inl (e ▸ big))
    | seven => exact Or.inr (Or.inr (e ▸ big))
  have upper:=upper_mono cover (or_upper short.2 (or_upper (long_upper ph xs R .six) (long_upper ph xs R .seven)))
  apply relax (show Bounds (AtLength g W xs (d+1)) _ _ from ⟨lower,upper⟩)
  · have v:=mul_le_mul_of_nonneg_left tle (ww R).le
    unfold mass
    nlinarith only [v,ww R]
  · have tails : wgt (elapsed xs+(R+Head.six.width-2))+wgt (elapsed xs+(R+Head.seven.width-2)) =
        wgt (elapsed xs)*((3/32)*wgt R) := by
      change wgt (elapsed xs+(R+6-2))+wgt (elapsed xs+(R+7-2))=_
      rw [show R+6-2=R+4 by omega,show R+7-2=R+5 by omega,wgt_add,wgt_add R 4,wgt_add,wgt_add R 5]
      norm_num [wgt];ring
    rw [tails]
    unfold mass
    have vpos:=mul_nonneg (ww R).le tpos
    have wwle:=mul_le_mul_of_nonneg_left (weight_le (elapsed xs)) (ww R).le
    nlinarith only [vpos,wwle,ww R]

private theorem fixed (g W : ℕ) (ph : (3^g*W)%4=1) (d : ℕ) :
    ∀ xs : List Hop, xs≠[] → Tendsto (freq (AtLength g W xs d)) atTop
      (nhds (wgt (elapsed xs)*(3/64:ℝ)^d)) := by
  induction d with
  | zero =>
    intro xs ne
    have eq : AtLength g W xs 0=Done g W xs := by
      funext j;apply propext
      constructor
      · rintro ⟨ys,len,hit⟩
        have z:=List.length_eq_zero_iff.mp len
        simpa [z,Done] using hit
      · intro hit
        change Accept xs (3^g*(W+12*j)) at hit
        exact ⟨[],rfl,by simpa only [List.append_nil] using hit⟩
    rw [eq,pow_zero,mul_one]
    obtain ⟨r,hp,cl⟩:=ray_class ne g W ph
    have det : Done g W xs=(fun j => j ≡ r [MOD 2^elapsed xs]) := funext fun j => propext (cl j)
    rw [det]
    exact class_limit hp
  | succ d ih =>
    intro xs _
    exact next_limit g W ph xs d (fun h=>ih (xs++[h]) (by simp))

/-- Indices admitting exactly d more hops after the specified prefix. -/
noncomputable def indices (g W : ℕ) (xs : List Hop) (d M : ℕ) : Finset ℕ :=
  window (AtLength g W xs d) M

theorem mem_indices {g W d M j : ℕ} {xs : List Hop} :
    j ∈ indices g W xs d M ↔ j<M ∧ ∃ ys : List Hop, ys.length=d ∧
      Accept (xs++ys) (3^g*(W+12*j)) := mem_window

/-- The mass of every finite prefix and exact number of further hops.
At least one hop is prescribed by the prefix or its extension. -/
theorem density (g W : ℕ) (ph : (3^g*W)%4=1) (xs : List Hop) (d : ℕ) (live : xs≠[] ∨ 0<d) :
    Tendsto (fun M : ℕ => ((indices g W xs d M).card:ℝ)/M) atTop
      (nhds ((1/2:ℝ)^(elapsed xs)*(3/64:ℝ)^d)) := by
  rcases live with ne|dp
  · exact fixed g W ph d xs ne
  · obtain ⟨t,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : d≠0)
    exact next_limit g W ph xs t (fun h => fixed g W ph t (xs++[h]) (by simp))

/-- At every positive depth the accepted lists of exactly that length
occupy the specified power of 3/64 of all cofactor indices. -/
theorem depth_density (g W d : ℕ) (ph : (3^g*W)%4=1) (dp : 0<d) :
    Tendsto (fun M : ℕ => ((indices g W [] d M).card:ℝ)/M) atTop (nhds ((3/64:ℝ)^d)) := by
  simpa only [elapsed,pow_zero,one_mul] using density g W ph [] d (Or.inr dp)

/-- Canonical cofactor indices accepted after a strict extension of a
specified prefix, with no bound on the number of extra relays. -/
noncomputable def extensions (g W : ℕ) (xs : List Hop) (M : ℕ) : Finset ℕ :=
  window (More g W xs) M

theorem mem_extensions {g W M j : ℕ} {xs : List Hop} : j ∈ extensions g W xs M ↔
    j<M ∧ ∃ ys : List Hop, ys≠[] ∧ Accept (xs++ys) (3^g*(W+12*j)) := by
  rw [extensions,mem_window]
  constructor
  · rintro ⟨le,h,ys,hit⟩;exact ⟨le,h::ys,List.cons_ne_nil _ _,hit⟩
  · rintro ⟨le,ys,ne,hit⟩
    obtain ⟨h,ts,rfl⟩:=List.exists_cons_of_ne_nil ne
    exact ⟨le,h,ts,hit⟩

theorem extension_density (g W : ℕ) (ph : (3^g*W)%4=1) (xs : List Hop) :
    Tendsto (fun M : ℕ => ((extensions g W xs M).card:ℝ)/M) atTop
      (nhds ((1/2:ℝ)^(elapsed xs)*(3/61))) := by
  apply tendsto_of_bounds
  intro d
  have b:=estimate g W ph d d xs
  have up:=mul_le_mul_of_nonneg_right (weight_le (elapsed xs)) (ww d).le
  apply relax b <;> dsimp only [wgt] at * <;> nlinarith only [up]

end CollatzConjecture.RelayTowerDepthLaw
