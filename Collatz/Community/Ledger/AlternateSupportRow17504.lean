import Collatz.Community.Ledger.BoundaryIncidence

/-! Selection-independent arithmetic for the alternate-support exclusion
(n-39ab0abe19), the smaller charge (n-4d00021c04) and the row-17504 subray
(n-c711d0690c), checked against the actual packed paper table.

* (The exclusivity of A at q % 128 = 34 is in `AlternateSupportScreenA`.)
* `second_residue`: at q % 2^51 = 2070392248519842, T(B) < X,
  T^58(9B-1) < X, and the representative y with T y = T^58 B,
  32y+7 < X, 4*75595*y < M.
* row 17504: on q = qR r, paper row 17504 gives `Request (Y r) (K r)`,
  2187 K = 8192 X + 2590, 1594323 Y + 940031 = 2097152 X,
  T^117 Y = T^96 X, T^14 (9K-1) = T X, T^37 K and T^91 B are below K/196609,
  and Y <= T^j Y for every j < 117.

No selection, no minimum claim and no elimination is asserted here. -/

namespace CollatzConjecture.AlternateSupportRow17504
open TriplingPaperOccupancyCensus
open Function TriplingOneFamilySparseRequests TriplingMersenneSupport
open BoundaryFirst (X M)
open BoundaryIncidence (C A B)
open ActualSparseIncidence OneFamilyComponentMinimum

/-! ### Affine iteration (local copies of the private BoundaryIncidence helpers) -/

def aval (p : ℕ × ℕ) (q : ℕ) : ℕ := p.1 + p.2 * q

def astep (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.1 % 2 = 0 then (p.1 / 2, p.2 / 2) else ((3 * p.1 + 1) / 2, 3 * (p.2 / 2))

theorem astep_value (p : ℕ × ℕ) (q : ℕ) (even : 2 ∣ p.2) :
    shortcutStep (aval p q) = aval (astep p) q := by
  obtain ⟨a,b⟩ := p
  obtain ⟨d, hd⟩ := even
  change b = 2 * d at hd
  subst b
  simp only [astep, aval, Nat.mul_div_cancel_left _ (by decide : 0 < 2), Nat.mul_assoc]
  split <;> simp only [Nat.mul_assoc]
  · rw [shortcutStep_of_mod_two_eq_zero (by omega)]
    omega
  · rw [shortcutStep_of_mod_two_eq_one (by omega)]
    omega

theorem aiterate (p : ℕ × ℕ) (q i n : ℕ) (hi : i ≤ n)
    (even : ∀ j : Fin n, 2 ∣ (astep^[j.val] p).2) :
    shortcutStep^[i] (aval p q) = aval (astep^[i] p) q := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
    exact astep_value _ _ (even ⟨i, hi⟩)

/-- Evaluate n affine steps from a checked endpoint. -/
theorem iter_eval (p e : ℕ × ℕ) (q n : ℕ)
    (even : ∀ j : Fin n, 2 ∣ (astep^[j.val] p).2) (h : astep^[n] p = e) :
    shortcutStep^[n] (aval p q) = aval e q := by
  rw [aiterate p q n n le_rfl even, h]

theorem one_eval (p e : ℕ × ℕ) (q : ℕ) (even : 2 ∣ p.2) (h : astep p = e) :
    shortcutStep (aval p q) = aval e q := by
  rw [astep_value p q even, h]

private theorem necessary {a b c d k q : ℕ} (e : a+b*k=c+d*q) :
    a%Nat.gcd b d=c%Nat.gcd b d := by
  let g := Nat.gcd b d
  have z : b*k%g=0 :=
    Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)
  have w : d*q%g=0 :=
    Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)
  have h := congrArg (fun x => x%g) e
  rwa [Nat.add_mod, Nat.add_mod c, z,w,add_zero,add_zero,Nat.mod_mod,Nat.mod_mod] at h

private theorem mem_chunk {α : Type} {xs : List α} {f : α → List RequestRay}
    {r : RequestRay} (i j : ℕ)
    (hit : xs[i]?.bind (fun x => (f x)[j]?) = some r) : r ∈ xs.flatMap f := by
  obtain ⟨x, hx, hr⟩ := Option.bind_eq_some_iff.mp hit
  exact List.mem_flatMap.mpr ⟨x, List.mem_of_getElem? hx, List.mem_of_getElem? hr⟩

/-! ### The second signed residue q % 2^51 = 2070392248519842 -/

theorem residue_dvd {q : ℕ} (h : q % 2251799813685248 = 2070392248519842) :
    2251799813685248 ∣ 7153*(1683193+1594323*q)+75121 := by
  omega

/-- The smaller representative y of n-4d00021c04. -/
def ySmall (s : ℕ) : ℕ := 92001893352069375+100063090197999414*s

/-- The parameter q = 2070392248519842 + 2^51 s. -/
def qS (s : ℕ) : ℕ := 2070392248519842+2251799813685248*s

theorem second_residue (s : ℕ) :
    shortcutStep (B (qS s)) < X (qS s) ∧
    shortcutStep^[58] (9*B (qS s)-1) = 905436633424390750679+984770902183611232881*s ∧
    905436633424390750679+984770902183611232881*s < X (qS s) ∧
    shortcutStep (ySmall s) = shortcutStep^[58] (B (qS s)) ∧
    32*ySmall s+7 < X (qS s) ∧ 4*75595*ySmall s < M (qS s) := by
  have eB : B (qS s) = aval (1738731973444952356954,1891079497931380752384) s := by
    simp only [qS, B, aval]; omega
  have eB9 : 9*B (qS s)-1 = aval (15648587761004571212585,17019715481382426771456) s := by
    simp only [qS, B, aval]; omega
  have ey : ySmall s = aval (92001893352069375,100063090197999414) s := rfl
  have t1 : shortcutStep (B (qS s)) = aval (869365986722476178477,945539748965690376192) s := by
    rw [eB]; exact one_eval _ _ s (by decide +kernel) (by decide +kernel)
  have t58 : shortcutStep^[58] (9*B (qS s)-1) =
      aval (905436633424390750679,984770902183611232881) s := by
    rw [eB9]; exact iter_eval _ _ s 58 (by decide +kernel) (by decide +kernel)
  have tB : shortcutStep^[58] (B (qS s)) = aval (138002840028104063,150094635296999121) s := by
    rw [eB]; exact iter_eval _ _ s 58 (by decide +kernel) (by decide +kernel)
  have ty : shortcutStep (ySmall s) = aval (138002840028104063,150094635296999121) s := by
    rw [ey]; exact one_eval _ _ s (by decide +kernel) (by decide +kernel)
  refine ⟨?_, t58, ?_, ty.trans tB.symm, ?_, ?_⟩
  · rw [t1]; simp only [qS, X, aval]; omega
  · simp only [qS, X]; omega
  · simp only [ySmall, qS, X]; omega
  · simp only [ySmall, qS, M]; omega

#print axioms second_residue

/-! ### Row 17504 on the explicit subray -/

def qR (r : ℕ) : ℕ :=
  68824302583880405004273498508450 + 185032150992523625251687165329408*r
def tR (r : ℕ) : ℕ :=
  7544216981773766415563333984810 + 20282409603651670423947251286016*r

def row17504 : RequestRay := ⟨7599195,5971968,21639898,17006112⟩

def Y (r : ℕ) : ℕ := source row17504 (tR r)
def K (r : ℕ) : ℕ := parent row17504 (tR r)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem row17504_mem : row17504 ∈ paperRequests := by
  unfold paperRequests
  apply List.mem_append_right
  apply mem_chunk 273 30
  decide +kernel

/-- The zero-based paper row 17504 is a literal request with source Y and parent K. -/
theorem request_YK (r : ℕ) : Request (Y r) (K r) := ⟨_, row17504_mem, tR r, rfl, rfl⟩

/-- The subray satisfies the conditions of n-39ab0abe19. -/
theorem qR_residues (r : ℕ) :
    qR r % 6561 = 4552 ∧ qR r % 128 = 34 ∧ qR r % 2^51 = 2070392248519842 ∧
    qR r % 3^14 = 3816493 ∧ qR r % 2^85 = 20273527769249783331736738 := by
  unfold qR; norm_num only; omega

theorem Y_val (r : ℕ) : Y r = aval (45053822400209516273218932530605405275,121125901115900458918359418368046399488) r := by
  simp only [Y, source, row17504, tR, aval]; omega
theorem K_val (r : ℕ) : K r = aval (128297798944346630324908600839106798618,344924929349575916216734437462132129792) r := by
  simp only [K, parent, row17504, tR, aval]; omega
theorem X_val (r : ℕ) : X (qR r) = aval (34251377721104257876046766361709786203,92083840391543277437255641446494502912) r := by
  simp only [X, qR, aval]; omega
private theorem eK9 (r : ℕ) : 9*K r-1 = aval (1154680190499119672924177407551961187561,3104324364146183245950609937159189168128) r := by
  rw [K_val]; simp only [aval]; omega
private theorem eB (r : ℕ) : B (qR r) = aval (57799199904363435165828918235385264218,155391480660729280675368894940959473664) r := by
  simp only [B, qR, aval]; omega

theorem K_eq (r : ℕ) : 2187*K r = 8192*X (qR r)+2590 := by
  rw [K_val, X_val]; simp only [aval]; omega

theorem Y_eq (r : ℕ) : 1594323*Y r+940031 = 2097152*X (qR r) := by
  rw [Y_val, X_val]; simp only [aval]; omega

/-- The 117 vs 96 meeting. -/
theorem meet (r : ℕ) : shortcutStep^[117] (Y r) = shortcutStep^[96] (X (qR r)) := by
  rw [Y_val, X_val, iter_eval _ (4453280163446000196668777007049406002385,11972515182562019788602740026717047105681) r 117 (by decide +kernel) (by decide +kernel),
    iter_eval _ (4453280163446000196668777007049406002385,11972515182562019788602740026717047105681) r 96 (by decide +kernel) (by decide +kernel)]

/-- Every later clock of Y is the clock 21 earlier of X. -/
theorem meet_after (r : ℕ) {j : ℕ} (hj : 117 ≤ j) :
    shortcutStep^[j] (Y r) = shortcutStep^[j-21] (X (qR r)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [show 117+d-21 = d+96 by omega, Nat.add_comm 117 d,
    Function.iterate_add_apply, Function.iterate_add_apply, meet]

theorem upper_meet (r : ℕ) :
    shortcutStep^[14] (9*K r-1) = shortcutStep (X (qR r)) := by
  rw [eK9, X_val, iter_eval _ (51377066581656386814070149542564679305,138125760587314916155883462169741754368) r 14 (by decide +kernel) (by decide +kernel),
    one_eval _ (51377066581656386814070149542564679305,138125760587314916155883462169741754368) r (by decide +kernel) (by decide +kernel)]

theorem K_drop (r : ℕ) :
    shortcutStep^[37] (K r) =
      55121612457621989408329885707269+148192864094476013827675719204864*r ∧
    196609*(55121612457621989408329885707269+148192864094476013827675719204864*r) < K r := by
  rw [K_val]
  refine ⟨iter_eval _ (55121612457621989408329885707269,148192864094476013827675719204864) r 37
    (by decide +kernel) (by decide +kernel), ?_⟩
  simp only [aval]; omega

theorem B_drop (r : ℕ) :
    shortcutStep^[91] (B (qR r)) =
      620713502909455082072631317082118+1668770336662161067543714657390566*r ∧
    196609*(620713502909455082072631317082118+1668770336662161067543714657390566*r) < K r := by
  rw [eB, K_val]
  refine ⟨iter_eval _ (620713502909455082072631317082118,1668770336662161067543714657390566) r 91
    (by decide +kernel) (by decide +kernel), ?_⟩
  simp only [aval]; omega

private theorem evenY : ∀ j : Fin 117, 2 ∣ (astep^[j.val] (45053822400209516273218932530605405275,121125901115900458918359418368046399488)).2 := by
  decide +kernel

/-- Both affine coefficients of T^j Y dominate those of Y for j < 117. -/
theorem dominate :
    ∀ j : Fin 117, 45053822400209516273218932530605405275 ≤ (astep^[j.val] (45053822400209516273218932530605405275,121125901115900458918359418368046399488)).1 ∧
      121125901115900458918359418368046399488 ≤ (astep^[j.val] (45053822400209516273218932530605405275,121125901115900458918359418368046399488)).2 := by
  decide +kernel

theorem Y_le (r : ℕ) {j : ℕ} (hj : j < 117) : Y r ≤ shortcutStep^[j] (Y r) := by
  rw [Y_val, aiterate _ _ j 117 hj.le evenY]
  obtain ⟨h1, h2⟩ := dominate ⟨j, hj⟩
  unfold aval
  exact Nat.add_le_add h1 (Nat.mul_le_mul_right _ h2)

#print axioms request_YK
#print axioms meet
#print axioms meet_after
#print axioms upper_meet
#print axioms Y_le
#print axioms K_drop
#print axioms B_drop
#print axioms qR_residues
#print axioms K_eq
#print axioms Y_eq
end CollatzConjecture.AlternateSupportRow17504
