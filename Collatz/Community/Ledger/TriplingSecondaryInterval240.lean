import Collatz.Community.Ledger.TriplingInitialInterval64

namespace CollatzConjecture.TriplingSecondaryInterval
open Function

/-- The two inexpensive exits are evaluated on the same physical parent. -/
structure Profile where
  width : ℕ
  seed : ℕ
  steps : ℕ
  deriving Inhabited

def Profile.Certified (p : Profile) (d D g : ℕ) : Prop :=
  let L := g+p.width+1
  let Q := 2^L
  let M := 3^(D+1)
  let A := 2^g-3
  p.steps ≤ L ∧ p.seed < Q ∧ Nat.gcd Q M = 1 ∧ (M*p.seed+A)%Q = 0 ∧
  64*(M+A) < 2^d*Q ∧ 0 < shortcutStep^[p.steps] p.seed ∧
  64*(shortcutStep^[p.steps] p.seed) < 2^d*p.seed ∧
  64*shortcutSlope p.steps p.seed ≤ 2^d*2^p.steps

instance (p : Profile) (d D g : ℕ) : Decidable (p.Certified d D g) := by
  unfold Profile.Certified
  infer_instance

private theorem iterate_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {x y t : ℕ} (h : shortcutStep^[t] x = y) : P x ↔ P y := by
  subst y
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- If the upper cofactor has s+1 halvings after its odd step, its odd part w
and an ordinary iterate of the lower cofactor enter the ranked initial interval. -/
theorem parent_of_profile {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {p : Profile} {d D g s u v w : ℕ} (hg : 2 ≤ g) (phase : D=d+2 ∨ D=d+3)
    (shape : 3^D*u=1+2^g*v) (odd : Odd v) (wpos : 0 < w)
    (second : 3*v+1=2^(s+1)*w) (fit : p.Certified d D g) (hs : p.width ≤ s)
    (below : TriplingAgreementBelowWith W P (2^d*u)) : P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  let L := g+p.width+1
  let Q := 2^L
  let M := 3^(D+1)
  let A := 2^g-3
  have hu : 0 < u := by
    by_contra! hz
    simp only [show u=0 by omega, mul_zero] at shape
    omega
  have h3 : 3 ≤ (2:ℕ)^g := (by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) hg)
  have whole : M*u+A=2^(g+s+1)*w := by
    calc M*u+A = 3*(3^D*u)+(2^g-3) := by dsimp [M,A]; rw [pow_succ]; ring
         _ = 2^g*(3*v+1) := by rw [shape]; rw [Nat.mul_add,Nat.mul_one]; nlinarith [Nat.sub_add_cancel h3]
         _ = _ := by rw [second,←mul_assoc,←pow_add,show g+(s+1)=g+s+1 by omega]
  obtain ⟨steplen, seedlt, coprime, modseed, price, seedpos, seedprice, slopeprice⟩ := fit
  change p.steps ≤ L at steplen
  change p.seed < Q at seedlt
  change Nat.gcd Q M = 1 at coprime
  change (M*p.seed+A)%Q = 0 at modseed
  change 64*(M+A) < 2^d*Q at price
  have len : L ≤ g+s+1 := by dsimp [L]; omega
  have pw : 2^(g+s+1)=Q*2^(g+s+1-L) := by dsimp [Q]; rw [←pow_add]; congr 1; omega
  have div : Q ∣ M*u+A := ⟨2^(g+s+1-L)*w, by rw [whole,pw,mul_assoc]⟩
  have moda : Nat.ModEq Q (M*u+A) (M*p.seed+A) := (Nat.mod_eq_zero_of_dvd div).trans modseed.symm
  have modu : u%Q=p.seed%Q :=
    Nat.ModEq.cancel_left_of_coprime coprime (Nat.ModEq.add_right_cancel' A moda)
  rw [Nat.mod_eq_of_lt seedlt] at modu
  let z := 2^(L-p.steps)*(u/Q)
  have repr : u=p.seed+2^p.steps*z := by
    calc u = u%Q+Q*(u/Q) := (Nat.mod_add_div u Q).symm
         _ = _ := by rw [modu]; dsimp [Q,z]; rw [←mul_assoc,←pow_add]; congr 3; omega
  have landed := shortcutIterate_add_pow p.steps p.seed z
  rw [←repr] at landed
  have lowpos : 0 < shortcutStep^[p.steps] u := by rw [landed]; omega
  have lowfee : 64*(shortcutStep^[p.steps] u) < 2^d*u := by
    rw [landed,repr,Nat.mul_add,Nat.mul_add]
    simpa only [←Nat.mul_assoc] using Nat.add_lt_add_of_lt_of_le seedprice (Nat.mul_le_mul_right z slopeprice)
  have cap : Q*w ≤ (M+A)*u := by
    calc Q*w ≤ 2^(g+s+1)*w := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) len)
         _ = M*u+A := whole.symm
         _ ≤ _ := by rw [add_mul]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hu) _
  have upperfee : 64*w < 2^d*u := by
    apply Nat.lt_of_mul_lt_mul_left (a:=Q)
    calc Q*(64*w) = 64*(Q*w) := by ring
         _ ≤ 64*((M+A)*u) := Nat.mul_le_mul_left _ cap
         _ < Q*(2^d*u) := by simpa only [←Nat.mul_assoc, Nat.mul_comm (2^d) Q] using Nat.mul_lt_mul_of_pos_right price hu
  have first : shortcutStep v=2^s*w := by
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr odd), second,pow_succ]
    rw [mul_right_comm]
    simp
  have rank := (extendedTriplingWeight_ge (2^d*u)).trans (hw.1 _)
  have low := (iterate_label hp (shortcutFork_halvings d u)).trans
    ((iterate_label hp (rfl : shortcutStep^[p.steps] u=_)).trans
      (TriplingInitialInterval64.initial_interval hp hw below lowpos (lowfee.trans_le rank)))
  have up := (triplingUpperHalving_upperLabel hp hu hg phase shape).trans
    ((hp v).trans (first ▸ (iterate_label hp (shortcutFork_halvings s w)).trans
      (TriplingInitialInterval64.initial_interval hp hw below wpos (upperfee.trans_le rank))))
  exact low.trans up.symm

#print axioms parent_of_profile

/-- Reference residue, ordinary exit length, and required secondary width
in each of the two phases and forty depths at clocks two through four. -/
private def table : Array Profile := #[
  ⟨27, 397682157, 30⟩, ⟨35, 23754880847, 38⟩, ⟨29, 2280044367, 32⟩, ⟨10, 1989, 9⟩,
  ⟨9, 1989, 8⟩, ⟨11, 8855, 9⟩, ⟨10, 663, 8⟩, ⟨16, 385245, 19⟩,
  ⟨11, 8413, 7⟩, ⟨26, 147453343, 29⟩, ⟨22, 13235615, 25⟩, ⟨13, 42805, 3⟩,
  ⟨12, 10037, 2⟩, ⟨13, 57959, 12⟩, ⟨12, 25191, 0⟩, ⟨14, 106701, 0⟩,
  ⟨13, 41165, 0⟩, ⟨15, 166639, 0⟩, ⟨14, 35567, 0⟩, ⟨15, 230309, 0⟩,
  ⟨14, 99237, 0⟩, ⟨16, 164151, 0⟩, ⟨15, 164151, 0⟩, ⟨16, 54717, 0⟩,
  ⟨15, 54717, 0⟩, ⟨17, 542527, 0⟩, ⟨16, 18239, 0⟩, ⟨17, 879893, 0⟩,
  ⟨16, 355605, 0⟩, ⟨18, 1691399, 0⟩, ⟨17, 642823, 0⟩, ⟨19, 1961901, 0⟩,
  ⟨18, 1961901, 0⟩, ⟨19, 653967, 0⟩, ⟨18, 653967, 0⟩, ⟨20, 217989, 0⟩,
  ⟨19, 217989, 0⟩, ⟨20, 72663, 0⟩, ⟨19, 72663, 0⟩, ⟨21, 8412829, 0⟩,
  ⟨20, 24221, 0⟩, ⟨22, 13989087, 0⟩, ⟨21, 13989087, 0⟩, ⟨22, 4663029, 0⟩,
  ⟨21, 4663029, 0⟩, ⟨23, 35108775, 0⟩, ⟨22, 1554343, 0⟩, ⟨23, 11702925, 0⟩,
  ⟨22, 11702925, 0⟩, ⟨24, 3900975, 0⟩, ⟨23, 3900975, 0⟩, ⟨24, 1300325, 0⟩,
  ⟨23, 1300325, 0⟩, ⟨25, 89911927, 0⟩, ⟨24, 89911927, 0⟩, ⟨26, 477363069, 0⟩,
  ⟨25, 208927613, 0⟩, ⟨26, 159121023, 0⟩, ⟨25, 159121023, 0⟩, ⟨27, 53040341, 0⟩,
  ⟨26, 53040341, 0⟩, ⟨27, 375594055, 0⟩, ⟨26, 375594055, 0⟩, ⟨28, 841025901, 0⟩,
  ⟨27, 841025901, 0⟩, ⟨29, 280341967, 0⟩, ⟨28, 280341967, 0⟩, ⟨29, 2956758853, 0⟩,
  ⟨28, 809275205, 0⟩, ⟨30, 8143865111, 0⟩, ⟨29, 3848897815, 0⟩, ⟨30, 8441244765, 0⟩,
  ⟨29, 4146277469, 0⟩, ⟨31, 2813748255, 0⟩, ⟨30, 2813748255, 0⟩, ⟨31, 937916085, 0⟩,
  ⟨30, 937916085, 0⟩, ⟨32, 312638695, 0⟩, ⟨31, 312638695, 0⟩, ⟨33, 45917197389, 0⟩,
  ⟨29, 4135894433, 33⟩, ⟨29, 7105254539, 33⟩, ⟨25, 125932683, 29⟩, ⟨17, 34521, 21⟩,
  ⟨13, 34521, 17⟩, ⟨21, 25177331, 25⟩, ⟨15, 11507, 19⟩, ⟨15, 353361, 19⟩,
  ⟨10, 9297, 10⟩, ⟨25, 200395803, 29⟩, ⟨21, 32623643, 25⟩, ⟨12, 17417, 9⟩,
  ⟨11, 17417, 2⟩, ⟨12, 27651, 4⟩, ⟨11, 27651, 0⟩, ⟨13, 9217, 0⟩,
  ⟨12, 9217, 0⟩, ⟨14, 46763, 0⟩, ⟨13, 46763, 0⟩, ⟨14, 102969, 0⟩,
  ⟨13, 102969, 0⟩, ⟨15, 296467, 0⟩, ⟨14, 34323, 0⟩, ⟨15, 273585, 0⟩,
  ⟨14, 11441, 0⟩, ⟨16, 615483, 0⟩, ⟨15, 91195, 0⟩, ⟨16, 205161, 0⟩,
  ⟨15, 205161, 0⟩, ⟨17, 68387, 0⟩, ⟨16, 68387, 0⟩, ⟨18, 1420897, 0⟩,
  ⟨17, 1420897, 0⟩, ⟨18, 3269835, 0⟩, ⟨17, 1172683, 0⟩, ⟨19, 1089945, 0⟩,
  ⟨18, 1089945, 0⟩, ⟨19, 363315, 0⟩, ⟨18, 363315, 0⟩, ⟨20, 8509713, 0⟩,
  ⟨19, 121105, 0⟩, ⟨21, 2836571, 0⟩, ⟨20, 2836571, 0⟩, ⟨21, 23315145, 0⟩,
  ⟨20, 6537929, 0⟩, ⟨22, 41326147, 0⟩, ⟨21, 7771715, 0⟩, ⟨22, 58514625, 0⟩,
  ⟨21, 24960193, 0⟩, ⟨23, 19504875, 0⟩, ⟨22, 19504875, 0⟩, ⟨23, 6501625, 0⟩,
  ⟨22, 6501625, 0⟩, ⟨24, 181124179, 0⟩, ⟨23, 46906451, 0⟩, ⟨25, 239331697, 0⟩,
  ⟨24, 239331697, 0⟩, ⟨25, 258734203, 0⟩, ⟨24, 258734203, 0⟩, ⟨26, 265201705, 0⟩,
  ⟨25, 265201705, 0⟩, ⟨26, 804228451, 0⟩, ⟨25, 267357539, 0⟩, ⟨27, 2057645857, 0⟩,
  ⟨26, 983904033, 0⟩, ⟨28, 1401709835, 0⟩, ⟨27, 1401709835, 0⟩, ⟨28, 1898892377, 0⟩,
  ⟨27, 1898892377, 0⟩, ⟨29, 6359587187, 0⟩, ⟨28, 2064619891, 0⟩, ⟨29, 7846485457, 0⟩,
  ⟨28, 3551518161, 0⟩, ⟨30, 14068741275, 0⟩, ⟨29, 5478806683, 0⟩, ⟨30, 4689580425, 0⟩,
  ⟨29, 4689580425, 0⟩, ⟨31, 1563193475, 0⟩, ⟨30, 1563193475, 0⟩, ⟨32, 23427556737, 0⟩,
  ⟨33, 101806632201, 38⟩, ⟨25, 649547523, 30⟩, ⟨21, 45567747, 26⟩, ⟨21, 15189249, 26⟩,
  ⟨15, 509185, 20⟩, ⟨23, 72171947, 28⟩, ⟨19, 5063083, 24⟩, ⟨19, 12872505, 24⟩,
  ⟨13, 27449, 18⟩, ⟨21, 37845267, 26⟩, ⟨19, 4290835, 24⟩, ⟨11, 32177, 5⟩,
  ⟨10, 32177, 2⟩, ⟨11, 32571, 7⟩, ⟨10, 32571, 0⟩, ⟨12, 76393, 0⟩,
  ⟨11, 10857, 0⟩, ⟨13, 69155, 0⟩, ⟨12, 69155, 0⟩, ⟨13, 110433, 0⟩,
  ⟨12, 110433, 0⟩, ⟨14, 36811, 0⟩, ⟨13, 36811, 0⟩, ⟨14, 187033, 0⟩,
  ⟨13, 187033, 0⟩, ⟨15, 761395, 0⟩, ⟨14, 237107, 0⟩, ⟨15, 952849, 0⟩,
  ⟨14, 428561, 0⟩, ⟨16, 1016667, 0⟩, ⟨15, 1016667, 0⟩, ⟨17, 338889, 0⟩,
  ⟨16, 338889, 0⟩, ⟨17, 112963, 0⟩, ⟨16, 112963, 0⟩, ⟨18, 2833857, 0⟩,
  ⟨17, 2833857, 0⟩, ⟨18, 944619, 0⟩, ⟨17, 944619, 0⟩, ⟨19, 8703481, 0⟩,
  ⟨18, 314873, 0⟩, ⟨20, 14085971, 0⟩, ⟨19, 14085971, 0⟩, ⟨20, 27064945, 0⟩,
  ⟨19, 10287729, 0⟩, ⟨21, 53760891, 0⟩, ⟨20, 20206459, 0⟩, ⟨21, 17920297, 0⟩,
  ⟨20, 17920297, 0⟩, ⟨22, 50712675, 0⟩, ⟨21, 50712675, 0⟩, ⟨22, 16904225, 0⟩,
  ⟨21, 16904225, 0⟩, ⟨23, 95113227, 0⟩, ⟨22, 95113227, 0⟩, ⟨24, 300139865, 0⟩,
  ⟨23, 31704409, 0⟩, ⟨24, 457960563, 0⟩, ⟨23, 189525107, 0⟩, ⟨25, 689524433, 0⟩,
  ⟨24, 152653521, 0⟩, ⟨25, 587755419, 0⟩, ⟨24, 50884507, 0⟩, ⟨26, 195918473, 0⟩,
  ⟨25, 195918473, 0⟩, ⟨27, 3644445571, 0⟩, ⟨26, 1496961923, 0⟩, ⟨27, 4078126721, 0⟩,
  ⟨26, 1930643073, 0⟩, ⟨28, 2791031339, 0⟩, ⟨27, 2791031339, 0⟩, ⟨28, 6656966841, 0⟩,
  ⟨27, 2361999545, 0⟩, ⟨29, 2218988947, 0⟩, ⟨28, 2218988947, 0⟩, ⟨29, 12192909105, 0⟩,
  ⟨28, 3602974513, 0⟩, ⟨30, 4064303035, 0⟩, ⟨29, 4064303035, 0⟩, ⟨31, 47167752169, 0⟩
]

def profile (d δ g : ℕ) : Profile :=
  (table[(g-2)*80+2*d+δ]?).getD ⟨0, 0, 0⟩

def uniformWidth (g : ℕ) : ℕ := if g=2 then 35 else if g=3 then 32 else 33

set_option maxRecDepth 22000 in
set_option maxHeartbeats 6000000 in
private theorem checked : ∀ (g : Fin 3) (d : Fin 40) (δ : Fin 2),
    let G := 2+g.val
    let p := profile d.val δ.val G
    p.Certified d.val (d.val+2+δ.val) G ∧ p.width ≤ uniformWidth G := by decide

/-- Every cofactor on all 240 low-clock profiles has a paid comparison once
the secondary width reaches its individual threshold. -/
theorem parent_at_secondary_width {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {d δ g s u v w : ℕ} (hd : d < 40) (hδ : δ < 2) (hg : 2 ≤ g) (hgl : g ≤ 4)
    (shape : 3^(d+2+δ)*u=1+2^g*v) (odd : Odd v) (wpos : 0 < w)
    (second : 3*v+1=2^(s+1)*w) (hwidth : (profile d δ g).width ≤ s)
    (below : TriplingAgreementBelowWith W P (2^d*u)) : P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  have cert := checked ⟨g-2, by omega⟩ ⟨d, hd⟩ ⟨δ, hδ⟩
  change (profile d δ (2+(g-2))).Certified d (d+2+δ) (2+(g-2)) ∧ _ at cert
  rw [show 2+(g-2)=g by omega] at cert
  exact parent_of_profile hp hw hg (by omega) shape odd wpos second cert.1 hwidth below

/-- The three worst-case sufficient widths, in increasing clock order. -/
theorem profile_width_le {d δ g : ℕ} (hd : d < 40) (hδ : δ < 2) (hg : 2 ≤ g) (hgl : g ≤ 4) :
    (profile d δ g).width ≤ uniformWidth g := by
  have cert := (checked ⟨g-2, by omega⟩ ⟨d, hd⟩ ⟨δ, hδ⟩).2
  change (profile d δ (2+(g-2))).width ≤ uniformWidth (2+(g-2)) at cert
  rwa [show 2+(g-2)=g by omega] at cert

/-- A threshold independent of depth and phase at each of the three clocks. -/
theorem parent_of_uniform_width {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {d δ g s u v w : ℕ} (hd : d < 40) (hδ : δ < 2) (hg : 2 ≤ g) (hgl : g ≤ 4)
    (shape : 3^(d+2+δ)*u=1+2^g*v) (odd : Odd v) (wpos : 0 < w)
    (second : 3*v+1=2^(s+1)*w) (cut : uniformWidth g ≤ s)
    (below : TriplingAgreementBelowWith W P (2^d*u)) : P (2^d*u) ↔ P (9*(2^d*u)-1) :=
  parent_at_secondary_width hp hw hd hδ hg hgl shape odd wpos second
    ((profile_width_le hd hδ hg hgl).trans cut) below

private theorem small_reference : ∀ (d : Fin 5) (δ : Fin 2) (r : Fin 4),
    0 < d.val → (3^(d.val+2+δ.val)*r.val)%64 ≠ 1 := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem shallow_threshold : ∀ (d : Fin 5) (δ : Fin 2) (g : Fin 3),
    0 < d.val → (profile d.val δ.val (2+g.val)).width ≤ 29 := by decide

/-- On the full upper-first shallow branch of the joint induction, a secondary
width of 29 pays the parent for every cofactor and every compatible rank. -/
theorem parent_of_shallow_upper_first {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {d δ g a z s u v w : ℕ} (hd₀ : 1 ≤ d) (hd : d ≤ 4) (hδ : δ < 2)
    (hg : 2 ≤ g) (first : g < a) (ref : 3^(d+2+δ)*(u%4)=1+2^a*z)
    (shape : 3^(d+2+δ)*u=1+2^g*v) (odd : Odd v) (wpos : 0 < w)
    (second : 3*v+1=2^(s+1)*w) (cut : 29 ≤ s)
    (below : TriplingAgreementBelowWith W P (2^d*u)) : P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  have gsmall : g ≤ 4 := by
    by_contra! h
    have bad := small_reference ⟨d, by omega⟩ ⟨δ, hδ⟩ ⟨u%4, Nat.mod_lt _ (by decide)⟩ hd₀
    change (3^(d+2+δ)*(u%4))%64 ≠ 1 at bad
    have div : 64 ∣ 2^a*z := (Nat.pow_dvd_pow 2 (show 6 ≤ a by omega)).trans (dvd_mul_right _ _)
    rw [ref,Nat.add_mod,Nat.mod_eq_zero_of_dvd div] at bad
    exact bad (by decide)
  have limit := shallow_threshold ⟨d, by omega⟩ ⟨δ, hδ⟩ ⟨g-2, by omega⟩ hd₀
  change (profile d δ (2+(g-2))).width ≤ 29 at limit
  rw [show 2+(g-2)=g by omega] at limit
  exact parent_at_secondary_width hp hw (by omega) hδ hg gsmall shape odd wpos second (limit.trans cut) below

#print axioms parent_of_shallow_upper_first

#print axioms parent_of_uniform_width
#print axioms parent_at_secondary_width
#print axioms profile_width_le

end CollatzConjecture.TriplingSecondaryInterval
