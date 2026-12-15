/-!
# Signed H2 pair at depth 21

Formalization of the explicit signed pair from findings `n-bb59c078cf`
(think-4c21f0992991), building on kelvinleung's thresholds
(`n-2f42180e67`), the monotone leaf bound (`n-b50ef23002`), monotone
split-arm reducibility (`n-83008f92e0`), and signed contact
(`n-4594c91741`).

The class is parametrized by `k : Nat`:
`v k = 2272986411913 + 2677850419968 * k`, so `v k ≡ 3089766862 (mod 3^21)` and
`v k ≡ 137 (mod 256)`.  Labels are `X = 665 + 729v`,
`U = 5975 + 6561v = 9X - 10`, `O = 2098 + 2304v`.  The donors are the
affine forms obtained from the exact divisions
`D1 = (2^30 * X - 5213100734) / 3^18` and
`D2 = (2^41 * U - 69502058333050) / 3^27`.

One type has density `1 / (256 * 3^21) ≈ 3.7e-13`; this certificate
does not cover H2 and discharges neither Row314 callback.
-/

namespace SignedH2Depth21

/-- Shortcut Collatz map. -/
def T (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Iterated shortcut map: `iter A n = T^[A] n`. -/
def iter : Nat → Nat → Nat
  | 0, n => n
  | A + 1, n => T (iter A n)

theorem iter_add (m n x : Nat) : iter (m + n) x = iter m (iter n x) := by
  induction m with
  | zero => simp [iter]
  | succ m ih =>
      rw [show m + 1 + n = (m + n) + 1 from by omega]
      show T (iter (m + n) x) = T (iter m (iter n x))
      rw [ih]

/-- Parity word of the first `A` shortcut steps. -/
def parities : Nat → Nat → List Nat
  | _, 0 => []
  | n, A + 1 => (n % 2) :: parities (T n) A

theorem parity_affine {a b : Nat} (ha : a % 2 = 0 ∨ a % 2 = 1)
    (hb : b % 2 = 0) (k : Nat) : (a + b * k) % 2 = a % 2 := by
  have hb2 : (b * k) % 2 = 0 := by
    rw [Nat.mul_mod, hb]; simp
  rw [Nat.add_mod, hb2]
  cases ha with
  | inl h => rw [h]
  | inr h => rw [h]

theorem step_even {a b a' b' : Nat} (_ha : a % 2 = 0) (_hb : b % 2 = 0)
    (h1 : a = 2 * a') (h2 : b = 2 * b') (k : Nat) :
    T (a + b * k) = a' + b' * k := by
  subst h1; subst h2
  have h : 2 * a' + 2 * b' * k = 2 * (a' + b' * k) := by
    rw [Nat.left_distrib, Nat.mul_assoc]
  unfold T
  rw [h]
  simp

theorem step_odd {a b a' b' : Nat} (ha : a % 2 = 1) (hb : b % 2 = 0)
    (h1 : 3 * a + 1 = 2 * a') (h2 : 3 * b = 2 * b') (k : Nat) :
    T (a + b * k) = a' + b' * k := by
  have hpar : (a + b * k) % 2 ≠ 0 := by
    have hb2 : (b * k) % 2 = 0 := by
      rw [Nat.mul_mod, hb]; simp
    rw [Nat.add_mod, ha, hb2]
    decide
  have h : 3 * (a + b * k) + 1 = 2 * (a' + b' * k) := by
    have e1 : 3 * (a + b * k) = 3 * a + (3 * b) * k := by
      rw [Nat.left_distrib, Nat.mul_assoc]
    rw [e1, h2, Nat.left_distrib, Nat.mul_assoc]
    omega
  unfold T
  rw [ite_eq_right hpar, h]
  simp

/-- Class parameter: `v k ≡ 3089766862 (mod 3^21)`, `v k ≡ 137 (mod 256)`. -/
def v (k : Nat) : Nat := 2272986411913 + 2677850419968 * k

/-- Lower label `X = 665 + 729 * v k`. -/
def X (k : Nat) : Nat := 1657007094285242 + 1952152956156672 * k

/-- Upper label `U = 5975 + 6561 * v k = 9 * X k - 10`. -/
def U (k : Nat) : Nat := 14913063848567168 + 17569376605410048 * k

/-- Price ceiling `O = 2098 + 2304 * v k`. -/
def O (k : Nat) : Nat := 5236960693049650 + 6169767367606272 * k

/-- Lower donor, affine form of `(2^30 * X k - 5213100734) / 3^18`. -/
def D1 (k : Nat) : Nat := 4592420561935666 + 5410421842378752 * k

/-- Upper donor, affine form of `(2^41 * U k - 69502058333050) / 3^27`. -/
def D2 (k : Nat) : Nat := 4300538322288178 + 5066549580791808 * k

theorem v_mod_3pow21 (k : Nat) : v k % 3 ^ 21 = 3089766862 := by
  unfold v; omega

theorem v_mod_256 (k : Nat) : v k % 256 = 137 := by
  unfold v; omega

theorem X_eq (k : Nat) : X k = 665 + 729 * v k := by
  unfold X v; omega

theorem U_eq (k : Nat) : U k = 5975 + 6561 * v k := by
  unfold U v; omega

theorem O_eq (k : Nat) : O k = 2098 + 2304 * v k := by
  unfold O v; omega

theorem U_eq_nine_X_sub_ten (k : Nat) : U k + 10 = 9 * X k := by
  unfold U X; omega

/-- Exact division identity for the lower donor. -/
theorem D1_exact (k : Nat) :
    3 ^ 18 * D1 k + 5213100734 = 2 ^ 30 * X k := by
  unfold D1 X; omega

/-- Exact division identity for the upper donor. -/
theorem D2_exact (k : Nat) :
    3 ^ 27 * D2 k + 69502058333050 = 2 ^ 41 * U k := by
  unfold D2 U; omega

theorem D1_registered (k : Nat) : D1 k % 2304 = 2098 := by
  unfold D1; omega

theorem D2_registered (k : Nat) : D2 k % 2304 = 2098 := by
  unfold D2; omega

theorem D1_pos (k : Nat) : 0 < D1 k := by
  unfold D1; omega

theorem D2_pos (k : Nat) : 0 < D2 k := by
  unfold D2; omega

theorem D1_lt_O (k : Nat) : D1 k < O k := by
  unfold D1 O; omega

theorem D2_lt_O (k : Nat) : D2 k < O k := by
  unfold D2 O; omega

theorem d1_step0 (k : Nat) : T (4592420561935666 + 5410421842378752 * k) = 2296210280967833 + 2705210921189376 * k :=
  step_even (by decide) (by decide) (by decide) (by decide) k
theorem d1_step1 (k : Nat) : T (2296210280967833 + 2705210921189376 * k) = 3444315421451750 + 4057816381784064 * k :=
  step_odd (by decide) (by decide) (by decide) (by decide) k
theorem d1_step2 (k : Nat) : T (3444315421451750 + 4057816381784064 * k) = 1722157710725875 + 2028908190892032 * k :=
  step_even (by decide) (by decide) (by decide) (by decide) k
theorem d1_step3 (k : Nat) : T (1722157710725875 + 2028908190892032 * k) = 2583236566088813 + 3043362286338048 * k :=
  step_odd (by decide) (by decide) (by decide) (by decide) k
theorem d1_step4 (k : Nat) : T (2583236566088813 + 3043362286338048 * k) = 3874854849133220 + 4565043429507072 * k :=
  step_odd (by decide) (by decide) (by decide) (by decide) k
theorem d1_step5 (k : Nat) : T (3874854849133220 + 4565043429507072 * k) = 1937427424566610 + 2282521714753536 * k :=
  step_even (by decide) (by decide) (by decide) (by decide) k
theorem d1_step6 (k : Nat) : T (1937427424566610 + 2282521714753536 * k) = 968713712283305 + 1141260857376768 * k :=
  step_even (by decide) (by decide) (by decide) (by decide) k
theorem d1_step7 (k : Nat) : T (968713712283305 + 1141260857376768 * k) = 1453070568424958 + 1711891286065152 * k :=
  step_odd (by decide) (by decide) (by decide) (by decide) k
theorem d1_step8 (k : Nat) : T (1453070568424958 + 1711891286065152 * k) = 726535284212479 + 855945643032576 * k :=
  step_even (by decide) (by decide) (by decide) (by decide) k
theorem d1_step9 (k : Nat) : T (726535284212479 + 855945643032576 * k) = 1089802926318719 + 1283918464548864 * k :=
  step_odd (by decide) (by decide) (by decide) (by decide) k
theorem d1_step10 (k : Nat) : T (1089802926318719 + 1283918464548864 * k) = 1634704389478079 + 1925877696823296 * k :=
  step_odd (by decide) (by decide) (by decide) (by decide) k
theorem d1_step11 (k : Nat) : T (1634704389478079 + 1925877696823296 * k) = 2452056584217119 + 2888816545234944 * k :=
  step_odd (by decide) (by decide) (by decide) (by decide) k
theorem d1_step12 (k : Nat) : T (2452056584217119 + 2888816545234944 * k) = 3678084876325679 + 4333224817852416 * k :=
  step_odd (by decide) (by decide) (by decide) (by decide) k
theorem d1_step13 (k : Nat) : T (3678084876325679 + 4333224817852416 * k) = 5517127314488519 + 6499837226778624 * k :=
  step_odd (by decide) (by decide) (by decide) (by decide) k
theorem d1_step14 (k : Nat) : T (5517127314488519 + 6499837226778624 * k) = 8275690971732779 + 9749755840167936 * k :=
  step_odd (by decide) (by decide) (by decide) (by decide) k
theorem d1_step15 (k : Nat) : T (8275690971732779 + 9749755840167936 * k) = 12413536457599169 + 14624633760251904 * k :=
  step_odd (by decide) (by decide) (by decide) (by decide) k
theorem d1_step16 (k : Nat) : T (12413536457599169 + 14624633760251904 * k) = 18620304686398754 + 21936950640377856 * k :=
  step_odd (by decide) (by decide) (by decide) (by decide) k
theorem d1_step17 (k : Nat) : T (18620304686398754 + 21936950640377856 * k) = 9310152343199377 + 10968475320188928 * k :=
  step_even (by decide) (by decide) (by decide) (by decide) k
theorem d1_step18 (k : Nat) : T (9310152343199377 + 10968475320188928 * k) = 13965228514799066 + 16452712980283392 * k :=
  step_odd (by decide) (by decide) (by decide) (by decide) k
theorem d1_step19 (k : Nat) : T (13965228514799066 + 16452712980283392 * k) = 6982614257399533 + 8226356490141696 * k :=
  step_even (by decide) (by decide) (by decide) (by decide) k
theorem d1_step20 (k : Nat) : T (6982614257399533 + 8226356490141696 * k) = 10473921386099300 + 12339534735212544 * k :=
  step_odd (by decide) (by decide) (by decide) (by decide) k
theorem d1_step21 (k : Nat) : T (10473921386099300 + 12339534735212544 * k) = 5236960693049650 + 6169767367606272 * k :=
  step_even (by decide) (by decide) (by decide) (by decide) k
theorem d1_step22 (k : Nat) : T (5236960693049650 + 6169767367606272 * k) = 2618480346524825 + 3084883683803136 * k :=
  step_even (by decide) (by decide) (by decide) (by decide) k
theorem d1_step23 (k : Nat) : T (2618480346524825 + 3084883683803136 * k) = 3927720519787238 + 4627325525704704 * k :=
  step_odd (by decide) (by decide) (by decide) (by decide) k
theorem d1_step24 (k : Nat) : T (3927720519787238 + 4627325525704704 * k) = 1963860259893619 + 2313662762852352 * k :=
  step_even (by decide) (by decide) (by decide) (by decide) k
theorem d1_step25 (k : Nat) : T (1963860259893619 + 2313662762852352 * k) = 2945790389840429 + 3470494144278528 * k :=
  step_odd (by decide) (by decide) (by decide) (by decide) k
theorem d1_step26 (k : Nat) : T (2945790389840429 + 3470494144278528 * k) = 4418685584760644 + 5205741216417792 * k :=
  step_odd (by decide) (by decide) (by decide) (by decide) k
theorem d1_step27 (k : Nat) : T (4418685584760644 + 5205741216417792 * k) = 2209342792380322 + 2602870608208896 * k :=
  step_even (by decide) (by decide) (by decide) (by decide) k
theorem d1_step28 (k : Nat) : T (2209342792380322 + 2602870608208896 * k) = 1104671396190161 + 1301435304104448 * k :=
  step_even (by decide) (by decide) (by decide) (by decide) k
theorem d1_step29 (k : Nat) : T (1104671396190161 + 1301435304104448 * k) = 1657007094285242 + 1952152956156672 * k :=
  step_odd (by decide) (by decide) (by decide) (by decide) k

theorem d1_par0 (k : Nat) : (4592420561935666 + 5410421842378752 * k) % 2 = 0 := parity_affine (by decide) (by decide) k
theorem d1_par1 (k : Nat) : (2296210280967833 + 2705210921189376 * k) % 2 = 1 := parity_affine (by decide) (by decide) k
theorem d1_par2 (k : Nat) : (3444315421451750 + 4057816381784064 * k) % 2 = 0 := parity_affine (by decide) (by decide) k
theorem d1_par3 (k : Nat) : (1722157710725875 + 2028908190892032 * k) % 2 = 1 := parity_affine (by decide) (by decide) k
theorem d1_par4 (k : Nat) : (2583236566088813 + 3043362286338048 * k) % 2 = 1 := parity_affine (by decide) (by decide) k
theorem d1_par5 (k : Nat) : (3874854849133220 + 4565043429507072 * k) % 2 = 0 := parity_affine (by decide) (by decide) k
theorem d1_par6 (k : Nat) : (1937427424566610 + 2282521714753536 * k) % 2 = 0 := parity_affine (by decide) (by decide) k
theorem d1_par7 (k : Nat) : (968713712283305 + 1141260857376768 * k) % 2 = 1 := parity_affine (by decide) (by decide) k
theorem d1_par8 (k : Nat) : (1453070568424958 + 1711891286065152 * k) % 2 = 0 := parity_affine (by decide) (by decide) k
theorem d1_par9 (k : Nat) : (726535284212479 + 855945643032576 * k) % 2 = 1 := parity_affine (by decide) (by decide) k
theorem d1_par10 (k : Nat) : (1089802926318719 + 1283918464548864 * k) % 2 = 1 := parity_affine (by decide) (by decide) k
theorem d1_par11 (k : Nat) : (1634704389478079 + 1925877696823296 * k) % 2 = 1 := parity_affine (by decide) (by decide) k
theorem d1_par12 (k : Nat) : (2452056584217119 + 2888816545234944 * k) % 2 = 1 := parity_affine (by decide) (by decide) k
theorem d1_par13 (k : Nat) : (3678084876325679 + 4333224817852416 * k) % 2 = 1 := parity_affine (by decide) (by decide) k
theorem d1_par14 (k : Nat) : (5517127314488519 + 6499837226778624 * k) % 2 = 1 := parity_affine (by decide) (by decide) k
theorem d1_par15 (k : Nat) : (8275690971732779 + 9749755840167936 * k) % 2 = 1 := parity_affine (by decide) (by decide) k
theorem d1_par16 (k : Nat) : (12413536457599169 + 14624633760251904 * k) % 2 = 1 := parity_affine (by decide) (by decide) k
theorem d1_par17 (k : Nat) : (18620304686398754 + 21936950640377856 * k) % 2 = 0 := parity_affine (by decide) (by decide) k
theorem d1_par18 (k : Nat) : (9310152343199377 + 10968475320188928 * k) % 2 = 1 := parity_affine (by decide) (by decide) k
theorem d1_par19 (k : Nat) : (13965228514799066 + 16452712980283392 * k) % 2 = 0 := parity_affine (by decide) (by decide) k
theorem d1_par20 (k : Nat) : (6982614257399533 + 8226356490141696 * k) % 2 = 1 := parity_affine (by decide) (by decide) k
theorem d1_par21 (k : Nat) : (10473921386099300 + 12339534735212544 * k) % 2 = 0 := parity_affine (by decide) (by decide) k
theorem d1_par22 (k : Nat) : (5236960693049650 + 6169767367606272 * k) % 2 = 0 := parity_affine (by decide) (by decide) k
theorem d1_par23 (k : Nat) : (2618480346524825 + 3084883683803136 * k) % 2 = 1 := parity_affine (by decide) (by decide) k
theorem d1_par24 (k : Nat) : (3927720519787238 + 4627325525704704 * k) % 2 = 0 := parity_affine (by decide) (by decide) k
theorem d1_par25 (k : Nat) : (1963860259893619 + 2313662762852352 * k) % 2 = 1 := parity_affine (by decide) (by decide) k
theorem d1_par26 (k : Nat) : (2945790389840429 + 3470494144278528 * k) % 2 = 1 := parity_affine (by decide) (by decide) k
theorem d1_par27 (k : Nat) : (4418685584760644 + 5205741216417792 * k) % 2 = 0 := parity_affine (by decide) (by decide) k
theorem d1_par28 (k : Nat) : (2209342792380322 + 2602870608208896 * k) % 2 = 0 := parity_affine (by decide) (by decide) k
theorem d1_par29 (k : Nat) : (1104671396190161 + 1301435304104448 * k) % 2 = 1 := parity_affine (by decide) (by decide) k

theorem d2_step0 (k : Nat) : T (4300538322288178 + 5066549580791808 * k) = 2150269161144089 + 2533274790395904 * k :=
  step_even (by decide) (by decide) (by decide) (by decide) k
theorem d2_step1 (k : Nat) : T (2150269161144089 + 2533274790395904 * k) = 3225403741716134 + 3799912185593856 * k :=
  step_odd (by decide) (by decide) (by decide) (by decide) k
theorem d2_step2 (k : Nat) : T (3225403741716134 + 3799912185593856 * k) = 1612701870858067 + 1899956092796928 * k :=
  step_even (by decide) (by decide) (by decide) (by decide) k
theorem d2_step3 (k : Nat) : T (1612701870858067 + 1899956092796928 * k) = 2419052806287101 + 2849934139195392 * k :=
  step_odd (by decide) (by decide) (by decide) (by decide) k
theorem d2_step4 (k : Nat) : T (2419052806287101 + 2849934139195392 * k) = 3628579209430652 + 4274901208793088 * k :=
  step_odd (by decide) (by decide) (by decide) (by decide) k
theorem d2_step5 (k : Nat) : T (3628579209430652 + 4274901208793088 * k) = 1814289604715326 + 2137450604396544 * k :=
  step_even (by decide) (by decide) (by decide) (by decide) k
theorem d2_step6 (k : Nat) : T (1814289604715326 + 2137450604396544 * k) = 907144802357663 + 1068725302198272 * k :=
  step_even (by decide) (by decide) (by decide) (by decide) k
theorem d2_step7 (k : Nat) : T (907144802357663 + 1068725302198272 * k) = 1360717203536495 + 1603087953297408 * k :=
  step_odd (by decide) (by decide) (by decide) (by decide) k
theorem d2_step8 (k : Nat) : T (1360717203536495 + 1603087953297408 * k) = 2041075805304743 + 2404631929946112 * k :=
  step_odd (by decide) (by decide) (by decide) (by decide) k
theorem d2_step9 (k : Nat) : T (2041075805304743 + 2404631929946112 * k) = 3061613707957115 + 3606947894919168 * k :=
  step_odd (by decide) (by decide) (by decide) (by decide) k
theorem d2_step10 (k : Nat) : T (3061613707957115 + 3606947894919168 * k) = 4592420561935673 + 5410421842378752 * k :=
  step_odd (by decide) (by decide) (by decide) (by decide) k
theorem d2_step11 (k : Nat) : T (4592420561935673 + 5410421842378752 * k) = 6888630842903510 + 8115632763568128 * k :=
  step_odd (by decide) (by decide) (by decide) (by decide) k
theorem d2_step12 (k : Nat) : T (6888630842903510 + 8115632763568128 * k) = 3444315421451755 + 4057816381784064 * k :=
  step_even (by decide) (by decide) (by decide) (by decide) k
theorem d2_step13 (k : Nat) : T (3444315421451755 + 4057816381784064 * k) = 5166473132177633 + 6086724572676096 * k :=
  step_odd (by decide) (by decide) (by decide) (by decide) k
theorem d2_step14 (k : Nat) : T (5166473132177633 + 6086724572676096 * k) = 7749709698266450 + 9130086859014144 * k :=
  step_odd (by decide) (by decide) (by decide) (by decide) k
theorem d2_step15 (k : Nat) : T (7749709698266450 + 9130086859014144 * k) = 3874854849133225 + 4565043429507072 * k :=
  step_even (by decide) (by decide) (by decide) (by decide) k
theorem d2_step16 (k : Nat) : T (3874854849133225 + 4565043429507072 * k) = 5812282273699838 + 6847565144260608 * k :=
  step_odd (by decide) (by decide) (by decide) (by decide) k
theorem d2_step17 (k : Nat) : T (5812282273699838 + 6847565144260608 * k) = 2906141136849919 + 3423782572130304 * k :=
  step_even (by decide) (by decide) (by decide) (by decide) k
theorem d2_step18 (k : Nat) : T (2906141136849919 + 3423782572130304 * k) = 4359211705274879 + 5135673858195456 * k :=
  step_odd (by decide) (by decide) (by decide) (by decide) k
theorem d2_step19 (k : Nat) : T (4359211705274879 + 5135673858195456 * k) = 6538817557912319 + 7703510787293184 * k :=
  step_odd (by decide) (by decide) (by decide) (by decide) k
theorem d2_step20 (k : Nat) : T (6538817557912319 + 7703510787293184 * k) = 9808226336868479 + 11555266180939776 * k :=
  step_odd (by decide) (by decide) (by decide) (by decide) k
theorem d2_step21 (k : Nat) : T (9808226336868479 + 11555266180939776 * k) = 14712339505302719 + 17332899271409664 * k :=
  step_odd (by decide) (by decide) (by decide) (by decide) k
theorem d2_step22 (k : Nat) : T (14712339505302719 + 17332899271409664 * k) = 22068509257954079 + 25999348907114496 * k :=
  step_odd (by decide) (by decide) (by decide) (by decide) k
theorem d2_step23 (k : Nat) : T (22068509257954079 + 25999348907114496 * k) = 33102763886931119 + 38999023360671744 * k :=
  step_odd (by decide) (by decide) (by decide) (by decide) k
theorem d2_step24 (k : Nat) : T (33102763886931119 + 38999023360671744 * k) = 49654145830396679 + 58498535041007616 * k :=
  step_odd (by decide) (by decide) (by decide) (by decide) k
theorem d2_step25 (k : Nat) : T (49654145830396679 + 58498535041007616 * k) = 74481218745595019 + 87747802561511424 * k :=
  step_odd (by decide) (by decide) (by decide) (by decide) k
theorem d2_step26 (k : Nat) : T (74481218745595019 + 87747802561511424 * k) = 111721828118392529 + 131621703842267136 * k :=
  step_odd (by decide) (by decide) (by decide) (by decide) k
theorem d2_step27 (k : Nat) : T (111721828118392529 + 131621703842267136 * k) = 167582742177588794 + 197432555763400704 * k :=
  step_odd (by decide) (by decide) (by decide) (by decide) k
theorem d2_step28 (k : Nat) : T (167582742177588794 + 197432555763400704 * k) = 83791371088794397 + 98716277881700352 * k :=
  step_even (by decide) (by decide) (by decide) (by decide) k
theorem d2_step29 (k : Nat) : T (83791371088794397 + 98716277881700352 * k) = 125687056633191596 + 148074416822550528 * k :=
  step_odd (by decide) (by decide) (by decide) (by decide) k
theorem d2_step30 (k : Nat) : T (125687056633191596 + 148074416822550528 * k) = 62843528316595798 + 74037208411275264 * k :=
  step_even (by decide) (by decide) (by decide) (by decide) k
theorem d2_step31 (k : Nat) : T (62843528316595798 + 74037208411275264 * k) = 31421764158297899 + 37018604205637632 * k :=
  step_even (by decide) (by decide) (by decide) (by decide) k
theorem d2_step32 (k : Nat) : T (31421764158297899 + 37018604205637632 * k) = 47132646237446849 + 55527906308456448 * k :=
  step_odd (by decide) (by decide) (by decide) (by decide) k
theorem d2_step33 (k : Nat) : T (47132646237446849 + 55527906308456448 * k) = 70698969356170274 + 83291859462684672 * k :=
  step_odd (by decide) (by decide) (by decide) (by decide) k
theorem d2_step34 (k : Nat) : T (70698969356170274 + 83291859462684672 * k) = 35349484678085137 + 41645929731342336 * k :=
  step_even (by decide) (by decide) (by decide) (by decide) k
theorem d2_step35 (k : Nat) : T (35349484678085137 + 41645929731342336 * k) = 53024227017127706 + 62468894597013504 * k :=
  step_odd (by decide) (by decide) (by decide) (by decide) k
theorem d2_step36 (k : Nat) : T (53024227017127706 + 62468894597013504 * k) = 26512113508563853 + 31234447298506752 * k :=
  step_even (by decide) (by decide) (by decide) (by decide) k
theorem d2_step37 (k : Nat) : T (26512113508563853 + 31234447298506752 * k) = 39768170262845780 + 46851670947760128 * k :=
  step_odd (by decide) (by decide) (by decide) (by decide) k
theorem d2_step38 (k : Nat) : T (39768170262845780 + 46851670947760128 * k) = 19884085131422890 + 23425835473880064 * k :=
  step_even (by decide) (by decide) (by decide) (by decide) k
theorem d2_step39 (k : Nat) : T (19884085131422890 + 23425835473880064 * k) = 9942042565711445 + 11712917736940032 * k :=
  step_even (by decide) (by decide) (by decide) (by decide) k
theorem d2_step40 (k : Nat) : T (9942042565711445 + 11712917736940032 * k) = 14913063848567168 + 17569376605410048 * k :=
  step_odd (by decide) (by decide) (by decide) (by decide) k

theorem d2_par0 (k : Nat) : (4300538322288178 + 5066549580791808 * k) % 2 = 0 := parity_affine (by decide) (by decide) k
theorem d2_par1 (k : Nat) : (2150269161144089 + 2533274790395904 * k) % 2 = 1 := parity_affine (by decide) (by decide) k
theorem d2_par2 (k : Nat) : (3225403741716134 + 3799912185593856 * k) % 2 = 0 := parity_affine (by decide) (by decide) k
theorem d2_par3 (k : Nat) : (1612701870858067 + 1899956092796928 * k) % 2 = 1 := parity_affine (by decide) (by decide) k
theorem d2_par4 (k : Nat) : (2419052806287101 + 2849934139195392 * k) % 2 = 1 := parity_affine (by decide) (by decide) k
theorem d2_par5 (k : Nat) : (3628579209430652 + 4274901208793088 * k) % 2 = 0 := parity_affine (by decide) (by decide) k
theorem d2_par6 (k : Nat) : (1814289604715326 + 2137450604396544 * k) % 2 = 0 := parity_affine (by decide) (by decide) k
theorem d2_par7 (k : Nat) : (907144802357663 + 1068725302198272 * k) % 2 = 1 := parity_affine (by decide) (by decide) k
theorem d2_par8 (k : Nat) : (1360717203536495 + 1603087953297408 * k) % 2 = 1 := parity_affine (by decide) (by decide) k
theorem d2_par9 (k : Nat) : (2041075805304743 + 2404631929946112 * k) % 2 = 1 := parity_affine (by decide) (by decide) k
theorem d2_par10 (k : Nat) : (3061613707957115 + 3606947894919168 * k) % 2 = 1 := parity_affine (by decide) (by decide) k
theorem d2_par11 (k : Nat) : (4592420561935673 + 5410421842378752 * k) % 2 = 1 := parity_affine (by decide) (by decide) k
theorem d2_par12 (k : Nat) : (6888630842903510 + 8115632763568128 * k) % 2 = 0 := parity_affine (by decide) (by decide) k
theorem d2_par13 (k : Nat) : (3444315421451755 + 4057816381784064 * k) % 2 = 1 := parity_affine (by decide) (by decide) k
theorem d2_par14 (k : Nat) : (5166473132177633 + 6086724572676096 * k) % 2 = 1 := parity_affine (by decide) (by decide) k
theorem d2_par15 (k : Nat) : (7749709698266450 + 9130086859014144 * k) % 2 = 0 := parity_affine (by decide) (by decide) k
theorem d2_par16 (k : Nat) : (3874854849133225 + 4565043429507072 * k) % 2 = 1 := parity_affine (by decide) (by decide) k
theorem d2_par17 (k : Nat) : (5812282273699838 + 6847565144260608 * k) % 2 = 0 := parity_affine (by decide) (by decide) k
theorem d2_par18 (k : Nat) : (2906141136849919 + 3423782572130304 * k) % 2 = 1 := parity_affine (by decide) (by decide) k
theorem d2_par19 (k : Nat) : (4359211705274879 + 5135673858195456 * k) % 2 = 1 := parity_affine (by decide) (by decide) k
theorem d2_par20 (k : Nat) : (6538817557912319 + 7703510787293184 * k) % 2 = 1 := parity_affine (by decide) (by decide) k
theorem d2_par21 (k : Nat) : (9808226336868479 + 11555266180939776 * k) % 2 = 1 := parity_affine (by decide) (by decide) k
theorem d2_par22 (k : Nat) : (14712339505302719 + 17332899271409664 * k) % 2 = 1 := parity_affine (by decide) (by decide) k
theorem d2_par23 (k : Nat) : (22068509257954079 + 25999348907114496 * k) % 2 = 1 := parity_affine (by decide) (by decide) k
theorem d2_par24 (k : Nat) : (33102763886931119 + 38999023360671744 * k) % 2 = 1 := parity_affine (by decide) (by decide) k
theorem d2_par25 (k : Nat) : (49654145830396679 + 58498535041007616 * k) % 2 = 1 := parity_affine (by decide) (by decide) k
theorem d2_par26 (k : Nat) : (74481218745595019 + 87747802561511424 * k) % 2 = 1 := parity_affine (by decide) (by decide) k
theorem d2_par27 (k : Nat) : (111721828118392529 + 131621703842267136 * k) % 2 = 1 := parity_affine (by decide) (by decide) k
theorem d2_par28 (k : Nat) : (167582742177588794 + 197432555763400704 * k) % 2 = 0 := parity_affine (by decide) (by decide) k
theorem d2_par29 (k : Nat) : (83791371088794397 + 98716277881700352 * k) % 2 = 1 := parity_affine (by decide) (by decide) k
theorem d2_par30 (k : Nat) : (125687056633191596 + 148074416822550528 * k) % 2 = 0 := parity_affine (by decide) (by decide) k
theorem d2_par31 (k : Nat) : (62843528316595798 + 74037208411275264 * k) % 2 = 0 := parity_affine (by decide) (by decide) k
theorem d2_par32 (k : Nat) : (31421764158297899 + 37018604205637632 * k) % 2 = 1 := parity_affine (by decide) (by decide) k
theorem d2_par33 (k : Nat) : (47132646237446849 + 55527906308456448 * k) % 2 = 1 := parity_affine (by decide) (by decide) k
theorem d2_par34 (k : Nat) : (70698969356170274 + 83291859462684672 * k) % 2 = 0 := parity_affine (by decide) (by decide) k
theorem d2_par35 (k : Nat) : (35349484678085137 + 41645929731342336 * k) % 2 = 1 := parity_affine (by decide) (by decide) k
theorem d2_par36 (k : Nat) : (53024227017127706 + 62468894597013504 * k) % 2 = 0 := parity_affine (by decide) (by decide) k
theorem d2_par37 (k : Nat) : (26512113508563853 + 31234447298506752 * k) % 2 = 1 := parity_affine (by decide) (by decide) k
theorem d2_par38 (k : Nat) : (39768170262845780 + 46851670947760128 * k) % 2 = 0 := parity_affine (by decide) (by decide) k
theorem d2_par39 (k : Nat) : (19884085131422890 + 23425835473880064 * k) % 2 = 0 := parity_affine (by decide) (by decide) k
theorem d2_par40 (k : Nat) : (9942042565711445 + 11712917736940032 * k) % 2 = 1 := parity_affine (by decide) (by decide) k

theorem x_step0 (k : Nat) : T (1657007094285242 + 1952152956156672 * k) = 828503547142621 + 976076478078336 * k :=
  step_even (by decide) (by decide) (by decide) (by decide) k
theorem x_step1 (k : Nat) : T (828503547142621 + 976076478078336 * k) = 1242755320713932 + 1464114717117504 * k :=
  step_odd (by decide) (by decide) (by decide) (by decide) k
theorem x_step2 (k : Nat) : T (1242755320713932 + 1464114717117504 * k) = 621377660356966 + 732057358558752 * k :=
  step_even (by decide) (by decide) (by decide) (by decide) k
theorem x_step3 (k : Nat) : T (621377660356966 + 732057358558752 * k) = 310688830178483 + 366028679279376 * k :=
  step_even (by decide) (by decide) (by decide) (by decide) k
theorem x_step4 (k : Nat) : T (310688830178483 + 366028679279376 * k) = 466033245267725 + 549043018919064 * k :=
  step_odd (by decide) (by decide) (by decide) (by decide) k
theorem x_step5 (k : Nat) : T (466033245267725 + 549043018919064 * k) = 699049867901588 + 823564528378596 * k :=
  step_odd (by decide) (by decide) (by decide) (by decide) k
theorem x_step6 (k : Nat) : T (699049867901588 + 823564528378596 * k) = 349524933950794 + 411782264189298 * k :=
  step_even (by decide) (by decide) (by decide) (by decide) k
theorem x_step7 (k : Nat) : T (349524933950794 + 411782264189298 * k) = 174762466975397 + 205891132094649 * k :=
  step_even (by decide) (by decide) (by decide) (by decide) k

theorem u_step0 (k : Nat) : T (14913063848567168 + 17569376605410048 * k) = 7456531924283584 + 8784688302705024 * k :=
  step_even (by decide) (by decide) (by decide) (by decide) k
theorem u_step1 (k : Nat) : T (7456531924283584 + 8784688302705024 * k) = 3728265962141792 + 4392344151352512 * k :=
  step_even (by decide) (by decide) (by decide) (by decide) k
theorem u_step2 (k : Nat) : T (3728265962141792 + 4392344151352512 * k) = 1864132981070896 + 2196172075676256 * k :=
  step_even (by decide) (by decide) (by decide) (by decide) k
theorem u_step3 (k : Nat) : T (1864132981070896 + 2196172075676256 * k) = 932066490535448 + 1098086037838128 * k :=
  step_even (by decide) (by decide) (by decide) (by decide) k
theorem u_step4 (k : Nat) : T (932066490535448 + 1098086037838128 * k) = 466033245267724 + 549043018919064 * k :=
  step_even (by decide) (by decide) (by decide) (by decide) k
theorem u_step5 (k : Nat) : T (466033245267724 + 549043018919064 * k) = 233016622633862 + 274521509459532 * k :=
  step_even (by decide) (by decide) (by decide) (by decide) k
theorem u_step6 (k : Nat) : T (233016622633862 + 274521509459532 * k) = 116508311316931 + 137260754729766 * k :=
  step_even (by decide) (by decide) (by decide) (by decide) k
theorem u_step7 (k : Nat) : T (116508311316931 + 137260754729766 * k) = 174762466975397 + 205891132094649 * k :=
  step_odd (by decide) (by decide) (by decide) (by decide) k

/-- Lower donor reaches `X` in 30 shortcut steps. -/
theorem D1_reaches_X (k : Nat) : iter 30 (D1 k) = X k := by
  unfold D1 X
  simp only [iter]
  rw [d1_step0 k, d1_step1 k, d1_step2 k, d1_step3 k, d1_step4 k, d1_step5 k, d1_step6 k, d1_step7 k, d1_step8 k, d1_step9 k, d1_step10 k, d1_step11 k, d1_step12 k, d1_step13 k, d1_step14 k, d1_step15 k, d1_step16 k, d1_step17 k, d1_step18 k, d1_step19 k, d1_step20 k, d1_step21 k, d1_step22 k, d1_step23 k, d1_step24 k, d1_step25 k, d1_step26 k, d1_step27 k, d1_step28 k, d1_step29 k]

/-- Upper donor reaches `U` in 41 shortcut steps. -/
theorem D2_reaches_U (k : Nat) : iter 41 (D2 k) = U k := by
  unfold D2 U
  simp only [iter]
  rw [d2_step0 k, d2_step1 k, d2_step2 k, d2_step3 k, d2_step4 k, d2_step5 k, d2_step6 k, d2_step7 k, d2_step8 k, d2_step9 k, d2_step10 k, d2_step11 k, d2_step12 k, d2_step13 k, d2_step14 k, d2_step15 k, d2_step16 k, d2_step17 k, d2_step18 k, d2_step19 k, d2_step20 k, d2_step21 k, d2_step22 k, d2_step23 k, d2_step24 k, d2_step25 k, d2_step26 k, d2_step27 k, d2_step28 k, d2_step29 k, d2_step30 k, d2_step31 k, d2_step32 k, d2_step33 k, d2_step34 k, d2_step35 k, d2_step36 k, d2_step37 k, d2_step38 k, d2_step39 k, d2_step40 k]

/-- Lower parity word `010110010111111110101001011001`. -/
theorem D1_word (k : Nat) :
    parities (D1 k) 30 =
      [0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0,
       0, 1, 0, 1, 1, 0, 0, 1] := by
  unfold D1
  simp only [parities]
  rw [d1_par0 k, d1_step0 k, d1_par1 k, d1_step1 k, d1_par2 k, d1_step2 k, d1_par3 k, d1_step3 k, d1_par4 k, d1_step4 k, d1_par5 k, d1_step5 k, d1_par6 k, d1_step6 k, d1_par7 k, d1_step7 k, d1_par8 k, d1_step8 k, d1_par9 k, d1_step9 k, d1_par10 k, d1_step10 k, d1_par11 k, d1_step11 k, d1_par12 k, d1_step12 k, d1_par13 k, d1_step13 k, d1_par14 k, d1_step14 k, d1_par15 k, d1_step15 k, d1_par16 k, d1_step16 k, d1_par17 k, d1_step17 k, d1_par18 k, d1_step18 k, d1_par19 k, d1_step19 k, d1_par20 k, d1_step20 k, d1_par21 k, d1_step21 k, d1_par22 k, d1_step22 k, d1_par23 k, d1_step23 k, d1_par24 k, d1_step24 k, d1_par25 k, d1_step25 k, d1_par26 k, d1_step26 k, d1_par27 k, d1_step27 k, d1_par28 k, d1_step28 k, d1_par29 k]

/-- Upper parity word `01011001111101101011111111110100110101001`. -/
theorem D2_word (k : Nat) :
    parities (D2 k) 41 =
      [0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1,
       1, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1] := by
  unfold D2
  simp only [parities]
  rw [d2_par0 k, d2_step0 k, d2_par1 k, d2_step1 k, d2_par2 k, d2_step2 k, d2_par3 k, d2_step3 k, d2_par4 k, d2_step4 k, d2_par5 k, d2_step5 k, d2_par6 k, d2_step6 k, d2_par7 k, d2_step7 k, d2_par8 k, d2_step8 k, d2_par9 k, d2_step9 k, d2_par10 k, d2_step10 k, d2_par11 k, d2_step11 k, d2_par12 k, d2_step12 k, d2_par13 k, d2_step13 k, d2_par14 k, d2_step14 k, d2_par15 k, d2_step15 k, d2_par16 k, d2_step16 k, d2_par17 k, d2_step17 k, d2_par18 k, d2_step18 k, d2_par19 k, d2_step19 k, d2_par20 k, d2_step20 k, d2_par21 k, d2_step21 k, d2_par22 k, d2_step22 k, d2_par23 k, d2_step23 k, d2_par24 k, d2_step24 k, d2_par25 k, d2_step25 k, d2_par26 k, d2_step26 k, d2_par27 k, d2_step27 k, d2_par28 k, d2_step28 k, d2_par29 k, d2_step29 k, d2_par30 k, d2_step30 k, d2_par31 k, d2_step31 k, d2_par32 k, d2_step32 k, d2_par33 k, d2_step33 k, d2_par34 k, d2_step34 k, d2_par35 k, d2_step35 k, d2_par36 k, d2_step36 k, d2_par37 k, d2_step37 k, d2_par38 k, d2_step38 k, d2_par39 k, d2_step39 k, d2_par40 k]

/-- Signed contact: the two labels meet after 8 further steps. -/
theorem contact (k : Nat) : iter 8 (X k) = iter 8 (U k) := by
  have hx : iter 8 (X k) = 174762466975397 + 205891132094649 * k := by
    unfold X
    simp only [iter]
    rw [x_step0 k, x_step1 k, x_step2 k, x_step3 k, x_step4 k, x_step5 k, x_step6 k, x_step7 k]
  have hu : iter 8 (U k) = 174762466975397 + 205891132094649 * k := by
    unfold U
    simp only [iter]
    rw [u_step0 k, u_step1 k, u_step2 k, u_step3 k, u_step4 k, u_step5 k, u_step6 k, u_step7 k]
  rw [hx, hu]

/-- The signed pair meets: `T^38 (D1 k) = T^49 (D2 k)`, strictly after
both label meetings (30 and 41 steps respectively). -/
theorem signed_pair_meets (k : Nat) : iter 38 (D1 k) = iter 49 (D2 k) := by
  have h38 : iter 38 (D1 k) = iter 8 (X k) := by
    rw [show 38 = 8 + 30 from rfl, iter_add,
      D1_reaches_X k]
  have h49 : iter 49 (D2 k) = iter 8 (U k) := by
    rw [show 49 = 8 + 41 from rfl, iter_add,
      D2_reaches_U k]
  rw [h38, h49, contact k]

end SignedH2Depth21

#print axioms SignedH2Depth21.signed_pair_meets
#print axioms SignedH2Depth21.D1_word
#print axioms SignedH2Depth21.D2_word
