import Collatz.Ledger.MixedResiduesMore

namespace CollatzConjecture.Row314FirstDropHorizon

open Function

private structure Lower (b q m s : ℕ) : Prop where
  get : m * 2^s ≤ b^q

private structure Upper (b q m s : ℕ) : Prop where
  get : b^q ≤ m * 2^s

private theorem roundDown {b m s q n d r : ℕ} (bound : Lower b q m s)
    (rounding : n * 2^r ≤ m*m*b^d) :
    Lower b (2*q+d) n (2*s+r) := by
  constructor
  calc
    _ = (n*2^r) * (2^s*2^s) := by rw [two_mul, pow_add, pow_add]; ring
    _ ≤ (m*m*b^d) * (2^s*2^s) := Nat.mul_le_mul_right _ rounding
    _ = ((m*2^s)*(m*2^s))*b^d := by ring
    _ ≤ (b^q*b^q)*b^d := Nat.mul_le_mul_right _ (Nat.mul_le_mul bound.get bound.get)
    _ = _ := by rw [two_mul, pow_add, pow_add]

private theorem roundUp {b m s q n d r : ℕ} (bound : Upper b q m s)
    (rounding : m*m*b^d ≤ n * 2^r) :
    Upper b (2*q+d) n (2*s+r) := by
  constructor
  calc
    _ = (b^q*b^q)*b^d := by rw [two_mul, pow_add, pow_add]
    _ ≤ ((m*2^s)*(m*2^s))*b^d := Nat.mul_le_mul_right _ (Nat.mul_le_mul bound.get bound.get)
    _ = (m*m*b^d) * (2^s*2^s) := by ring
    _ ≤ (n*2^r) * (2^s*2^s) := Nat.mul_le_mul_right _ rounding
    _ = _ := by rw [two_mul, pow_add, pow_add]; ring

private structure SmallerPower (a i b j : ℕ) : Prop where
  get : a^i < b^j

private theorem finishLower {b q m s t : ℕ} (v : Lower b q m s) (small : 2^t < m) :
    SmallerPower 2 (t+s) b q := by
  constructor
  rw [pow_add]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right small (Nat.two_pow_pos _)) v.get

private theorem finishUpper {b q m s t : ℕ} (v : Upper b q m s) (small : m < 2^t) :
    SmallerPower b q 2 (t+s) := by
  constructor
  rw [pow_add]
  exact lt_of_le_of_lt v.get (Nat.mul_lt_mul_of_pos_right small (Nat.two_pow_pos _))


private theorem leftBound : SmallerPower 2 103768467013 3 65470613321 := by
  have z0 : Lower 3 0 1 0 := ⟨by decide⟩
  have z1 : Lower 3 1 3 0 := roundDown (d := 1) (r := 0) z0 (by decide)
  have z2 : Lower 3 3 27 0 := roundDown (d := 1) (r := 0) z1 (by decide)
  have z3 : Lower 3 7 2187 0 := roundDown (d := 1) (r := 0) z2 (by decide)
  have z4 : Lower 3 15 14348907 0 := roundDown (d := 1) (r := 0) z3 (by decide)
  have z5 : Lower 3 30 205891132094649 0 := roundDown (d := 0) (r := 0) z4 (by decide)
  have z6 : Lower 3 60 42391158275216203514294433201 0 := roundDown (d := 0) (r := 0) z5 (by decide)
  have z7 : Lower 3 121 1141595197937141133421920422900968211 72 := roundDown (d := 1) (r := 72) z6 (by decide)
  have z8 : Lower 3 243 735336375749201805968560965340295616 266 := roundDown (d := 1) (r := 122) z7 (by decide)
  have z9 : Lower 3 487 1220376610817635498866276846576576604 652 := roundDown (d := 1) (r := 120) z8 (by decide)
  have z10 : Lower 3 975 840329354869979309967859703539386180 1426 := roundDown (d := 1) (r := 122) z9 (by decide)
  have z11 : Lower 3 1951 796876187037282992077398667578547683 2973 := roundDown (d := 1) (r := 121) z10 (by decide)
  have z12 : Lower 3 3902 955459348555326239328662302940498163 6065 := roundDown (d := 0) (r := 119) z11 (by decide)
  have z13 : Lower 3 7804 686791558435913623552750525724085386 12250 := roundDown (d := 0) (r := 120) z12 (by decide)
  have z14 : Lower 3 15609 1064563745801110584352499250229712546 24620 := roundDown (d := 1) (r := 120) z13 (by decide)
  have z15 : Lower 3 31218 852597125901546014312133934775871458 49360 := roundDown (d := 0) (r := 120) z14 (by decide)
  have z16 : Lower 3 62437 820312837301841879690027653910986684 98841 := roundDown (d := 1) (r := 121) z15 (by decide)
  have z17 : Lower 3 124875 759365383338363421154483724294914925 197803 := roundDown (d := 1) (r := 121) z16 (by decide)
  have z18 : Lower 3 249750 867625098540169207200402381972359698 395725 := roundDown (d := 0) (r := 119) z17 (by decide)
  have z19 : Lower 3 499501 849485544245163752331901574617841476 791571 := roundDown (d := 1) (r := 121) z18 (by decide)
  have z20 : Lower 3 999002 1085781659985845292676417671908396360 1583261 := roundDown (d := 0) (r := 119) z19 (by decide)
  have z21 : Lower 3 1998004 886922196116895993458307072179180072 3166642 := roundDown (d := 0) (r := 120) z20 (by decide)
  have z22 : Lower 3 3996009 887693064462174678409811652278063960 6333405 := roundDown (d := 1) (r := 121) z21 (by decide)
  have z23 : Lower 3 7992018 1185649082314022759916656221029064533 12666929 := roundDown (d := 0) (r := 119) z22 (by decide)
  have z24 : Lower 3 15984036 1057579099183788779849257138648093274 25333978 := roundDown (d := 0) (r := 120) z23 (by decide)
  have z25 : Lower 3 31968072 841445978099437968150101807996301049 50668076 := roundDown (d := 0) (r := 120) z24 (by decide)
  have z26 : Lower 3 63936145 798995360056673814345177044059329870 101336273 := roundDown (d := 1) (r := 121) z25 (by decide)
  have z27 : Lower 3 127872291 720410931100408225495273475557612487 202672667 := roundDown (d := 1) (r := 121) z26 (by decide)
  have z28 : Lower 3 255744583 1171338351196454689392711362038427769 405345454 := roundDown (d := 1) (r := 120) z27 (by decide)
  have z29 : Lower 3 511489166 1032203306983040381392777102000761466 810691028 := roundDown (d := 0) (r := 120) z28 (by decide)
  have z30 : Lower 3 1022978333 1202326091150647347684244461446849439 1621382177 := roundDown (d := 1) (r := 121) z29 (by decide)
  have z31 : Lower 3 2045956666 1087539559838993378570604145863062907 3242764474 := roundDown (d := 0) (r := 120) z30 (by decide)
  have z32 : Lower 3 4091913332 889796406609970726934745039028206899 6485529068 := roundDown (d := 0) (r := 120) z31 (by decide)
  have z33 : Lower 3 8183826665 893455804113377023741290410510842642 12971058257 := roundDown (d := 1) (r := 121) z32 (by decide)
  have z34 : Lower 3 16367653330 1201093080246933294624577567409387968 25942116633 := roundDown (d := 0) (r := 119) z33 (by decide)
  have z35 : Lower 3 32735306660 1085310113834300493708574428019811445 51884233386 := roundDown (d := 0) (r := 120) z34 (by decide)
  have z36 : Lower 3 65470613321 664613997895523292543956978534630587 103768466894 := roundDown (d := 1) (r := 122) z35 (by decide)
  exact finishLower (t := 119) z36 (by decide)

private theorem rightBound : SmallerPower 7083549724304467820545 6586818670 2 478103986161 := by
  have z0 : Upper 7083549724304467820545 0 1 0 := ⟨by decide⟩
  have z1 : Upper 7083549724304467820545 1 7083549724304467820545 0 := roundUp (d := 1) (r := 0) z0 (by decide)
  have z2 : Upper 7083549724304467820545 3 1121536121443522767763062196134739969 98 := roundUp (d := 1) (r := 98) z1 (by decide)
  have z3 : Upper 7083549724304467820545 6 946296102467972335300484499977011202 316 := roundUp (d := 0) (r := 120) z2 (by decide)
  have z4 : Upper 7083549724304467820545 12 673681502635890461361950709025603587 752 := roundUp (d := 0) (r := 120) z3 (by decide)
  have z5 : Upper 7083549724304467820545 24 682872717747345471720243376858865671 1623 := roundUp (d := 0) (r := 119) z4 (by decide)
  have z6 : Upper 7083549724304467820545 49 1052449580032244870636368273762940302 3437 := roundUp (d := 1) (r := 191) z5 (by decide)
  have z7 : Upper 7083549724304467820545 98 833303332477567618873810006778373632 6994 := roundUp (d := 0) (r := 120) z6 (by decide)
  have z8 : Upper 7083549724304467820545 196 1044808634967361125263321102281415188 14107 := roundUp (d := 0) (r := 119) z7 (by decide)
  have z9 : Upper 7083549724304467820545 392 821247436229140148677146396030123692 28334 := roundUp (d := 0) (r := 120) z8 (by decide)
  have z10 : Upper 7083549724304467820545 785 761096689565289023559769175302575113 56860 := roundUp (d := 1) (r := 192) z9 (by decide)
  have z11 : Upper 7083549724304467820545 1570 871585871955971160372445886047953108 113839 := roundUp (d := 0) (r := 119) z10 (by decide)
  have z12 : Upper 7083549724304467820545 3140 1143012236579724355165608950127126290 227797 := roundUp (d := 0) (r := 119) z11 (by decide)
  have z13 : Upper 7083549724304467820545 6281 737163024579261032291460711162542192 455787 := roundUp (d := 1) (r := 193) z12 (by decide)
  have z14 : Upper 7083549724304467820545 12563 1226447215669629894941460265598061448 911765 := roundUp (d := 1) (r := 191) z13 (by decide)
  have z15 : Upper 7083549724304467820545 25126 1131613822153637393038852964760898656 1823650 := roundUp (d := 0) (r := 120) z14 (by decide)
  have z16 : Upper 7083549724304467820545 50253 722533970780343576008080249853036242 3647493 := roundUp (d := 1) (r := 193) z15 (by decide)
  have z17 : Upper 7083549724304467820545 100506 785501570215324962602415853758355166 7295105 := roundUp (d := 0) (r := 119) z16 (by decide)
  have z18 : Upper 7083549724304467820545 201013 696283164476676501828724374302448244 14590402 := roundUp (d := 1) (r := 192) z17 (by decide)
  have z19 : Upper 7083549724304467820545 402027 1094192072400728289231945832539931955 29180995 := roundUp (d := 1) (r := 191) z18 (by decide)
  have z20 : Upper 7083549724304467820545 804055 675536643319200503076030428855745099 58362183 := roundUp (d := 1) (r := 193) z19 (by decide)
  have z21 : Upper 7083549724304467820545 1608110 686638797729347967939839566447819197 116724485 := roundUp (d := 0) (r := 119) z20 (by decide)
  have z22 : Upper 7083549724304467820545 3216220 709393482596335672001812205068278522 233449089 := roundUp (d := 0) (r := 119) z21 (by decide)
  have z23 : Upper 7083549724304467820545 6432440 757190060314660094692006997762918398 466898297 := roundUp (d := 0) (r := 119) z22 (by decide)
  have z24 : Upper 7083549724304467820545 12864880 862661318084502593259903225570329646 933796713 := roundUp (d := 0) (r := 119) z23 (by decide)
  have z25 : Upper 7083549724304467820545 25729760 1119724459730246066776073024610200468 1867593545 := roundUp (d := 0) (r := 119) z24 (by decide)
  have z26 : Upper 7083549724304467820545 51459520 943241392518088143848756465579710985 3735187210 := roundUp (d := 0) (r := 120) z25 (by decide)
  have z27 : Upper 7083549724304467820545 102919041 1004008711124934340895332366797585505 7470374612 := roundUp (d := 1) (r := 192) z26 (by decide)
  have z28 : Upper 7083549724304467820545 205838083 1137540168290884098519392960060503527 14940749416 := roundUp (d := 1) (r := 192) z27 (by decide)
  have z29 : Upper 7083549724304467820545 411676166 973495621953960389471893283162561970 29881498952 := roundUp (d := 0) (r := 120) z28 (by decide)
  have z30 : Upper 7083549724304467820545 823352333 1069448276332658281694683100757439902 59762998096 := roundUp (d := 1) (r := 192) z29 (by decide)
  have z31 : Upper 7083549724304467820545 1646704667 1290658509350220532516984278681970500 119525996384 := roundUp (d := 1) (r := 192) z30 (by decide)
  have z32 : Upper 7083549724304467820545 3293409335 939906129558197227249710055646238459 239051992961 := roundUp (d := 1) (r := 193) z31 (by decide)
  have z33 : Upper 7083549724304467820545 6586818670 1329227995772695947743936785804679090 478103986041 := roundUp (d := 0) (r := 119) z32 (by decide)
  exact finishUpper (t := 120) z33 (by decide)

private def odds : ℕ → ℕ → ℕ
  | 0, _ => 0
  | h+1, n => if Even n then odds h (shortcutStep n) else odds h (shortcutStep n) + 1

private theorem slope_eq (h n : ℕ) : shortcutSlope h n = 3^(odds h n) := by
  induction h generalizing n with
  | zero => rfl
  | succ h ih =>
    by_cases he : Even n <;> simp [shortcutSlope, odds, he, ih, pow_succ, Nat.mul_comm]

private theorem chain {a b p q x y z : ℕ}
    (h₁ : a*z ≤ p*x) (h₂ : b*x ≤ q*y) : (b*a)*z ≤ (p*q)*y := by
  calc
    _ = b*(a*z) := by ring
    _ ≤ b*(p*x) := Nat.mul_le_mul_left _ h₁
    _ = p*(b*x) := by ring
    _ ≤ p*(q*y) := Nat.mul_le_mul_left _ h₂
    _ = _ := by ring

private theorem growth (B h y R : ℕ) (init : y ≤ R) (big : B ≤ R)
    (floor : ∀ i, 0 < i → i ≤ h → B ≤ shortcutStep^[i] y) :
    (2^h*B^(odds h y))*shortcutStep^[h] y ≤ (3*B+1)^(odds h y)*R := by
  induction h generalizing y R with
  | zero => simpa [odds] using init
  | succ h ih =>
    have tail := ih (shortcutStep y) (shortcutStep y) (le_refl _)
      (by simpa using floor 1 (by omega) (by omega)) (by
        intro i pi hi
        simpa only [iterate_succ_apply] using floor (i+1) (by omega) (by omega))
    rw [iterate_succ_apply]
    by_cases he : Even y
    · have even_step : 2*shortcutStep y ≤ 1*R := by simp [shortcutStep,he]; omega
      have hh := chain tail even_step
      simpa only [odds,ite_eq_left he,pow_succ, Nat.mul_one, Nat.one_mul,
        Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm] using hh
    · have doubled : 2*shortcutStep y ≤ 3*R+1 := by simp [shortcutStep,he]; omega
      have odd_step : (2*B)*shortcutStep y ≤ (3*B+1)*R := by
        calc
          _ = B*(2*shortcutStep y) := by ring
          _ ≤ B*(3*R+1) := Nat.mul_le_mul_left _ doubled
          _ = 3*B*R+B := by ring
          _ ≤ 3*B*R+R := Nat.add_le_add_left big _
          _ = _ := by ring
      have hh := chain tail odd_step
      simpa only [odds,ite_eq_right he,pow_succ, Nat.mul_left_comm,
        Nat.mul_assoc, Nat.mul_comm] using hh

private theorem slope_floor (h n : ℕ) :
    shortcutSlope h n*n ≤ 2^h * shortcutStep^[h] n := by
  induction h generalizing n with
  | zero => simp [shortcutSlope]
  | succ h ih =>
    have tail := ih (shortcutStep n)
    rw [shortcutSlope,iterate_succ_apply,pow_succ]
    by_cases he : Even n
    · have e : n = 2*shortcutStep n := by
        simp only [shortcutStep,ite_eq_left he]
        rw [Nat.even_iff] at he
        omega
      simp only [ite_eq_left he,one_mul]
      calc
        _ = 2*(shortcutSlope h (shortcutStep n)*shortcutStep n) := by
          conv_lhs => rhs; rw [e]
          ring
        _ ≤ _ := by simpa only [Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm]
                     using Nat.mul_le_mul_left 2 tail
    · have e : 3*n ≤ 2*shortcutStep n := by simp [shortcutStep,he]; omega
      simp only [ite_eq_right he]
      calc
        _ = shortcutSlope h (shortcutStep n)*(3*n) := by ring
        _ ≤ shortcutSlope h (shortcutStep n)*(2*shortcutStep n) := Nat.mul_le_mul_left _ e
        _ ≤ _ := by simpa only [Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm]
                     using Nat.mul_le_mul_left 2 tail

private theorem lower_ratio {a b x y p q : ℕ} (ha : 0 < a) (hq : 0 < q)
    (lo : a^p ≤ b^q) (cross : b^y < a^x) : p*y < x*q := by
  by_contra! opp
  have v : (b^y)^q < (a^x)^q := Nat.pow_lt_pow_left cross (by omega)
  have w := Nat.pow_le_pow_left lo y
  rw [← pow_mul, ← pow_mul] at v w
  have z := Nat.pow_le_pow_right ha opp
  rw [Nat.mul_comm q y] at w
  omega

private theorem upper_ratio {a b x y p q : ℕ} (ha : 0 < a) (hy : 0 < y)
    (hi : b^q < a^p) (bound : a^x ≤ b^y) : x*q < p*y := by
  by_contra! opp
  have v := Nat.pow_le_pow_left bound q
  have w := Nat.pow_lt_pow_left hi (by exact Nat.ne_of_gt hy)
  rw [← pow_mul, ← pow_mul] at v w
  have z := Nat.pow_le_pow_right ha opp
  rw [Nat.mul_comm q y] at w
  omega

private theorem strip (h o : ℕ) (cross : 3^o < 2^h)
    (bound : 2^(h+71*o) ≤ (3*2^71+1)^o) : 114208327604 ≤ h := by
  have oh : 0 < o := by
    by_contra! ho
    have zo : o=0 := by omega
    subst o
    simp only [Nat.mul_zero, Nat.add_zero, pow_zero] at bound cross
    omega
  have l := lower_ratio (a:=2) (q:=65470613321) (by decide) (by decide) (Nat.le_of_lt leftBound.get) cross
  have u := upper_ratio (a:=2) (by decide) oh rightBound.get bound
  have us : h * 6586818670 + 1 ≤ 10439860591 * o := by omega
  have ls : 103768467013 * o + 1 ≤ h * 65470613321 := by omega
  have det := Nat.add_le_add (Nat.mul_le_mul_right 10439860591 ls)
      (Nat.mul_le_mul_right 103768467013 us)
  omega

/-- A contraction of the physical parity coefficient before the stated horizon
forces a strict ordinary drop, at some clock up to the observed contraction. -/
theorem drop {n h : ℕ} (large : 2^71 ≤ n) (clock : h < 114208327604)
    (cross : shortcutSlope h n < 2^h) : ∃ i ≤ h, shortcutStep^[i] n < n := by
  by_contra! stays
  have g := growth (2^71) h n n (le_refl _) large (fun i _ hi => le_trans large (stays i hi))
  have total := le_trans (Nat.mul_le_mul_left _ (stays h (by omega))) g
  have bnd := Nat.le_of_mul_le_mul_right total (by omega)
  rw [← pow_mul, ← pow_add] at bnd
  rw [slope_eq] at cross
  have := strip h (odds h n) cross bnd
  omega

/-- The first contracting parity coefficient gives the exact first strict drop. -/
theorem first {n h : ℕ} (large : 2^71 ≤ n) (clock : h < 114208327604)
    (cross : shortcutSlope h n < 2^h) (prior : ∀ j < h, 2^j ≤ shortcutSlope j n) :
    shortcutStep^[h] n < n ∧ ∀ j < h, n ≤ shortcutStep^[j] n := by
  have before : ∀ j < h, n ≤ shortcutStep^[j] n := by
    intro j hj
    by_contra! small
    have gap := Nat.mul_lt_mul_of_pos_left small (Nat.two_pow_pos j)
    have lo := le_trans (Nat.mul_le_mul_right n (prior j hj)) (slope_floor j n)
    omega
  obtain ⟨i,hi,small⟩ := drop large clock cross
  have eq : i=h := by
    by_contra ne
    exact (Nat.not_lt_of_ge (before i (by omega))) small
  exact ⟨eq ▸ small,before⟩

/-- A first smaller inverse start through the same horizon has a contracting
inverse multiplier. Intermediate physical points stay above the target. -/
theorem predecessor {n y h : ℕ} (large : 2^71 ≤ n) (clock : h < 114208327604)
    (small : y < n) (hit : shortcutStep^[h] y = n)
    (inside : ∀ i, 0 < i → i ≤ h → n ≤ shortcutStep^[i] y) :
    2^h ≤ shortcutSlope h y := by
  by_contra! cross
  have g := growth (2^71) h y n (Nat.le_of_lt small) large
    (fun i pi hi => le_trans large (inside i pi hi))
  rw [hit] at g
  have bnd := Nat.le_of_mul_le_mul_right g (by omega)
  rw [← pow_mul, ← pow_add] at bnd
  rw [slope_eq] at cross
  have := strip h (odds h y) cross bnd
  omega

#print axioms drop
#print axioms first
#print axioms predecessor
end CollatzConjecture.Row314FirstDropHorizon
