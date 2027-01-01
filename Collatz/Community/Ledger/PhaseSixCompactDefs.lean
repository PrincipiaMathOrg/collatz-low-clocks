import Collatz.Community.Ledger.TowerJumpIsCollatz

/-!
# Phase-six compact certificate (note `n-58bacb8fcf`), checked in the kernel

Part `lean-56fafdd2b4a0`. `replay k x c = (T^k x, c * 3^(odd steps))` for the shortcut map `T`.
An equality of two replays is an affine contact: it persists on every lift (`direct_contact`,
`terminal_contact`). The certificate: for every row `r < 11` and every exponent address
`E ≡ -2 - 5 r (mod 8)` a listed pair `(K, w)` passes the direct test at clock `K ≤ 23` and the
terminal test at `z = 3 w 3^E mod 2^17` (`phaseSix_cover`, `phaseSix_orbit_contact`).
-/

namespace CollatzConjecture.PhaseSixCompactCert

open Function TowerJumpIsCollatz

/-- `k` shortcut steps from `x`, multiplying `c` by 3 at each odd step. -/
def replay : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, x, c => (x, c)
  | k + 1, x, c =>
    cond (Nat.beq (x % 2) 1) (replay k ((3 * x + 1) / 2) (3 * c)) (replay k (x / 2) c)

/-- Equality of two replay results, as a Boolean. -/
def same (a b : ℕ × ℕ) : Bool := Nat.beq a.1 b.1 && Nat.beq a.2 b.2

/-- The terminal contact test at row `r` and residue `z` modulo `2^17`. -/
def terminal (r z : ℕ) : Bool :=
  same (replay (r + 21) (16 * (2 ^ r * (131072 + z)) - 17) 1)
    (replay (r + 17) (27 * (2 ^ r * (131072 + z)) - 17) 27)

/-- The direct test of a pair `(K, w)`: `17 ≤ K ≤ 23`, `w` odd, `w < 2^K`, and the Mersenne
contact at clock `K`. -/
def dtest (p : ℕ × ℕ) : Bool :=
  decide (17 ≤ p.1) && decide (p.1 ≤ 23) && decide (p.2 % 2 = 1) && decide (p.2 < 2 ^ p.1) &&
    same (replay p.1 (243 * p.2 - 1) 243) (replay p.1 (p.2 - 1) 1)

/-- Some listed pair gives the terminal contact at `z = 3 * w * ratio mod 2^17`. -/
def covers (r : ℕ) (l : List (ℕ × ℕ)) (ratio : ℕ) : Bool :=
  l.any fun p => terminal r (3 * p.2 * ratio % 131072)

/-- `covers` at the `n` ratios `ratio * 3^(8 i) mod 2^17`, `i < n`. -/
def coverRange (r : ℕ) (l : List (ℕ × ℕ)) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, ratio => covers r l ratio && coverRange r l n (ratio * 6561 % 131072)

theorem replay_succ_even (k c : ℕ) {x : ℕ} (h : x % 2 = 0) :
    replay (k + 1) x c = replay k (x / 2) c := by
  rw [replay, h]; rfl

theorem replay_succ_odd (k c : ℕ) {x : ℕ} (h : x % 2 = 1) :
    replay (k + 1) x c = replay k ((3 * x + 1) / 2) (3 * c) := by
  rw [replay, h]; rfl

/-- `replay` computes the shortcut iterate and a power of 3, and the iterate is affine with that
slope on the lifts `x + 2^k t`. -/
theorem replay_affine (k : ℕ) : ∀ x c : ℕ, ∃ q, replay k x c = (shortcutStep^[k] x, c * 3 ^ q) ∧
    ∀ t, shortcutStep^[k] (x + 2 ^ k * t) = shortcutStep^[k] x + 3 ^ q * t := by
  induction k with
  | zero =>
    intro x c
    refine ⟨0, ?_, ?_⟩
    · simp [replay]
    · intro t; simp
  | succ k ih =>
    intro x c
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · obtain ⟨q, h1, h2⟩ := ih (x / 2) c
      refine ⟨q, ?_, ?_⟩
      · rw [replay_succ_even k c h, h1, iterate_succ_apply, ss_even x h]
      · intro t
        have e1 : x + 2 ^ (k + 1) * t = x + 2 * (2 ^ k * t) := by rw [pow_succ]; ring
        have hs : shortcutStep (x + 2 * (2 ^ k * t)) = x / 2 + 2 ^ k * t := by
          rw [ss_even _ (by omega)]; omega
        rw [e1, iterate_succ_apply, hs, h2 t, iterate_succ_apply, ss_even x h]
    · obtain ⟨q, h1, h2⟩ := ih ((3 * x + 1) / 2) (3 * c)
      refine ⟨q + 1, ?_, ?_⟩
      · have e : 3 * c * 3 ^ q = c * 3 ^ (q + 1) := by ring
        rw [replay_succ_odd k c h, h1, iterate_succ_apply, ss_odd x h, e]
      · intro t
        have e1 : x + 2 ^ (k + 1) * t = x + 2 * (2 ^ k * t) := by rw [pow_succ]; ring
        have e3 : 2 ^ k * (3 * t) = 3 * (2 ^ k * t) := by ring
        have hs : shortcutStep (x + 2 * (2 ^ k * t)) = (3 * x + 1) / 2 + 2 ^ k * (3 * t) := by
          rw [ss_odd _ (by omega), e3]; omega
        rw [e1, iterate_succ_apply, hs, h2 (3 * t), iterate_succ_apply, ss_odd x h]
        ring

theorem same_eq {a b : ℕ × ℕ} (h : same a b = true) : a = b := by
  unfold same at h
  rw [Bool.and_eq_true] at h
  exact Prod.ext (Nat.eq_of_beq_eq_true h.1) (Nat.eq_of_beq_eq_true h.2)

/-- **Direct contact persists on every lift.** -/
theorem direct_contact (K b : ℕ) (hb : 0 < b)
    (h : same (replay K (243 * b - 1) 243) (replay K (b - 1) 1) = true) (t : ℕ) :
    shortcutStep^[K] (243 * (b + 2 ^ K * t) - 1) = shortcutStep^[K] (b + 2 ^ K * t - 1) := by
  obtain ⟨q1, a1, l1⟩ := replay_affine K (243 * b - 1) 243
  obtain ⟨q2, a2, l2⟩ := replay_affine K (b - 1) 1
  have hh := same_eq h
  rw [a1, a2] at hh
  obtain ⟨he, hs⟩ := Prod.mk.inj hh
  have e0 : 2 ^ K * (243 * t) = 243 * (2 ^ K * t) := by ring
  have x1 : 243 * (b + 2 ^ K * t) - 1 = (243 * b - 1) + 2 ^ K * (243 * t) := by
    rw [e0]; omega
  have x2 : b + 2 ^ K * t - 1 = (b - 1) + 2 ^ K * t := by omega
  have hsl : 3 ^ q1 * (243 * t) = 3 ^ q2 * t := by
    rw [one_mul] at hs; rw [← hs]; ring
  rw [x1, x2, l1, l2, he, hsl]

/-- **Terminal contact persists on every lift.** -/
theorem terminal_contact (r z : ℕ) (h : terminal r z = true) (t : ℕ) :
    shortcutStep^[r + 21] (16 * (2 ^ r * (131072 + z + 131072 * t)) - 17) =
      shortcutStep^[r + 17] (27 * (2 ^ r * (131072 + z + 131072 * t)) - 17) := by
  unfold terminal at h
  obtain ⟨q1, a1, l1⟩ := replay_affine (r + 21) (16 * (2 ^ r * (131072 + z)) - 17) 1
  obtain ⟨q2, a2, l2⟩ := replay_affine (r + 17) (27 * (2 ^ r * (131072 + z)) - 17) 27
  have hh := same_eq h
  rw [a1, a2] at hh
  obtain ⟨he, hs⟩ := Prod.mk.inj hh
  have hv : 131072 ≤ 2 ^ r * (131072 + z) :=
    Nat.le_trans (Nat.le_add_right 131072 z) (Nat.le_mul_of_pos_left _ (by positivity))
  have e1 : 16 * (2 ^ r * (131072 + z + 131072 * t)) =
      16 * (2 ^ r * (131072 + z)) + 2 ^ (r + 21) * t := by rw [pow_add]; ring
  have e2 : 27 * (2 ^ r * (131072 + z + 131072 * t)) =
      27 * (2 ^ r * (131072 + z)) + 2 ^ (r + 17) * (27 * t) := by rw [pow_add]; ring
  have x1 : 16 * (2 ^ r * (131072 + z + 131072 * t)) - 17 =
      (16 * (2 ^ r * (131072 + z)) - 17) + 2 ^ (r + 21) * t := by rw [e1]; omega
  have x2 : 27 * (2 ^ r * (131072 + z + 131072 * t)) - 17 =
      (27 * (2 ^ r * (131072 + z)) - 17) + 2 ^ (r + 17) * (27 * t) := by rw [e2]; omega
  have hsl : 3 ^ q1 * t = 3 ^ q2 * (27 * t) := by
    rw [one_mul] at hs; rw [hs]; ring
  rw [x1, x2, l1, l2, he, hsl]

theorem coverRange_spec (r : ℕ) (l : List (ℕ × ℕ)) : ∀ n E : ℕ,
    coverRange r l n (3 ^ E % 131072) = true →
      ∀ i, i < n → covers r l (3 ^ (E + 8 * i) % 131072) = true := by
  intro n
  induction n with
  | zero => intro E _ i hi; omega
  | succ n ih =>
    intro E h i hi
    rw [coverRange, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have hr : 3 ^ E % 131072 * 6561 % 131072 = 3 ^ (E + 8) % 131072 := by
      have e8 : (3 : ℕ) ^ (E + 8) = 3 ^ E * 6561 := by rw [pow_add]; norm_num
      rw [e8, Nat.mod_mul_mod]
    rw [hr] at h2
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0; simpa using h1
    · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
      have hm := ih (E + 8) h2 m (by omega)
      have e : E + 8 * (m + 1) = E + 8 + 8 * m := by ring
      rw [e]; exact hm

/-- The certificate rows: pairs `(K, w)` of note `n-58bacb8fcf`, in greedy order (only the entries the cover uses). -/
def ps : ℕ → List (ℕ × ℕ)
  | 0 => [(22, 2490661), (23, 5223589), (23, 4103855), (22, 3578383), (22, 538543), (23, 7137935), (22, 3409519), (23, 1056111), (23, 4637647), (23, 5073903), (23, 3835407), (23, 1167535), (20, 54383), (23, 2602895), (23, 1200335), (22, 4092197), (21, 852847), (23, 237551), (22, 1514959), (23, 1445359), (22, 1863791), (23, 1119565), (23, 3186233), (23, 5198965), (23, 847375), (23, 1732941), (20, 435055), (21, 647993), (22, 1726795), (23, 2941221), (23, 1031533), (23, 67503), (20, 461369), (22, 1923599), (22, 3619439), (23, 2871661), (23, 1939783), (23, 5326157), (23, 730063), (21, 1616751), (23, 6103567), (23, 6897657), (20, 237039), (22, 358315), (23, 1914021), (23, 7556907), (23, 7057407), (23, 202553), (21, 436751), (22, 4044109), (22, 2258037), (23, 2586543), (23, 101503), (23, 3442797), (23, 5907001), (23, 6401471), (23, 3698687), (23, 5985135), (20, 703487), (23, 3151807), (19, 225383), (19, 297215), (21, 983405), (21, 261119), (22, 2762751), (20, 103039), (20, 1042707), (21, 615807), (22, 1808639), (22, 1913087), (22, 3400703), (22, 523391), (23, 1852271), (23, 6055929), (23, 2746361), (23, 6547983), (18, 205055), (21, 1451391), (21, 1680703), (22, 971879), (22, 2157031), (22, 1075727), (23, 1356619), (23, 6863487), (23, 6518999), (23, 5516331), (23, 6841199), (18, 187723), (18, 189779), (19, 478539), (20, 162419), (21, 1240855), (22, 2317395), (22, 1839215), (22, 634815), (22, 3484527), (22, 3966969), (22, 2744521), (23, 1095083), (23, 6824151), (23, 1105263), (23, 4777215), (18, 139927), (18, 18687), (18, 195127), (19, 47319), (19, 452409), (20, 399575), (20, 707385), (20, 159615), (21, 1923641), (21, 712919), (21, 151207), (21, 598381), (21, 166015), (21, 650751), (21, 783595), (22, 3890327), (22, 3854551), (22, 2199767), (22, 3866839), (23, 5433619), (23, 7666815)]
  | 1 => [(22, 3158993), (23, 8239083), (23, 7357689), (23, 7616715), (22, 3471595), (23, 217849), (22, 489083), (22, 2490661), (23, 6338299), (23, 7230875), (18, 142137), (23, 2479995), (20, 323235), (23, 8375035), (22, 966621), (21, 1633693), (18, 141819)]
  | 2 => [(22, 2490661), (23, 1914021), (22, 1244573), (23, 780509), (23, 3507293), (23, 414889), (23, 1028093), (23, 2586543), (23, 5628701), (22, 2694877), (23, 1317789), (23, 4406249), (23, 4627261), (22, 2124783), (23, 1073789), (22, 4092197), (23, 5524381), (20, 1023487), (23, 2497791), (22, 966621)]
  | 3 => [(17, 45139), (23, 5742067), (21, 1679507), (23, 6743603), (23, 924467), (23, 5276499), (23, 4239603), (22, 3704723), (20, 645715), (23, 6495987), (23, 2804371), (21, 503235), (20, 202995), (17, 53051), (21, 1878003)]
  | 4 => [(22, 2258037), (23, 1412565), (20, 885267), (23, 998003), (23, 4281907), (23, 5276499), (22, 460787), (23, 714451), (22, 994963), (23, 5688051), (21, 171059), (23, 3494227), (23, 6633363), (18, 218355), (22, 2644563), (23, 563251), (23, 4981939), (23, 2238963), (19, 150803), (18, 135411), (20, 401971), (23, 7743859), (23, 318099), (23, 5676371), (23, 712653), (21, 1679507), (21, 1730579), (23, 3688531), (23, 4494669), (20, 132179), (23, 1395923), (21, 1049747), (20, 956403), (23, 5213171), (23, 6654483), (23, 1732339), (23, 1732941), (23, 3187507), (17, 68851), (23, 55475), (22, 1409075), (18, 189779), (22, 1364467), (23, 6232275), (20, 828531), (23, 3907923), (21, 659539), (22, 3225619), (23, 5925043), (23, 3093747), (23, 4085011), (22, 2197779), (22, 3500083), (22, 673523), (23, 1050995), (23, 5892083), (23, 5973907), (23, 6900691), (18, 141459), (21, 1763571), (22, 1492307), (23, 1948211), (19, 287795), (23, 1305619), (23, 5048915), (22, 2092179), (23, 5742067), (22, 2077523), (23, 924467), (23, 204019), (22, 448595), (23, 2871661), (22, 2048755), (23, 6874963), (19, 405235), (21, 112211), (22, 493203), (22, 803891), (23, 6919507), (22, 437299), (23, 6342131), (23, 5488723), (23, 3865683), (17, 38131), (20, 162419), (21, 432275), (22, 350573), (23, 4592787), (20, 202995), (21, 2023475), (22, 3896883), (23, 6516019), (17, 52467), (18, 80443), (20, 940403), (20, 810043), (21, 1966899), (21, 1737043), (22, 4044109), (23, 1338451), (23, 7251187), (17, 41623), (20, 91283), (21, 1587699), (22, 2104179), (22, 1517299), (23, 7001587), (23, 8280123), (17, 18815), (21, 574195), (21, 279891), (21, 1878003), (22, 3492409), (23, 587827), (23, 2949651), (17, 85235), (18, 63455), (18, 238323), (18, 22259), (19, 19511), (20, 869015), (20, 915187), (22, 4111635), (22, 751635), (17, 47163), (18, 142137), (18, 156603), (18, 34963), (18, 166387), (19, 394043), (20, 317587), (20, 159615)]
  | 5 => [(17, 80579), (23, 6215555), (23, 7919875), (23, 4210499), (23, 2110115), (21, 276931), (23, 2231427), (23, 7409731), (23, 5629379), (21, 837175), (21, 1845719), (22, 635543), (23, 2458307), (22, 1881431), (23, 6647095), (21, 250295), (23, 4840259), (23, 3731907), (23, 2089751), (22, 3890327), (20, 399575), (23, 5880151), (22, 2947747), (23, 670979), (23, 7790551), (20, 299191), (22, 3752503), (20, 714739), (23, 6555371), (21, 359363), (22, 3500343), (23, 6606039), (20, 783799), (17, 51671)]
  | 6 => [(17, 47671), (21, 1418007), (23, 8373431), (23, 7461015), (22, 3020695), (23, 4704727), (17, 9719)]
  | 7 => [(19, 225383), (23, 1939783), (22, 2962663), (22, 327559), (22, 3158993), (22, 1816935), (23, 2602895), (18, 156603)]
  | 8 => [(17, 45139), (19, 150803), (21, 794355), (23, 7801395), (23, 7417875), (23, 5276499), (22, 2486259), (23, 1453363), (23, 1445359), (21, 2023475), (17, 37107), (18, 142137)]
  | 9 => [(17, 47671), (22, 2042103), (23, 4794231), (20, 456631), (23, 1553943), (22, 1125591), (17, 41623), (19, 463703)]
  | 10 => [(22, 2490661), (23, 5223589), (22, 350573), (23, 2504381), (23, 3442797), (23, 712653), (22, 262589), (23, 789837), (22, 4044109), (20, 564083), (23, 1415101), (19, 362483), (22, 2368157), (22, 975645), (22, 2486259), (22, 2508989), (21, 983405), (18, 169149)]
  | _ => []

/-- Every listed pair passes the direct test. -/
theorem direct_ok : ∀ r, r < 11 → (ps r).all dtest = true := by decide +kernel

theorem cover0_0 : coverRange 0 (ps 0) 512 (3 ^ (6 + 4096 * 0) % 131072) = true := by decide +kernel

theorem cover0_1 : coverRange 0 (ps 0) 512 (3 ^ (6 + 4096 * 1) % 131072) = true := by decide +kernel

theorem cover0_2 : coverRange 0 (ps 0) 512 (3 ^ (6 + 4096 * 2) % 131072) = true := by decide +kernel

theorem cover0_3 : coverRange 0 (ps 0) 512 (3 ^ (6 + 4096 * 3) % 131072) = true := by decide +kernel

theorem cover0_4 : coverRange 0 (ps 0) 512 (3 ^ (6 + 4096 * 4) % 131072) = true := by decide +kernel

theorem cover0_5 : coverRange 0 (ps 0) 512 (3 ^ (6 + 4096 * 5) % 131072) = true := by decide +kernel

theorem cover0_6 : coverRange 0 (ps 0) 512 (3 ^ (6 + 4096 * 6) % 131072) = true := by decide +kernel

theorem cover0_7 : coverRange 0 (ps 0) 512 (3 ^ (6 + 4096 * 7) % 131072) = true := by decide +kernel

theorem cover0 : ∀ c, c < 8 → coverRange 0 (ps 0) 512 (3 ^ (6 + 4096 * c) % 131072) = true := by
  intro c hc
  interval_cases c
  · exact cover0_0
  · exact cover0_1
  · exact cover0_2
  · exact cover0_3
  · exact cover0_4
  · exact cover0_5
  · exact cover0_6
  · exact cover0_7

theorem cover1 : coverRange 1 (ps 1) 4096 (3 ^ 1 % 131072) = true := by decide +kernel

theorem cover2 : coverRange 2 (ps 2) 4096 (3 ^ 4 % 131072) = true := by decide +kernel

theorem cover3 : coverRange 3 (ps 3) 4096 (3 ^ 7 % 131072) = true := by decide +kernel

end CollatzConjecture.PhaseSixCompactCert
