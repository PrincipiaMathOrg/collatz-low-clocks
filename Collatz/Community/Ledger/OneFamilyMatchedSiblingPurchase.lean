import Collatz.Community.Ledger.OneFamilyMatchedSiblingCensus
import Collatz.Community.Ledger.TriplingFullHorizonResidual
import Mathlib.Order.InitialSeg
import Mathlib.Tactic.Ring

namespace CollatzConjecture.OneFamilyMatchedSiblingPurchase
open OneFamilyMatchedSiblingCensus (issuer rivals owners)
open TriplingOneFamilySparseRequests (source parent drops Q)
open TriplingMersenneSupport (paperRequests S)
open OneFamilyChainEndToEnd (V label_iterate)

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def buyer (w : ℕ) := 281887914045916190550869642728079000950778938 + 451590090270245118616098295021129320496103424 * w
def donor (w : ℕ) := 1763788799338585020260101056994367909658490 + 2825625021231725905647488511689786407256064 * w
private abbrev issuerN (w : ℕ) := 206460874545348772376125226607479737024495 + 330754460647152186486400118423678701535232 * w
private abbrev Live (n : ℕ) := drops n n.size n = false
private def donorRay : TriplingOneFamilySparseRequests.RequestRay := ⟨1990639, 995328, 17005978, 8503056⟩

private theorem affine (h a s w : ℕ) (dvd : 2^h ∣ s) :
    shortcutStep^[h] (a+s*w) =
      shortcutStep^[h] a + (shortcutSlope h a*(s/2^h))*w := by
  obtain ⟨r,rfl⟩ := dvd
  rw [Nat.mul_assoc,shortcutIterate_add_pow,Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide) : 0 < 2^h)]
  simp only [Nat.mul_assoc]

private theorem same (h k a b s d w : ℕ) (hs : 2^h ∣ s) (hd : 2^k ∣ d)
    (check : (shortcutStep^[h] a, shortcutSlope h a*(s/2^h)) =
      (shortcutStep^[k] b, shortcutSlope k b*(d/2^k))) :
    shortcutStep^[h] (a+s*w) = shortcutStep^[k] (b+d*w) := by
  rw [affine _ _ _ _ hs, affine _ _ _ _ hd]
  exact congrArg (fun p : ℕ × ℕ => p.1+p.2*w) check

theorem both_ports (w : ℕ) :
    shortcutStep^[142] (buyer w) = shortcutStep^[122] (donor w) ∧
    shortcutStep^[39] (9*buyer w-1) = shortcutStep^[19] (9*donor w-1) := by
  have a : 9*buyer w-1 = 2536991226413245714957826784552711008557010441+4064310812432206067544884655190163884464930816*w := by unfold buyer; omega
  have b : 9*donor w-1 = 15874099194047265182340909512949311186926409+25430625191085533150827396605208077665304576*w := by unfold donor; omega
  rw [a,b]
  constructor
  · exact same 142 122 281887914045916190550869642728079000950778938 1763788799338585020260101056994367909658490 451590090270245118616098295021129320496103424 2825625021231725905647488511689786407256064 w (by decide) (by decide) (by decide +kernel)
  · exact same 39 19 2536991226413245714957826784552711008557010441 15874099194047265182340909512949311186926409 4064310812432206067544884655190163884464930816 25430625191085533150827396605208077665304576 w (by decide) (by decide) (by decide +kernel)

private theorem drop_at (n : ℕ) : ∀ h x : ℕ, 0 < shortcutStep^[h] x →
    shortcutStep^[h] x < n → drops n h x = true
  | 0,x,p,lt => decide_eq_true ⟨p,lt⟩
  | h+1,x,p,lt => by
      change (_ || drops n h (shortcutStep x)) = true
      apply Bool.or_eq_true_iff.mpr
      right
      exact drop_at n h _ p lt

private theorem pos_iter (i x : ℕ) (hx : 0 < x) : 0 < shortcutStep^[i] x := by
  induction i with
  | zero => exact hx
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    generalize shortcutStep^[i] x = y at *
    simp only [shortcutStep,Nat.even_iff]
    split <;> omega

private theorem stays {n : ℕ} (hn : 0 < n) (live : Live n) (i : ℕ) (hi : i ≤ n.size) :
    n ≤ shortcutStep^[i] n := by
  by_contra! lt
  have d := TriplingOneFamilySparseRequests.drops_mono n n.size i n hi
    (drop_at n i n (pos_iter i n hn) lt)
  exact Bool.noConfusion (d.symm.trans live)

private theorem blocked (x dx h k : ℕ) (hp : 0 < x) (dvd : 2^h ∣ dx)
    (ok : h ≤ x.size ∧ shortcutStep^[h] x < x ∧ shortcutSlope h x*(dx/2^h) ≤ dx) :
    ¬ Live (x+dx*k) := by
  intro live
  have below := stays (Nat.lt_of_lt_of_le hp (Nat.le_add_right x (dx*k))) live h
    (ok.1.trans (Nat.size_le_size (Nat.le_add_right x (dx*k))))
  rw [affine h x dx k dvd] at below
  exact (Nat.not_lt_of_ge below) (Nat.add_lt_add_of_lt_of_le ok.2.1 (Nat.mul_le_mul_right k ok.2.2))

private theorem residue (t m a q v : ℕ) (e : t+m*a = v+m*q) (small : v < m) :
    t = v+m*(t/m) := by
  have h := congrArg (fun n : ℕ => n % m) e
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small] at h
  rw [←h, Nat.mod_add_div]

private theorem blocked0 (t w : ℕ) (e : 154+144*t = 281887914045916190550869642728079000950778938+451590090270245118616098295021129320496103424*w) :
    ¬ Live (615+576*t) := by
  have lift := congrArg (fun x : ℕ => 57*x) e
  have lhs : 57*(154+144*t) = 8778+16*(t+64*(8*t)) := by ring
  have rhs : 57*(281887914045916190550869642728079000950778938+451590090270245118616098295021129320496103424*w) = 8778+16*(42+64*(15691026465446506700585517222168460013861709+25137339009183566172966409000199581316677632*w)) := by ring
  have eq : t+64*(8*t) = 42+64*(15691026465446506700585517222168460013861709+25137339009183566172966409000199581316677632*w) :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 16) (Nat.add_left_cancel (lhs.symm.trans (lift.trans rhs)))
  have res := residue _ _ _ _ _ eq (by decide)
  have aff : 615+576*t = 24807+36864*(t/64) :=
    (congrArg (fun y : ℕ => 615+576*y) res).trans (by ring)
  rw [aff]
  exact blocked 24807 36864 12 (t/64) (by decide) (by decide) (by decide +kernel)

private theorem blocked4 (t w : ℕ) (e : 55018+34992*t = 281887914045916190550869642728079000950778938+451590090270245118616098295021129320496103424*w) :
    ¬ Live (21735+13824*t) := by
  have lift := congrArg (fun x : ℕ => 3*x) e
  have lhs : 3*(55018+34992*t) = 165054+16*(t+16*(410*t)) := by ring
  have rhs : 3*(281887914045916190550869642728079000950778938+451590090270245118616098295021129320496103424*w) = 165054+16*(15+16*(3303373992725580358018003625719675792391295+5292071370354434983782401894778859224563712*w)) := by ring
  have eq : t+16*(410*t) = 15+16*(3303373992725580358018003625719675792391295+5292071370354434983782401894778859224563712*w) :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 16) (Nat.add_left_cancel (lhs.symm.trans (lift.trans rhs)))
  have res := residue _ _ _ _ _ eq (by decide)
  have aff : 21735+13824*t = 229095+221184*(t/16) :=
    (congrArg (fun y : ℕ => 21735+13824*y) res).trans (by ring)
  rw [aff]
  exact blocked 229095 221184 13 (t/16) (by decide) (by decide) (by decide +kernel)

private theorem blocked122 (t w : ℕ) (e : 316810+314928*t = 281887914045916190550869642728079000950778938+451590090270245118616098295021129320496103424*w) :
    ¬ Live (83439+82944*t) := by
  have lift := congrArg (fun x : ℕ => 6541543954635*x) e
  have lhs : 6541543954635*(316810+314928*t) = 2072426540267914350+16*(t+17592186044416*(7319*t)) := by ring
  have rhs : 6541543954635*(281887914045916190550869642728079000950778938+451590090270245118616098295021129320496103424*w) = 2072426540267914350+16*(7804750941145+17592186044416*(6551140714392053468301604446217138920737660+10495058777523510290673258890544158909399040*w)) := by ring
  have eq : t+17592186044416*(7319*t) = 7804750941145+17592186044416*(6551140714392053468301604446217138920737660+10495058777523510290673258890544158909399040*w) :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 16) (Nat.add_left_cancel (lhs.symm.trans (lift.trans rhs)))
  have res := residue _ _ _ _ _ eq (by decide)
  have aff : 83439+82944*t = 647357262062414319+1459166279268040704*(t/17592186044416) :=
    (congrArg (fun y : ℕ => 83439+82944*y) res).trans (by ring)
  rw [aff]
  exact blocked 647357262062414319 1459166279268040704 54 (t/17592186044416) (by decide) (by decide) (by decide +kernel)

private theorem blocked124 (t w : ℕ) (e : 526762+314928*t = 281887914045916190550869642728079000950778938+451590090270245118616098295021129320496103424*w) :
    ¬ Live (138735+82944*t) := by
  have lift := congrArg (fun x : ℕ => 6541543954635*x) e
  have lhs : 6541543954635*(526762+314928*t) = 3445836776631441870+16*(t+17592186044416*(7319*t)) := by ring
  have rhs : 6541543954635*(281887914045916190550869642728079000950778938+451590090270245118616098295021129320496103424*w) = 3445836776631441870+16*(1940688926339+17592186044416*(6551140714392053468301604446217138920732781+10495058777523510290673258890544158909399040*w)) := by ring
  have eq : t+17592186044416*(7319*t) = 1940688926339+17592186044416*(6551140714392053468301604446217138920732781+10495058777523510290673258890544158909399040*w) :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 16) (Nat.add_left_cancel (lhs.symm.trans (lift.trans rhs)))
  have res := residue _ _ _ _ _ eq (by decide)
  have aff : 138735+82944*t = 160968502306400751+1459166279268040704*(t/17592186044416) :=
    (congrArg (fun y : ℕ => 138735+82944*y) res).trans (by ring)
  rw [aff]
  exact blocked 160968502306400751 1459166279268040704 54 (t/17592186044416) (by decide) (by decide) (by decide +kernel)

private theorem blocked126 (t w : ℕ) (e : 421786+314928*t = 281887914045916190550869642728079000950778938+451590090270245118616098295021129320496103424*w) :
    ¬ Live (111087+82944*t) := by
  have lift := congrArg (fun x : ℕ => 6541543954635*x) e
  have lhs : 6541543954635*(421786+314928*t) = 2759131658449678110+16*(t+17592186044416*(7319*t)) := by ring
  have rhs : 6541543954635*(281887914045916190550869642728079000950778938+451590090270245118616098295021129320496103424*w) = 2759131658449678110+16*(13668812955950+17592186044416*(6551140714392053468301604446217138920735220+10495058777523510290673258890544158909399040*w)) := by ring
  have eq : t+17592186044416*(7319*t) = 13668812955950+17592186044416*(6551140714392053468301604446217138920735220+10495058777523510290673258890544158909399040*w) :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 16) (Nat.add_left_cancel (lhs.symm.trans (lift.trans rhs)))
  have res := residue _ _ _ _ _ eq (by decide)
  have aff : 111087+82944*t = 1133746021818427887+1459166279268040704*(t/17592186044416) :=
    (congrArg (fun y : ℕ => 111087+82944*y) res).trans (by ring)
  rw [aff]
  exact blocked 1133746021818427887 1459166279268040704 54 (t/17592186044416) (by decide) (by decide) (by decide +kernel)

private theorem blocked128 (t w : ℕ) (e : 386794+314928*t = 281887914045916190550869642728079000950778938+451590090270245118616098295021129320496103424*w) :
    ¬ Live (101871+82944*t) := by
  have lift := congrArg (fun x : ℕ => 6541543954635*x) e
  have lhs : 6541543954635*(386794+314928*t) = 2530229952389090190+16*(t+17592186044416*(7319*t)) := by ring
  have rhs : 6541543954635*(281887914045916190550869642728079000950778938+451590090270245118616098295021129320496103424*w) = 2530229952389090190+16*(17578187632487+17592186044416*(6551140714392053468301604446217138920736033+10495058777523510290673258890544158909399040*w)) := by ring
  have eq : t+17592186044416*(7319*t) = 17578187632487+17592186044416*(6551140714392053468301604446217138920736033+10495058777523510290673258890544158909399040*w) :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 16) (Nat.add_left_cancel (lhs.symm.trans (lift.trans rhs)))
  have res := residue _ _ _ _ _ eq (by decide)
  have aff : 101871+82944*t = 1458005194989103599+1459166279268040704*(t/17592186044416) :=
    (congrArg (fun y : ℕ => 101871+82944*y) res).trans (by ring)
  rw [aff]
  exact blocked 1458005194989103599 1459166279268040704 54 (t/17592186044416) (by decide) (by decide) (by decide +kernel)

private theorem blocked130 (t w : ℕ) (e : 596746+314928*t = 281887914045916190550869642728079000950778938+451590090270245118616098295021129320496103424*w) :
    ¬ Live (157167+82944*t) := by
  have lift := congrArg (fun x : ℕ => 6541543954635*x) e
  have lhs : 6541543954635*(596746+314928*t) = 3903640188752617710+16*(t+17592186044416*(7319*t)) := by ring
  have rhs : 6541543954635*(281887914045916190550869642728079000950778938+451590090270245118616098295021129320496103424*w) = 3903640188752617710+16*(11714125617681+17592186044416*(6551140714392053468301604446217138920731154+10495058777523510290673258890544158909399040*w)) := by ring
  have eq : t+17592186044416*(7319*t) = 11714125617681+17592186044416*(6551140714392053468301604446217138920731154+10495058777523510290673258890544158909399040*w) :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 16) (Nat.add_left_cancel (lhs.symm.trans (lift.trans rhs)))
  have res := residue _ _ _ _ _ eq (by decide)
  have aff : 157167+82944*t = 971616435233090031+1459166279268040704*(t/17592186044416) :=
    (congrArg (fun y : ℕ => 157167+82944*y) res).trans (by ring)
  rw [aff]
  exact blocked 971616435233090031 1459166279268040704 54 (t/17592186044416) (by decide) (by decide) (by decide +kernel)

private theorem blocked132 (t w : ℕ) (e : 351802+314928*t = 281887914045916190550869642728079000950778938+451590090270245118616098295021129320496103424*w) :
    ¬ Live (92655+82944*t) := by
  have lift := congrArg (fun x : ℕ => 6541543954635*x) e
  have lhs : 6541543954635*(351802+314928*t) = 2301328246328502270+16*(t+17592186044416*(7319*t)) := by ring
  have rhs : 6541543954635*(281887914045916190550869642728079000950778938+451590090270245118616098295021129320496103424*w) = 2301328246328502270+16*(3895376264608+17592186044416*(6551140714392053468301604446217138920736847+10495058777523510290673258890544158909399040*w)) := by ring
  have eq : t+17592186044416*(7319*t) = 3895376264608+17592186044416*(6551140714392053468301604446217138920736847+10495058777523510290673258890544158909399040*w) :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 16) (Nat.add_left_cancel (lhs.symm.trans (lift.trans rhs)))
  have res := residue _ _ _ _ _ eq (by decide)
  have aff : 92655+82944*t = 323098088891738607+1459166279268040704*(t/17592186044416) :=
    (congrArg (fun y : ℕ => 92655+82944*y) res).trans (by ring)
  rw [aff]
  exact blocked 323098088891738607 1459166279268040704 54 (t/17592186044416) (by decide) (by decide) (by decide +kernel)

private theorem blocked134 (t w : ℕ) (e : 561754+314928*t = 281887914045916190550869642728079000950778938+451590090270245118616098295021129320496103424*w) :
    ¬ Live (147951+82944*t) := by
  have lift := congrArg (fun x : ℕ => 6541543954635*x) e
  have lhs : 6541543954635*(561754+314928*t) = 3674738482692029790+16*(t+17592186044416*(7319*t)) := by ring
  have rhs : 6541543954635*(281887914045916190550869642728079000950778938+451590090270245118616098295021129320496103424*w) = 3674738482692029790+16*(15623500294218+17592186044416*(6551140714392053468301604446217138920731967+10495058777523510290673258890544158909399040*w)) := by ring
  have eq : t+17592186044416*(7319*t) = 15623500294218+17592186044416*(6551140714392053468301604446217138920731967+10495058777523510290673258890544158909399040*w) :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 16) (Nat.add_left_cancel (lhs.symm.trans (lift.trans rhs)))
  have res := residue _ _ _ _ _ eq (by decide)
  have aff : 147951+82944*t = 1295875608403765743+1459166279268040704*(t/17592186044416) :=
    (congrArg (fun y : ℕ => 147951+82944*y) res).trans (by ring)
  rw [aff]
  exact blocked 1295875608403765743 1459166279268040704 54 (t/17592186044416) (by decide) (by decide) (by decide +kernel)

private theorem blocked136 (t w : ℕ) (e : 456778+314928*t = 281887914045916190550869642728079000950778938+451590090270245118616098295021129320496103424*w) :
    ¬ Live (120303+82944*t) := by
  have lift := congrArg (fun x : ℕ => 6541543954635*x) e
  have lhs : 6541543954635*(456778+314928*t) = 2988033364510266030+16*(t+17592186044416*(7319*t)) := by ring
  have rhs : 6541543954635*(281887914045916190550869642728079000950778938+451590090270245118616098295021129320496103424*w) = 2988033364510266030+16*(9759438279413+17592186044416*(6551140714392053468301604446217138920734407+10495058777523510290673258890544158909399040*w)) := by ring
  have eq : t+17592186044416*(7319*t) = 9759438279413+17592186044416*(6551140714392053468301604446217138920734407+10495058777523510290673258890544158909399040*w) :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 16) (Nat.add_left_cancel (lhs.symm.trans (lift.trans rhs)))
  have res := residue _ _ _ _ _ eq (by decide)
  have aff : 120303+82944*t = 809486848647752175+1459166279268040704*(t/17592186044416) :=
    (congrArg (fun y : ℕ => 120303+82944*y) res).trans (by ring)
  rw [aff]
  exact blocked 809486848647752175 1459166279268040704 54 (t/17592186044416) (by decide) (by decide) (by decide +kernel)

private theorem blocked478 (t w : ℕ) (e : 1855162+1259712*t = 281887914045916190550869642728079000950778938+451590090270245118616098295021129320496103424*w) :
    ¬ Live (732903+497664*t) := by
  have lift := congrArg (fun x : ℕ => 3*x) e
  have lhs : 3*(1855162+1259712*t) = 5565486+64*(t+4*(14762*t)) := by ring
  have rhs : 3*(281887914045916190550869642728079000950778938+451590090270245118616098295021129320496103424*w) = 5565486+64*(2+4*(3303373992725580358018003625719675792370200+5292071370354434983782401894778859224563712*w)) := by ring
  have eq : t+4*(14762*t) = 2+4*(3303373992725580358018003625719675792370200+5292071370354434983782401894778859224563712*w) :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 64) (Nat.add_left_cancel (lhs.symm.trans (lift.trans rhs)))
  have res := residue _ _ _ _ _ eq (by decide)
  have aff : 732903+497664*t = 1728231+1990656*(t/4) :=
    (congrArg (fun y : ℕ => 732903+497664*y) res).trans (by ring)
  rw [aff]
  exact blocked 1728231 1990656 13 (t/4) (by decide) (by decide) (by decide +kernel)

private theorem blocked493 (t w : ℕ) (e : 2041786+1259712*t = 281887914045916190550869642728079000950778938+451590090270245118616098295021129320496103424*w) :
    ¬ Live (806631+497664*t) := by
  have lift := congrArg (fun x : ℕ => 3*x) e
  have lhs : 3*(2041786+1259712*t) = 6125358+64*(t+4*(14762*t)) := by ring
  have rhs : 3*(281887914045916190550869642728079000950778938+451590090270245118616098295021129320496103424*w) = 6125358+64*(2+4*(3303373992725580358018003625719675792368013+5292071370354434983782401894778859224563712*w)) := by ring
  have eq : t+4*(14762*t) = 2+4*(3303373992725580358018003625719675792368013+5292071370354434983782401894778859224563712*w) :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 64) (Nat.add_left_cancel (lhs.symm.trans (lift.trans rhs)))
  have res := residue _ _ _ _ _ eq (by decide)
  have aff : 806631+497664*t = 1801959+1990656*(t/4) :=
    (congrArg (fun y : ℕ => 806631+497664*y) res).trans (by ring)
  rw [aff]
  exact blocked 1801959 1990656 13 (t/4) (by decide) (by decide) (by decide +kernel)

private theorem blocked1276 (t w : ℕ) (e : 40102714+34012224*t = 281887914045916190550869642728079000950778938+451590090270245118616098295021129320496103424*w) :
    ¬ Live (586779+497664*t) := by
  have lift := congrArg (fun x : ℕ => 1297*x) e
  have lhs : 1297*(40102714+34012224*t) = 52013220058+64*(t+4096*(168281*t)) := by ring
  have rhs : 1297*(281887914045916190550869642728079000950778938+451590090270245118616098295021129320496103424*w) = 52013220058+64*(836+4096*(1394686220236027905061637598489068848347271+2234315288850814509754484133309954561933312*w)) := by ring
  have eq : t+4096*(168281*t) = 836+4096*(1394686220236027905061637598489068848347271+2234315288850814509754484133309954561933312*w) :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 64) (Nat.add_left_cancel (lhs.symm.trans (lift.trans rhs)))
  have res := residue _ _ _ _ _ eq (by decide)
  have aff : 586779+497664*t = 416633883+2038431744*(t/4096) :=
    (congrArg (fun y : ℕ => 586779+497664*y) res).trans (by ring)
  rw [aff]
  exact blocked 416633883 2038431744 23 (t/4096) (by decide) (by decide) (by decide +kernel)

private theorem blocked2091 (t w : ℕ) (e : 50040442+34012224*t = 281887914045916190550869642728079000950778938+451590090270245118616098295021129320496103424*w) :
    ¬ Live (732187+497664*t) := by
  have lift := congrArg (fun x : ℕ => 1297*x) e
  have lhs : 1297*(50040442+34012224*t) = 64902453274+64*(t+4096*(168281*t)) := by ring
  have rhs : 1297*(281887914045916190550869642728079000950778938+451590090270245118616098295021129320496103424*w) = 64902453274+64*(2791+4096*(1394686220236027905061637598489068848298102+2234315288850814509754484133309954561933312*w)) := by ring
  have eq : t+4096*(168281*t) = 2791+4096*(1394686220236027905061637598489068848298102+2234315288850814509754484133309954561933312*w) :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 64) (Nat.add_left_cancel (lhs.symm.trans (lift.trans rhs)))
  have res := residue _ _ _ _ _ eq (by decide)
  have aff : 732187+497664*t = 1389712411+2038431744*(t/4096) :=
    (congrArg (fun y : ℕ => 732187+497664*y) res).trans (by ring)
  rw [aff]
  exact blocked 1389712411 2038431744 23 (t/4096) (by decide) (by decide) (by decide +kernel)

private theorem blocked2842 (t w : ℕ) (e : 3114874+2834352*t = 281887914045916190550869642728079000950778938+451590090270245118616098295021129320496103424*w) :
    ¬ Live (546919+497664*t) := by
  have lift := congrArg (fun x : ℕ => 3*x) e
  have lhs : 3*(3114874+2834352*t) = 9344622+16*(t+16*(33215*t)) := by ring
  have rhs : 3*(281887914045916190550869642728079000950778938+451590090270245118616098295021129320496103424*w) = 9344622+16*(4+16*(3303373992725580358018003625719675792355438+5292071370354434983782401894778859224563712*w)) := by ring
  have eq : t+16*(33215*t) = 4+16*(3303373992725580358018003625719675792355438+5292071370354434983782401894778859224563712*w) :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 16) (Nat.add_left_cancel (lhs.symm.trans (lift.trans rhs)))
  have res := residue _ _ _ _ _ eq (by decide)
  have aff : 546919+497664*t = 2537575+7962624*(t/16) :=
    (congrArg (fun y : ℕ => 546919+497664*y) res).trans (by ring)
  rw [aff]
  exact blocked 2537575 7962624 15 (t/16) (by decide) (by decide) (by decide +kernel)

private theorem blocked3197 (t w : ℕ) (e : 1383418+1259712*t = 281887914045916190550869642728079000950778938+451590090270245118616098295021129320496103424*w) :
    ¬ Live (546535+497664*t) := by
  have lift := congrArg (fun x : ℕ => 3*x) e
  have lhs : 3*(1383418+1259712*t) = 4150254+64*(t+4*(14762*t)) := by ring
  have rhs : 3*(281887914045916190550869642728079000950778938+451590090270245118616098295021129320496103424*w) = 4150254+64*(3+4*(3303373992725580358018003625719675792375728+5292071370354434983782401894778859224563712*w)) := by ring
  have eq : t+4*(14762*t) = 3+4*(3303373992725580358018003625719675792375728+5292071370354434983782401894778859224563712*w) :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 64) (Nat.add_left_cancel (lhs.symm.trans (lift.trans rhs)))
  have res := residue _ _ _ _ _ eq (by decide)
  have aff : 546535+497664*t = 2039527+1990656*(t/4) :=
    (congrArg (fun y : ℕ => 546535+497664*y) res).trans (by ring)
  rw [aff]
  exact blocked 2039527 1990656 13 (t/4) (by decide) (by decide) (by decide +kernel)

private theorem blocked3862 (t w : ℕ) (e : 1792954+1259712*t = 281887914045916190550869642728079000950778938+451590090270245118616098295021129320496103424*w) :
    ¬ Live (708327+497664*t) := by
  have lift := congrArg (fun x : ℕ => 3*x) e
  have lhs : 3*(1792954+1259712*t) = 5378862+64*(t+4*(14762*t)) := by ring
  have rhs : 3*(281887914045916190550869642728079000950778938+451590090270245118616098295021129320496103424*w) = 5378862+64*(2+4*(3303373992725580358018003625719675792370929+5292071370354434983782401894778859224563712*w)) := by ring
  have eq : t+4*(14762*t) = 2+4*(3303373992725580358018003625719675792370929+5292071370354434983782401894778859224563712*w) :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 64) (Nat.add_left_cancel (lhs.symm.trans (lift.trans rhs)))
  have res := residue _ _ _ _ _ eq (by decide)
  have aff : 708327+497664*t = 1703655+1990656*(t/4) :=
    (congrArg (fun y : ℕ => 708327+497664*y) res).trans (by ring)
  rw [aff]
  exact blocked 1703655 1990656 13 (t/4) (by decide) (by decide) (by decide +kernel)

private theorem blocked7461 (t w : ℕ) (e : 131433130+76527504*t = 281887914045916190550869642728079000950778938+451590090270245118616098295021129320496103424*w) :
    ¬ Live (854719+497664*t) := by
  have lift := congrArg (fun x : ℕ => 1408713*x) e
  have lhs : 1408713*(131433130+76527504*t) = 185151558861690+16*(t+2097152*(3212848*t)) := by ring
  have rhs : 1408713*(281887914045916190550869642728079000950778938+451590090270245118616098295021129320496103424*w) = 185151558861690+16*(391201+2097152*(11834477456193111376151061863195906683243009+18959070170964831464917650147500638617993216*w)) := by ring
  have eq : t+2097152*(3212848*t) = 391201+2097152*(11834477456193111376151061863195906683243009+18959070170964831464917650147500638617993216*w) :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 16) (Nat.add_left_cancel (lhs.symm.trans (lift.trans rhs)))
  have res := residue _ _ _ _ _ eq (by decide)
  have aff : 854719+497664*t = 194687509183+1043677052928*(t/2097152) :=
    (congrArg (fun y : ℕ => 854719+497664*y) res).trans (by ring)
  rw [aff]
  exact blocked 194687509183 1043677052928 32 (t/2097152) (by decide) (by decide) (by decide +kernel)

private theorem blocked10192 (t w : ℕ) (e : 2129914+1259712*t = 281887914045916190550869642728079000950778938+451590090270245118616098295021129320496103424*w) :
    ¬ Live (841447+497664*t) := by
  have lift := congrArg (fun x : ℕ => 3*x) e
  have lhs : 3*(2129914+1259712*t) = 6389742+64*(t+4*(14762*t)) := by ring
  have rhs : 3*(281887914045916190550869642728079000950778938+451590090270245118616098295021129320496103424*w) = 6389742+64*(3+4*(3303373992725580358018003625719675792366980+5292071370354434983782401894778859224563712*w)) := by ring
  have eq : t+4*(14762*t) = 3+4*(3303373992725580358018003625719675792366980+5292071370354434983782401894778859224563712*w) :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 64) (Nat.add_left_cancel (lhs.symm.trans (lift.trans rhs)))
  have res := residue _ _ _ _ _ eq (by decide)
  have aff : 841447+497664*t = 2334439+1990656*(t/4) :=
    (congrArg (fun y : ℕ => 841447+497664*y) res).trans (by ring)
  rw [aff]
  exact blocked 2334439 1990656 13 (t/4) (by decide) (by decide) (by decide +kernel)

private theorem blocked10562 (t w : ℕ) (e : 1466362+1259712*t = 281887914045916190550869642728079000950778938+451590090270245118616098295021129320496103424*w) :
    ¬ Live (579303+497664*t) := by
  have lift := congrArg (fun x : ℕ => 3*x) e
  have lhs : 3*(1466362+1259712*t) = 4399086+64*(t+4*(14762*t)) := by ring
  have rhs : 3*(281887914045916190550869642728079000950778938+451590090270245118616098295021129320496103424*w) = 4399086+64*(3+4*(3303373992725580358018003625719675792374756+5292071370354434983782401894778859224563712*w)) := by ring
  have eq : t+4*(14762*t) = 3+4*(3303373992725580358018003625719675792374756+5292071370354434983782401894778859224563712*w) :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 64) (Nat.add_left_cancel (lhs.symm.trans (lift.trans rhs)))
  have res := residue _ _ _ _ _ eq (by decide)
  have aff : 579303+497664*t = 2072295+1990656*(t/4) :=
    (congrArg (fun y : ℕ => 579303+497664*y) res).trans (by ring)
  rw [aff]
  exact blocked 2072295 1990656 13 (t/4) (by decide) (by decide) (by decide +kernel)

private theorem blocked10977 (t w : ℕ) (e : 177004378+153055008*t = 281887914045916190550869642728079000950778938+451590090270245118616098295021129320496103424*w) :
    ¬ Live (575535+497664*t) := by
  have lift := congrArg (fun x : ℕ => 201*x) e
  have lhs : 201*(177004378+153055008*t) = 35577879978+32*(t+512*(1877689*t)) := by ring
  have rhs : 201*(281887914045916190550869642728079000950778938+451590090270245118616098295021129320496103424*w) = 35577879978+32*(223+512*(3458219648634591937300097545675285592988811+5540137215839799123647201983596618250715136*w)) := by ring
  have eq : t+512*(1877689*t) = 223+512*(3458219648634591937300097545675285592988811+5540137215839799123647201983596618250715136*w) :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 32) (Nat.add_left_cancel (lhs.symm.trans (lift.trans rhs)))
  have res := residue _ _ _ _ _ eq (by decide)
  have aff : 575535+497664*t = 111554607+254803968*(t/512) :=
    (congrArg (fun y : ℕ => 575535+497664*y) res).trans (by ring)
  rw [aff]
  exact blocked 111554607 254803968 20 (t/512) (by decide) (by decide) (by decide +kernel)

private theorem blocked10980 (t w : ℕ) (e : 279041050+153055008*t = 281887914045916190550869642728079000950778938+451590090270245118616098295021129320496103424*w) :
    ¬ Live (907311+497664*t) := by
  have lift := congrArg (fun x : ℕ => 201*x) e
  have lhs : 201*(279041050+153055008*t) = 56087251050+32*(t+512*(1877689*t)) := by ring
  have rhs : 201*(281887914045916190550869642728079000950778938+451590090270245118616098295021129320496103424*w) = 56087251050+32*(393+512*(3458219648634591937300097545675285591737018+5540137215839799123647201983596618250715136*w)) := by ring
  have eq : t+512*(1877689*t) = 393+512*(3458219648634591937300097545675285591737018+5540137215839799123647201983596618250715136*w) :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 32) (Nat.add_left_cancel (lhs.symm.trans (lift.trans rhs)))
  have res := residue _ _ _ _ _ eq (by decide)
  have aff : 907311+497664*t = 196489263+254803968*(t/512) :=
    (congrArg (fun y : ℕ => 907311+497664*y) res).trans (by ring)
  rw [aff]
  exact blocked 196489263 254803968 20 (t/512) (by decide) (by decide) (by decide +kernel)

private theorem blocked11975 (t w : ℕ) (e : 383109850+229582512*t = 281887914045916190550869642728079000950778938+451590090270245118616098295021129320496103424*w) :
    ¬ Live (830463+497664*t) := by
  have lift := congrArg (fun x : ℕ => 235350595*x) e
  have lhs : 235350595*(383109850+229582512*t) = 90165131147860750+16*(t+536870912*(6290197*t)) := by ring
  have rhs : 235350595*(281887914045916190550869642728079000950778938+451590090270245118616098295021129320496103424*w) = 90165131147860750+16*(350813122+536870912*(7723282125547438949146371821813613175252249+12372852820112125419795549278113562980515840*w)) := by ring
  have eq : t+536870912*(6290197*t) = 350813122+536870912*(7723282125547438949146371821813613175252249+12372852820112125419795549278113562980515840*w) :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 16) (Nat.add_left_cancel (lhs.symm.trans (lift.trans rhs)))
  have res := residue _ _ _ _ _ eq (by decide)
  have aff : 830463+497664*t = 174587062377471+267181325549568*(t/536870912) :=
    (congrArg (fun y : ℕ => 830463+497664*y) res).trans (by ring)
  rw [aff]
  exact blocked 174587062377471 267181325549568 40 (t/536870912) (by decide) (by decide) (by decide +kernel)

private theorem blocked17256 (t w : ℕ) (e : 1709586586+1377495072*t = 281887914045916190550869642728079000950778938+451590090270245118616098295021129320496103424*w) :
    ¬ Live (3705855+2985984*t) := by
  have lift := congrArg (fun x : ℕ => 257407169*x) e
  have lhs : 257407169*(1709586586+1377495072*t) = 440059843262635034+32*(t+268435456*(41278208*t)) := by ring
  have rhs : 257407169*(281887914045916190550869642728079000950778938+451590090270245118616098295021129320496103424*w) = 440059843262635034+32*(18700637+268435456*(8447092251139066952858574830772850197161137+13532411154000815111100564238978048503840768*w)) := by ring
  have eq : t+268435456*(41278208*t) = 18700637+268435456*(8447092251139066952858574830772850197161137+13532411154000815111100564238978048503840768*w) :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 32) (Nat.add_left_cancel (lhs.symm.trans (lift.trans rhs)))
  have res := residue _ _ _ _ _ eq (by decide)
  have aff : 3705855+2985984*t = 55839806577663+801543976648704*(t/268435456) :=
    (congrArg (fun y : ℕ => 3705855+2985984*y) res).trans (by ring)
  rw [aff]
  exact blocked 55839806577663 801543976648704 40 (t/268435456) (by decide) (by decide) (by decide +kernel)

private theorem blocked17261 (t w : ℕ) (e : 2474861626+1377495072*t = 281887914045916190550869642728079000950778938+451590090270245118616098295021129320496103424*w) :
    ¬ Live (5364735+2985984*t) := by
  have lift := congrArg (fun x : ℕ => 257407169*x) e
  have lhs : 257407169*(2474861626+1377495072*t) = 637047124815396794+32*(t+268435456*(41278208*t)) := by ring
  have rhs : 257407169*(281887914045916190550869642728079000950778938+451590090270245118616098295021129320496103424*w) = 637047124815396794+32*(78352960+268435456*(8447092251139066952858574830772850174228799+13532411154000815111100564238978048503840768*w)) := by ring
  have eq : t+268435456*(41278208*t) = 78352960+268435456*(8447092251139066952858574830772850174228799+13532411154000815111100564238978048503840768*w) :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 32) (Nat.add_left_cancel (lhs.symm.trans (lift.trans rhs)))
  have res := residue _ _ _ _ _ eq (by decide)
  have aff : 5364735+2985984*t = 233960690277375+801543976648704*(t/268435456) :=
    (congrArg (fun y : ℕ => 5364735+2985984*y) res).trans (by ring)
  rw [aff]
  exact blocked 233960690277375 801543976648704 40 (t/268435456) (by decide) (by decide) (by decide +kernel)

private theorem blocked17378 (t w : ℕ) (e : 5487850+2834352*t = 281887914045916190550869642728079000950778938+451590090270245118616098295021129320496103424*w) :
    ¬ Live (5781439+2985984*t) := by
  have lift := congrArg (fun x : ℕ => 1*x) e
  have lhs : 1*(5487850+2834352*t) = 5487850+16*(t+2*(88573*t)) := by ring
  have rhs : 1*(281887914045916190550869642728079000950778938+451590090270245118616098295021129320496103424*w) = 5487850+16*(1+2*(8808997313934880954714676335252468779540346+14112190320945159956753071719410291265503232*w)) := by ring
  have eq : t+2*(88573*t) = 1+2*(8808997313934880954714676335252468779540346+14112190320945159956753071719410291265503232*w) :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 16) (Nat.add_left_cancel (lhs.symm.trans (lift.trans rhs)))
  have res := residue _ _ _ _ _ eq (by decide)
  have aff : 5781439+2985984*t = 8767423+5971968*(t/2) :=
    (congrArg (fun y : ℕ => 5781439+2985984*y) res).trans (by ring)
  rw [aff]
  exact blocked 8767423 5971968 13 (t/2) (by decide) (by decide) (by decide +kernel)

private theorem blocked17504 (t w : ℕ) (e : 21639898+17006112*t = 281887914045916190550869642728079000950778938+451590090270245118616098295021129320496103424*w) :
    ¬ Live (7599195+5971968*t) := by
  have lift := congrArg (fun x : ℕ => 1*x) e
  have lhs : 1*(21639898+17006112*t) = 21639898+32*(t+8*(66430*t)) := by ring
  have rhs : 1*(281887914045916190550869642728079000950778938+451590090270245118616098295021129320496103424*w) = 21639898+32*(3+8*(1101124664241860119339334541906558597379449+1764023790118144994594133964926286408187904*w)) := by ring
  have eq : t+8*(66430*t) = 3+8*(1101124664241860119339334541906558597379449+1764023790118144994594133964926286408187904*w) :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 32) (Nat.add_left_cancel (lhs.symm.trans (lift.trans rhs)))
  have res := residue _ _ _ _ _ eq (by decide)
  have aff : 7599195+5971968*t = 25515099+47775744*(t/8) :=
    (congrArg (fun y : ℕ => 7599195+5971968*y) res).trans (by ring)
  rw [aff]
  exact blocked 25515099 47775744 16 (t/8) (by decide) (by decide) (by decide +kernel)

private theorem live_of_buyer (w : ℕ) (hit : S (buyer w)) : Live (issuerN w) := by
  obtain ⟨r,mem,t,_,eq,_,live⟩ := TriplingOneFamilySparseRequests.sparse_iff.mp hit
  rcases owners mem eq with rfl | row
  · change 2717887546 + 1358954496*t = 281887914045916190550869642728079000950778938+451590090270245118616098295021129320496103424*w at eq
    change Live (1990639+995328*t) at live
    have e : 1990639+995328*t = issuerN w := by unfold issuerN; omega
    rwa [e] at live
  · delta rivals at row
    simp only [List.mem_cons, List.not_mem_nil, or_false] at row
    rcases row with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (blocked0 t w eq live).elim
    · exact (blocked4 t w eq live).elim
    · exact (blocked122 t w eq live).elim
    · exact (blocked124 t w eq live).elim
    · exact (blocked126 t w eq live).elim
    · exact (blocked128 t w eq live).elim
    · exact (blocked130 t w eq live).elim
    · exact (blocked132 t w eq live).elim
    · exact (blocked134 t w eq live).elim
    · exact (blocked136 t w eq live).elim
    · exact (blocked478 t w eq live).elim
    · exact (blocked493 t w eq live).elim
    · exact (blocked1276 t w eq live).elim
    · exact (blocked2091 t w eq live).elim
    · exact (blocked2842 t w eq live).elim
    · exact (blocked3197 t w eq live).elim
    · exact (blocked3862 t w eq live).elim
    · exact (blocked7461 t w eq live).elim
    · exact (blocked10192 t w eq live).elim
    · exact (blocked10562 t w eq live).elim
    · exact (blocked10977 t w eq live).elim
    · exact (blocked10980 t w eq live).elim
    · exact (blocked11975 t w eq live).elim
    · exact (blocked17256 t w eq live).elim
    · exact (blocked17261 t w eq live).elim
    · exact (blocked17378 t w eq live).elim
    · exact (blocked17504 t w eq live).elim

open TriplingPaperOccupancyCensus in
private theorem donor_mem : donorRay ∈ paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  let chunk := numericGroup15[1]'(by decide)
  apply List.mem_flatMap.mpr
  refine ⟨chunk, List.mem_flatten.mpr ⟨numericGroup15, ?_, ?_⟩, ?_⟩
  · exact List.getElem_mem (l := verifiedPackedGroups) (n := 15) (by decide)
  · exact List.getElem_mem (l := numericGroup15) (n := 1) (by decide)
  · decide +kernel

theorem donor_retained (w : ℕ) (hit : S (buyer w)) : S (donor w) := by
  let t := 207429987446699753625061514000891902+332306998946228968225951765070086144*w
  have eq : parent donorRay t = donor w := by
    change 17005978+8503056*(207429987446699753625061514000891902+332306998946228968225951765070086144*w) = _
    unfold donor
    omega
  have e : source donorRay t = issuerN w := by
    change 1990639+995328*(207429987446699753625061514000891902+332306998946228968225951765070086144*w) = _
    unfold issuerN
    omega
  rw [←eq]
  apply TriplingOneFamilySparseRequests.sparse_of_request donor_mem (by decide)
  · rw [eq]; unfold donor; omega
  · rw [e]
    exact live_of_buyer w hit

theorem original_price (w : ℕ) (hit : S (buyer w)) :
    V (donor w) = donor w ∧ V (buyer w) = buyer w ∧ V (donor w) < V (buyer w) := by
  have a : V (donor w) = donor w := TriplingOneFamilySparseRequests.rank_at_sparse (donor_retained w hit)
  have b : V (buyer w) = buyer w := TriplingOneFamilySparseRequests.rank_at_sparse hit
  exact ⟨a,b,by rw [a,b]; unfold buyer donor; omega⟩

theorem purchase (w : ℕ) {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hit : S (buyer w)) (below : TriplingAgreementBelowWith V P (buyer w)) : Q P (buyer w) := by
  obtain ⟨lo,hi⟩ := both_ports w
  have paid := below (donor w) (by unfold donor; omega) (by unfold donor; omega) (original_price w hit).2.2
  have lower := (label_iterate hp 142 (buyer w)).trans
    ((Iff.of_eq (congrArg P lo)).trans (label_iterate hp 122 (donor w)).symm)
  have upper := (label_iterate hp 39 (9*buyer w-1)).trans
    ((Iff.of_eq (congrArg P hi)).trans (label_iterate hp 19 (9*donor w-1)).symm)
  exact lower.trans (paid.trans upper.symm)

theorem step_on : OneFamilyResidual.StepOn (fun c => ∃ w, c = buyer w) := by
  intro P hp c _ hit chart below
  obtain ⟨w,rfl⟩ := chart
  exact purchase w hp hit below

end CollatzConjecture.OneFamilyMatchedSiblingPurchase
