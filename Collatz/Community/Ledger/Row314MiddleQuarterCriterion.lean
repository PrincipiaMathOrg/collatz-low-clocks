import Collatz.Community.Ledger.Row314NonseedQuarterTransfer
import Collatz.Community.Ledger.Row314TwoFamilyPrice
import Collatz.Community.Ledger.Row314JointInteriorCore
import Collatz.Community.Ledger.Row314MiddleFootprints

namespace CollatzConjecture.Row314MiddleQuarterCriterion
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2048

open private Form Gate Form.mk Form.constant Form.slope Gate.mk Gate.form Gate.clocks Gate.backwards Q value endpoint upper connects selected_gate_iff meeting_label
  from Collatz.Community.Ledger.Row314NonseedQuarterTransfer
set_option maxRecDepth 40000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 2048

private def sideCheck (c : Form) (g : Gate) : Bool := decide
  (0<(Form.constant (Gate.form g)) ∧ (Form.constant (Gate.form g))%9=1 ∧ (Form.slope (Gate.form g))%9=0 ∧
    (Form.constant (Gate.form g))<2^30*(Form.constant c) ∧ (Form.slope (Gate.form g))≤2^30*(Form.slope c))

private structure Case where
  residue : ℕ
  period : ℕ
  offset : ℕ
  source : Form
  selected : Gate
  sides : List Gate
  positive : 0<(Form.constant source)
  precise : 2^14 ∣ (Form.slope source)
  safe : (selected::sides).all
    (fun g => decide (0<(Form.constant (Gate.form g)) ∧ 2^(Gate.clocks g) ∣ (Form.slope (Gate.form g)))) = true
  links : connects (endpoint source 14) (selected::sides) (endpoint (upper source) 14) = true
  budget : sides.all (sideCheck (Gate.form selected)) = true
  source_base : (Form.constant source)+(Form.slope source)*offset = 14750664850+19327352832*residue
  source_stride : (Form.slope source)*131072 = 19327352832*period
  child_base : (Form.constant (Gate.form selected))+(Form.slope (Gate.form selected))*offset = 8297248978+10871635968*residue
  child_stride : (Form.slope (Gate.form selected))*131072 = 10871635968*period

private def parameter (r : Case) (k : ℕ) := r.offset+131072*k
private def child (r : Case) (k : ℕ) := 8297248978+10871635968*(r.residue+r.period*k)
private def sideCallers (r : Case) (k : ℕ) := r.sides.map (fun g => value (Gate.form g) (parameter r k))

private theorem affine_rebase (c s t a b r m k : ℕ)
    (base : c+s*t=a+b*r) (slope : s*131072=b*m) :
    c+s*(t+131072*k)=a+b*(r+m*k) := by
  calc
    c+s*(t+131072*k) = (c+s*t)+(s*131072)*k := by ring
    _ = (a+b*r)+(b*m)*k := by rw [base,slope]
    _ = a+b*(r+m*k) := by ring

private theorem side_budget (r : Case) {g : Gate} (mem : g∈r.sides) (t : ℕ) :
    0<value (Gate.form g) t ∧ value (Gate.form g) t%9=1 ∧
      value (Gate.form g) t<2^30*value (Gate.form r.selected) t := by
  have cert := of_decide_eq_true (List.all_eq_true.mp r.budget g mem)
  change 0<(Form.constant (Gate.form g)) ∧ (Form.constant (Gate.form g))%9=1 ∧ (Form.slope (Gate.form g))%9=0 ∧
    (Form.constant (Gate.form g))<2^30*(Form.constant (Gate.form r.selected)) ∧
    (Form.slope (Gate.form g))≤2^30*(Form.slope (Gate.form r.selected)) at cert
  obtain ⟨positive,row,flat,base,slope⟩ := cert
  refine ⟨by unfold value;omega, ?_, ?_⟩
  · simp only [value,Nat.add_mod,Nat.mul_mod,row,flat,Nat.zero_mul,Nat.zero_mod,Nat.add_zero]
  · calc
      value (Gate.form g) t = (Form.constant (Gate.form g))+(Form.slope (Gate.form g))*t := rfl
      _ < 2^30*(Form.constant (Gate.form r.selected))+(2^30*(Form.slope (Gate.form r.selected)))*t :=
        Nat.add_lt_add_of_lt_of_le base (Nat.mul_le_mul_right t slope)
      _ = 2^30*value (Gate.form r.selected) t := by unfold value;ring

private theorem case_paid {P : ℕ → Prop} {W : ℕ → ℕ}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (r : Case) (k : ℕ)
    (floor : 2^30*child r k ≤ W (child r k))
    (fees : ∀ d∈sideCallers r k, W d≤d)
    (below : ∀ d : ℕ, 0<d → d%9=1 → W d<W (child r k) → (P d↔P (9*d-1))) :
    P (child r k) ↔ P (9*child r k-1) := by
  have ce : value (Gate.form r.selected) (parameter r k)=child r k :=
    affine_rebase _ _ _ _ _ _ _ _ r.child_base r.child_stride
  have se : value r.source (parameter r k)=14750664850+19327352832*(r.residue+r.period*k) :=
    affine_rebase _ _ _ _ _ _ _ _ r.source_base r.source_stride
  have comparison : Q P (value r.source (parameter r k)) ↔ Q P (value (Gate.form r.selected) (parameter r k)) := by
    apply selected_gate_iff inv (f:=r.source) (selected:=r.selected)
      (clock:=14) (before:=[]) (after:=r.sides)
      r.positive r.precise r.safe r.links (parameter r k)
    · intro g h; cases h
    · intro g mem
      obtain ⟨positive,row,small⟩ := side_budget r mem (parameter r k)
      rw [ce] at small
      exact below _ positive row ((fees _ (List.mem_map.mpr ⟨g,mem,rfl⟩)).trans_lt (small.trans_le floor))
  have source_label : Q P (value r.source (parameter r k)) := by
    rw [se]
    exact meeting_label inv 31 (14750664850+19327352832*(r.residue+r.period*k))
      (9*(14750664850+19327352832*(r.residue+r.period*k))-1)
      (Row314DirectQuarterMeetings.ray4_subfamily_meet (r.residue+r.period*k))
  simpa only [ce] using comparison.mp source_label

private theorem own_live {b : ℕ} (one : b%576=82) : ThreeRow224Price.Live b := by
  have row : b=82+288*(b/288) := by omega
  refine ⟨Or.inr (Or.inr ⟨b/288,row,?_⟩),Or.inr (by omega)⟩
  rintro (⟨u,hu⟩ | ⟨u,hu⟩ | ⟨g,w,eq,_⟩)
  · change 46+162*(b/288)=64*u at hu
    omega
  · change 56+216*(b/288)=128*u at hu
    omega
  · have dv : 64 ∣ 4^(g+11)*w := by
      have h : 4^3 ∣ 4^(g+11) := Nat.pow_dvd_pow 4 (by omega)
      exact dvd_mul_of_dvd_left h w
    obtain ⟨v,hv⟩ := dv
    omega

private theorem five_live {b : ℕ} (five : b%2304=2098) : ThreeRow224Price.Live b := by
  have row : b=82+288*(b/288) := by omega
  refine ⟨Or.inr (Or.inr ⟨b/288,row,?_⟩),Or.inr (by omega)⟩
  rintro (⟨u,hu⟩ | ⟨u,hu⟩ | ⟨g,w,eq,_⟩)
  · change 46+162*(b/288)=64*u at hu
    omega
  · change 56+216*(b/288)=128*u at hu
    omega
  · have dv : 256 ∣ 4^(g+11)*w := by
      have h : 4^4 ∣ 4^(g+11) := Nat.pow_dvd_pow 4 (by omega)
      exact dvd_mul_of_dvd_left h w
    obtain ⟨v,hv⟩ := dv
    omega

private theorem own_floor {R S A X : ℕ → Prop} {G : ℕ → ℕ} {L b : ℕ}
    (one : b%576=82) : 2^30*b ≤ Row314TwoFamilyPrice.weight R S A X G L b := by
  classical
  rw [Row314TwoFamilyPrice.weight,Row314TariffBottom.weight,
    ThreeRow314Price.at_open314 (own_live one) (by omega)]
  have p : Row314FootRank.low ≤ Row314TwoFamilyPrice.price R S A X G b := by
    rw [Row314TwoFamilyPrice.off_six G (by omega)]
    by_cases hit : S b
    · rw [Row314FlexiblePrice.at_low G one hit]
    · rw [Row314FlexiblePrice.at_grade G one hit]
      exact (by decide : Row314FootRank.low ≤ Row314FootRank.low*Row314CompSixRank.scale).trans
        (Row314FootRank.factor_ge _)
  exact Nat.mul_le_mul_right b p

private theorem five_fee {R S A X : ℕ → Prop} {G : ℕ → ℕ} {L b : ℕ}
    (five : b%2304=2098) (exception : b%9437184≠6010930) (hit : A b) :
    Row314TwoFamilyPrice.weight R S A X G L b=b := by
  have good : ¬Row314OwnThreeFourFive.Raised b := by
    unfold Row314OwnThreeFourFive.Raised
    omega
  rw [Row314TwoFamilyPrice.weight,Row314TariffBottom.weight,
    ThreeRow314Price.at_open314 (five_live five) (by omega),
    Row314TwoFamilyPrice.off_six G (by omega),
    Row314FlexiblePrice.at_not_one G (by omega),
    Row314StratifiedPrice.of_A G five good hit,Nat.one_mul]


private def Avoids (a b modulus residue : ℕ) : Prop :=
  a%(Nat.gcd b modulus)≠residue%(Nat.gcd b modulus)
private instance (a b modulus residue : ℕ) : Decidable (Avoids a b modulus residue) := by
  unfold Avoids
  infer_instance

private theorem avoids_at {a b modulus residue : ℕ}
    (different : Avoids a b modulus residue) (k : ℕ) :
    (a+b*k)%modulus≠residue := by
  intro e
  let g := Nat.gcd b modulus
  have d1 : g∣b := Nat.gcd_dvd_left b modulus
  have d2 : g∣modulus := Nat.gcd_dvd_right b modulus
  obtain ⟨u,hu⟩ := d1
  apply different
  change a%g=residue%g
  calc
    _ = (a+b*k)%g := by rw [hu,Nat.mul_assoc,Nat.add_mul_mod_self_left]
    _ = ((a+b*k)%modulus)%g := (Nat.mod_mod_of_dvd _ d2).symm
    _ = _ := by rw [e]

private theorem congruent_at {a b m r : ℕ} (start : a%m=r) (stride : b%m=0) (k : ℕ) :
    (a+b*k)%m=r := by
  obtain ⟨u,hu⟩ := Nat.dvd_of_mod_eq_zero stride
  rw [hu,Nat.mul_assoc,Nat.add_mul_mod_self_left,start]


open private Form Gate Form.mk Form.constant Form.slope Gate.mk Gate.form Gate.clocks Gate.backwards Q value endpoint upper connects Gate.entry Gate.exit
  from Collatz.Community.Ledger.Row314NonseedQuarterTransfer
set_option maxRecDepth 40000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 2048

-- Original fixed book: b4608_1202; no receipt, clock or direction changed.
private def source0 : Form := Form.mk 3000466 1327104
private def gate0 : Gate := Gate.mk (Form.mk 1687762 746496) 10 false
private def sides0 : List Gate := [Gate.mk (Form.mk 699159234610 309237645312) 35 false,Gate.mk (Form.mk 6913073458 3057647616) 22 false,Gate.mk (Form.mk 21848725810 9663676416) 30 true,Gate.mk (Form.mk 995482570546 440301256704) 26 false,Gate.mk (Form.mk 9438649558066 4174708211712) 34 false,Gate.mk (Form.mk 169895691998002 75144747810816) 35 false,Gate.mk (Form.mk 15927721124914 7044820107264) 30 true,Gate.mk (Form.mk 4719324777778 2087354105856) 33 false,Gate.mk (Form.mk 28315948667698 12524124635136) 34 false,Gate.mk (Form.mk 322536352799026 142657607172096) 28 true,Gate.mk (Form.mk 382265307021106 169075682574336) 33 true,Gate.mk (Form.mk 6719507350066 2972033482752) 24 false,Gate.mk (Form.mk 84947846005810 37572373905408) 34 true,Gate.mk (Form.mk 32773088818 14495514624) 29 true,Gate.mk (Form.mk 47783163635506 21134460321792) 30 false,Gate.mk (Form.mk 56631897642034 25048249270272) 35 false,Gate.mk (Form.mk 18877299213106 8349416423424) 35 false,Gate.mk (Form.mk 2654620201522 1174136684544) 29 true,Gate.mk (Form.mk 2097477688114 927712935936) 35 false,Gate.mk (Form.mk 1327310099506 587068342272) 28 true,Gate.mk (Form.mk 43697451826 19327352832) 31 true]
private def case0 : Case where
  residue := 6
  period := 9
  offset := 98494
  source := source0
  selected := gate0
  sides := sides0
  positive := by decide
  precise := by decide
  safe := by decide +kernel
  links := by decide +kernel
  budget := by decide +kernel
  source_base := by decide +kernel
  source_stride := by decide +kernel
  child_base := by decide +kernel
  child_stride := by decide +kernel

-- Original fixed book: b4608_2738; no receipt, clock or direction changed.
private def source1 : Form := Form.mk 3442834 1327104
private def gate1 : Gate := Gate.mk (Form.mk 1936594 746496) 10 false
private def sides1 : List Gate := [Gate.mk (Form.mk 21152772658 8153726976) 25 true,Gate.mk (Form.mk 601678870066 231928233984) 33 true,Gate.mk (Form.mk 64981317973042 25048249270272) 35 true,Gate.mk (Form.mk 61681485420082 23776267862016) 27 false,Gate.mk (Form.mk 50139905842 19327352832) 31 true]
private def case1 : Case where
  residue := 3
  period := 9
  offset := 54803
  source := source1
  selected := gate1
  sides := sides1
  positive := by decide
  precise := by decide
  safe := by decide +kernel
  links := by decide +kernel
  budget := by decide +kernel
  source_base := by decide +kernel
  source_stride := by decide +kernel
  child_base := by decide +kernel
  child_stride := by decide +kernel

-- Original fixed book: b13824_178; no receipt, clock or direction changed.
private def source2 : Form := Form.mk 4032658 3981312
private def gate2 : Gate := Gate.mk (Form.mk 2268370 2239488) 10 false
private def sides2 : List Gate := [Gate.mk (Form.mk 19576613170 19327352832) 31 true,Gate.mk (Form.mk 1057137117490 1043677052928) 32 false,Gate.mk (Form.mk 528568558642 521838526464) 31 false,Gate.mk (Form.mk 3010363119154 2972033482752) 24 true,Gate.mk (Form.mk 39153226546 38654705664) 32 true]
private def case2 : Case where
  residue := 2
  period := 27
  offset := 13413
  source := source2
  selected := gate2
  sides := sides2
  positive := by decide
  precise := by decide
  safe := by decide +kernel
  links := by decide +kernel
  budget := by decide +kernel
  source_base := by decide +kernel
  source_stride := by decide +kernel
  child_base := by decide +kernel
  child_stride := by decide +kernel

-- Original fixed book: b13824_10930; no receipt, clock or direction changed.
private def source3 : Form := Form.mk 11110546 3981312
private def gate3 : Gate := Gate.mk (Form.mk 6249682 2239488) 10 false
private def sides3 : List Gate := [Gate.mk (Form.mk 862981613362 309237645312) 35 false,Gate.mk (Form.mk 2184422208562 782757789696) 30 false,Gate.mk (Form.mk 26213066502706 9393093476352) 32 false,Gate.mk (Form.mk 33175912292146 11888133931008) 26 false,Gate.mk (Form.mk 431490806578 154618822656) 34 true]
private def case3 : Case where
  residue := 17
  period := 27
  offset := 86229
  source := source3
  selected := gate3
  sides := sides3
  positive := by decide
  precise := by decide
  safe := by decide +kernel
  links := by decide +kernel
  budget := by decide +kernel
  source_base := by decide +kernel
  source_stride := by decide +kernel
  child_base := by decide +kernel
  child_stride := by decide +kernel

-- Original fixed book: b13824_12466; no receipt, clock or direction changed.
private def source4 : Form := Form.mk 11552914 3981312
private def gate4 : Gate := Gate.mk (Form.mk 6498514 2239488) 10 false
private def sides4 : List Gate := [Gate.mk (Form.mk 13628371930930 4696546738176) 31 false,Gate.mk (Form.mk 23660367922 8153726976) 25 false,Gate.mk (Form.mk 897341361202 309237645312) 35 true]
private def case4 : Case where
  residue := 23
  period := 27
  offset := 115356
  source := source4
  selected := gate4
  sides := sides4
  positive := by decide
  precise := by decide
  safe := by decide +kernel
  links := by decide +kernel
  budget := by decide +kernel
  source_base := by decide +kernel
  source_stride := by decide +kernel
  child_base := by decide +kernel
  child_stride := by decide +kernel

-- Original fixed book: b13824_11442; no receipt, clock or direction changed.
private def source5 : Form := Form.mk 11258002 3981312
private def gate5 : Gate := Gate.mk (Form.mk 6332626 2239488) 10 false
private def sides5 : List Gate := [Gate.mk (Form.mk 1967478423346 695784701952) 33 false,Gate.mk (Form.mk 4084369924932658 1444408272617472) 25 false,Gate.mk (Form.mk 268929706991410 95105071448064) 29 true,Gate.mk (Form.mk 1912389027471154 676302730297344) 35 false,Gate.mk (Form.mk 1434291770603314 507227047723008) 33 false,Gate.mk (Form.mk 119524314216754 42268920643584) 31 true,Gate.mk (Form.mk 1660059919666 587068342272) 28 true,Gate.mk (Form.mk 983739211570 347892350976) 32 false,Gate.mk (Form.mk 11804870538802 4174708211712) 34 false,Gate.mk (Form.mk 491869605682 173946175488) 31 true,Gate.mk (Form.mk 163956535858 57982058496) 31 false,Gate.mk (Form.mk 13663044658 4831838208) 29 true]
private def case5 : Case where
  residue := 19
  period := 27
  offset := 95938
  source := source5
  selected := gate5
  sides := sides5
  positive := by decide
  precise := by decide
  safe := by decide +kernel
  links := by decide +kernel
  budget := by decide +kernel
  source_base := by decide +kernel
  source_stride := by decide +kernel
  child_base := by decide +kernel
  child_stride := by decide +kernel

-- Original fixed book: b13824_12978; no receipt, clock or direction changed.
private def source6 : Form := Form.mk 11700370 3981312
private def gate6 : Gate := Gate.mk (Form.mk 6581458 2239488) 10 false
private def sides6 : List Gate := [Gate.mk (Form.mk 71887073842 24461180928) 25 true,Gate.mk (Form.mk 1022393940274 347892350976) 32 true,Gate.mk (Form.mk 4089575761714 1391569403904) 34 true,Gate.mk (Form.mk 24537454645042 8349416423424) 35 false,Gate.mk (Form.mk 908794612018 309237645312) 35 false]
private def case6 : Case where
  residue := 25
  period := 27
  offset := 125065
  source := source6
  selected := gate6
  sides := sides6
  positive := by decide
  precise := by decide
  safe := by decide +kernel
  links := by decide +kernel
  budget := by decide +kernel
  source_base := by decide +kernel
  source_stride := by decide +kernel
  child_base := by decide +kernel
  child_stride := by decide +kernel

-- Original fixed book: b13824_4274; no receipt, clock or direction changed.
private def source7 : Form := Form.mk 9193618 3981312
private def gate7 : Gate := Gate.mk (Form.mk 5171410 2239488) 10 false
private def sides7 : List Gate := [Gate.mk (Form.mk 56485589554 24461180928) 25 true,Gate.mk (Form.mk 200837652274 86973087744) 30 true,Gate.mk (Form.mk 401675307058 173946175488) 31 true,Gate.mk (Form.mk 2142268305202 927712935936) 35 true,Gate.mk (Form.mk 10845233289010 4696546738176) 31 false,Gate.mk (Form.mk 267783537970 115964116992) 32 false,Gate.mk (Form.mk 28920622090546 12524124635136) 34 true,Gate.mk (Form.mk 11157647410 4831838208) 29 true]
private def case7 : Case where
  residue := 18
  period := 27
  offset := 91084
  source := source7
  selected := gate7
  sides := sides7
  positive := by decide
  precise := by decide
  safe := by decide +kernel
  links := by decide +kernel
  budget := by decide +kernel
  source_base := by decide +kernel
  source_stride := by decide +kernel
  child_base := by decide +kernel
  child_stride := by decide +kernel

-- Original fixed book: b13824_8882; no receipt, clock or direction changed.
private def source8 : Form := Form.mk 10520722 3981312
private def gate8 : Gate := Gate.mk (Form.mk 5917906 2239488) 10 false
private def sides8 : List Gate := [Gate.mk (Form.mk 28728585010 10871635968) 27 true,Gate.mk (Form.mk 3677258870578 1391569403904) 34 false,Gate.mk (Form.mk 817168637746 309237645312) 35 true]
private def case8 : Case where
  residue := 9
  period := 27
  offset := 47393
  source := source8
  selected := gate8
  sides := sides8
  positive := by decide
  precise := by decide
  safe := by decide +kernel
  links := by decide +kernel
  budget := by decide +kernel
  source_base := by decide +kernel
  source_stride := by decide +kernel
  child_base := by decide +kernel
  child_stride := by decide +kernel

-- Original fixed book: b41472_9394; no receipt, clock or direction changed.
private def source9 : Form := Form.mk 14649490 11943936
private def gate9 : Gate := Gate.mk (Form.mk 8240338 6718464) 10 false
private def sides9 : List Gate := [Gate.mk (Form.mk 284464880434 231928233984) 33 false,Gate.mk (Form.mk 455657734450 371504185344) 21 true,Gate.mk (Form.mk 23041655313202 18786186952704) 33 true,Gate.mk (Form.mk 33752424754 27518828544) 22 false,Gate.mk (Form.mk 1280091958066 1043677052928) 32 false,Gate.mk (Form.mk 47410813234 38654705664) 32 false]
private def case9 : Case where
  residue := 65
  period := 81
  offset := 106415
  source := source9
  selected := gate9
  sides := sides9
  positive := by decide
  precise := by decide
  safe := by decide +kernel
  links := by decide +kernel
  budget := by decide +kernel
  source_base := by decide +kernel
  source_stride := by decide +kernel
  child_base := by decide +kernel
  child_stride := by decide +kernel

-- Original fixed book: b41472_23218; no receipt, clock or direction changed.
private def source10 : Form := Form.mk 18630802 11943936
private def gate10 : Gate := Gate.mk (Form.mk 10479826 6718464) 10 false
private def sides10 : List Gate := [Gate.mk (Form.mk 21977788354354 14089640214528) 31 false,Gate.mk (Form.mk 1831482362674 1174136684544) 29 false,Gate.mk (Form.mk 43955576704306 28179280429056) 32 false,Gate.mk (Form.mk 93877779543346 60183678025728) 22 false,Gate.mk (Form.mk 2670301284788530 1711891286065152) 30 true,Gate.mk (Form.mk 915741181234 587068342272) 28 false,Gate.mk (Form.mk 6181252973362 3962711310336) 26 true,Gate.mk (Form.mk 457870590514 293534171136) 27 false,Gate.mk (Form.mk 120591431218 77309411328) 33 false]
private def case10 : Case where
  residue := 38
  period := 81
  offset := 62724
  source := source10
  selected := gate10
  sides := sides10
  positive := by decide
  precise := by decide
  safe := by decide +kernel
  links := by decide +kernel
  budget := by decide +kernel
  source_base := by decide +kernel
  source_stride := by decide +kernel
  child_base := by decide +kernel
  child_stride := by decide +kernel

open private Form Gate Form.mk Form.constant Form.slope Gate.mk Gate.form Gate.clocks Gate.backwards Q value endpoint upper connects Gate.entry Gate.exit
  from Collatz.Community.Ledger.Row314NonseedQuarterTransfer
set_option maxRecDepth 40000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 2048

-- Original fixed book: b41472_1714; no receipt, clock or direction changed.
private def source11 : Form := Form.mk 24381586 11943936
private def gate11 : Gate := Gate.mk (Form.mk 13714642 6718464) 10 false
private def sides11 : List Gate := [Gate.mk (Form.mk 299600925490 146767085568) 26 false,Gate.mk (Form.mk 8521981880626 4174708211712) 34 false,Gate.mk (Form.mk 25565945637682 12524124635136) 34 false,Gate.mk (Form.mk 38348918456626 18786186952704) 33 true,Gate.mk (Form.mk 17043963763762 8349416423424) 35 true,Gate.mk (Form.mk 3195743205682 1565515579392) 31 false,Gate.mk (Form.mk 97070699874610 47552535724032) 28 true,Gate.mk (Form.mk 12782972823346 6262062317568) 33 true,Gate.mk (Form.mk 1420330314034 695784701952) 33 true,Gate.mk (Form.mk 5681321358130 2783138807808) 35 false,Gate.mk (Form.mk 690280544636722 338151365148672) 34 false,Gate.mk (Form.mk 345140272318258 169075682574336) 33 false,Gate.mk (Form.mk 230093514878770 112717121716224) 34 false,Gate.mk (Form.mk 315628964146 154618822656) 34 true]
private def case11 : Case where
  residue := 35
  period := 81
  offset := 57869
  source := source11
  selected := gate11
  sides := sides11
  positive := by decide
  precise := by decide
  safe := by decide +kernel
  links := by decide +kernel
  budget := by decide +kernel
  source_base := by decide +kernel
  source_stride := by decide +kernel
  child_base := by decide +kernel
  child_stride := by decide +kernel

-- Original fixed book: b41472_17074; no receipt, clock or direction changed.
private def source12 : Form := Form.mk 28805266 11943936
private def gate12 : Gate := Gate.mk (Form.mk 16202962 6718464) 10 false
private def sides12 : List Gate := [Gate.mk (Form.mk 33980074463026 14089640214528) 31 false,Gate.mk (Form.mk 559342789426 231928233984) 33 false,Gate.mk (Form.mk 90613531887922 37572373905408) 34 true,Gate.mk (Form.mk 372895192882 154618822656) 34 true]
private def case12 : Case where
  residue := 14
  period := 81
  offset := 23887
  source := source12
  selected := gate12
  sides := sides12
  positive := by decide
  precise := by decide
  safe := by decide +kernel
  links := by decide +kernel
  budget := by decide +kernel
  source_base := by decide +kernel
  source_stride := by decide +kernel
  child_base := by decide +kernel
  child_stride := by decide +kernel

-- Original fixed book: b41472_7858; no receipt, clock or direction changed.
private def source13 : Form := Form.mk 14207122 11943936
private def gate13 : Gate := Gate.mk (Form.mk 7991506 6718464) 10 false
private def sides13 : List Gate := [Gate.mk (Form.mk 1241437270834 1043677052928) 32 false,Gate.mk (Form.mk 33518806313266 28179280429056) 32 true,Gate.mk (Form.mk 67037612626738 56358560858112) 33 true,Gate.mk (Form.mk 33518806308658 28179280429056) 32 false,Gate.mk (Form.mk 8379701577010 7044820107264) 30 false,Gate.mk (Form.mk 3724311808306 3131031158784) 32 false,Gate.mk (Form.mk 1862155904050 1565515579392) 31 false,Gate.mk (Form.mk 10605559797298 8916100448256) 24 true,Gate.mk (Form.mk 22989579058 19327352832) 31 true]
private def case13 : Case where
  residue := 59
  period := 81
  offset := 96706
  source := source13
  selected := gate13
  sides := sides13
  positive := by decide
  precise := by decide
  safe := by decide +kernel
  links := by decide +kernel
  budget := by decide +kernel
  source_base := by decide +kernel
  source_stride := by decide +kernel
  child_base := by decide +kernel
  child_stride := by decide +kernel

-- Original fixed book: b41472_21682; no receipt, clock or direction changed.
private def source14 : Form := Form.mk 30132370 11943936
private def gate14 : Gate := Gate.mk (Form.mk 16949458 6718464) 10 false
private def sides14 : List Gate := [Gate.mk (Form.mk 2633006674738 1043677052928) 32 false,Gate.mk (Form.mk 189576480584242 75144747810816) 35 true,Gate.mk (Form.mk 71091180214066 28179280429056) 32 false,Gate.mk (Form.mk 17772795053362 7044820107264) 30 false,Gate.mk (Form.mk 833099767858 330225942528) 24 false,Gate.mk (Form.mk 15355694921167666 6086724572676096) 35 false,Gate.mk (Form.mk 3838923730291762 1521681143169024) 33 true,Gate.mk (Form.mk 189576480508210 75144747810816) 35 true,Gate.mk (Form.mk 7021351129906 2783138807808) 35 true,Gate.mk (Form.mk 3047461426 1207959552) 27 true]
private def case14 : Case where
  residue := 32
  period := 81
  offset := 53014
  source := source14
  selected := gate14
  sides := sides14
  positive := by decide
  precise := by decide
  safe := by decide +kernel
  links := by decide +kernel
  budget := by decide +kernel
  source_base := by decide +kernel
  source_stride := by decide +kernel
  child_base := by decide +kernel
  child_stride := by decide +kernel

-- Original fixed book: b41472_35506; no receipt, clock or direction changed.
private def source15 : Form := Form.mk 34113682 11943936
private def gate15 : Gate := Gate.mk (Form.mk 19188946 6718464) 10 false
private def sides15 : List Gate := [Gate.mk (Form.mk 2980899025714 1043677052928) 32 false,Gate.mk (Form.mk 214624729854514 75144747810816) 35 true,Gate.mk (Form.mk 80484273690418 28179280429056) 32 false,Gate.mk (Form.mk 20121068422450 7044820107264) 30 false,Gate.mk (Form.mk 8942697072946 3131031158784) 32 false,Gate.mk (Form.mk 4471348536370 1565515579392) 31 false,Gate.mk (Form.mk 965811283856434 338151365148672) 34 true,Gate.mk (Form.mk 76397181633586 26748301344768) 24 true,Gate.mk (Form.mk 883229340466 309237645312) 35 true]
private def case15 : Case where
  residue := 5
  period := 81
  offset := 9323
  source := source15
  selected := gate15
  sides := sides15
  positive := by decide
  precise := by decide
  safe := by decide +kernel
  links := by decide +kernel
  budget := by decide +kernel
  source_base := by decide +kernel
  source_stride := by decide +kernel
  child_base := by decide +kernel
  child_stride := by decide +kernel

-- Original fixed book: b41472_16050; no receipt, clock or direction changed.
private def source16 : Form := Form.mk 28510354 11943936
private def gate16 : Gate := Gate.mk (Form.mk 16037074 6718464) 10 false
private def sides16 : List Gate := [Gate.mk (Form.mk 738154883890 309237645312) 35 true,Gate.mk (Form.mk 1107232325938 463856467968) 34 true]
private def case16 : Case where
  residue := 37
  period := 81
  offset := 61105
  source := source16
  selected := gate16
  sides := sides16
  positive := by decide
  precise := by decide
  safe := by decide +kernel
  links := by decide +kernel
  budget := by decide +kernel
  source_base := by decide +kernel
  source_stride := by decide +kernel
  child_base := by decide +kernel
  child_stride := by decide +kernel

-- Original fixed book: b41472_6834; no receipt, clock or direction changed.
private def source17 : Form := Form.mk 25856146 11943936
private def gate17 : Gate := Gate.mk (Form.mk 14544082 6718464) 10 false
private def sides17 : List Gate := [Gate.mk (Form.mk 158860161586 73383542784) 25 true,Gate.mk (Form.mk 2259344521522 1043677052928) 32 true,Gate.mk (Form.mk 9037378086706 4174708211712) 34 true,Gate.mk (Form.mk 334717707826 154618822656) 34 false,Gate.mk (Form.mk 81336403030834 37572373905408) 34 false,Gate.mk (Form.mk 40668201515314 18786186952704) 33 true,Gate.mk (Form.mk 18074756228914 8349416423424) 35 false,Gate.mk (Form.mk 6588248645440306 3043362286338048) 34 true,Gate.mk (Form.mk 4518689057074 2087354105856) 33 true,Gate.mk (Form.mk 669435415858 309237645312) 35 false,Gate.mk (Form.mk 564836135986 260919263232) 30 true,Gate.mk (Form.mk 9037378178866 4174708211712) 34 false,Gate.mk (Form.mk 1004153130802 463856467968) 34 true,Gate.mk (Form.mk 366013816256818 169075682574336) 33 true,Gate.mk (Form.mk 669435420466 309237645312) 35 true]
private def case17 : Case where
  residue := 1
  period := 81
  offset := 2851
  source := source17
  selected := gate17
  sides := sides17
  positive := by decide
  precise := by decide
  safe := by decide +kernel
  links := by decide +kernel
  budget := by decide +kernel
  source_base := by decide +kernel
  source_stride := by decide +kernel
  child_base := by decide +kernel
  child_stride := by decide +kernel

-- Original fixed book: b41472_17586; no receipt, clock or direction changed.
private def source18 : Form := Form.mk 28952722 11943936
private def gate18 : Gate := Gate.mk (Form.mk 16285906 6718464) 10 false
private def sides18 : List Gate := [Gate.mk (Form.mk 210827287090 86973087744) 30 false,Gate.mk (Form.mk 204924123057970 84537841287168) 32 false,Gate.mk (Form.mk 1383237830642482 570630428688384) 30 false,Gate.mk (Form.mk 2459089476697906 1014454095446016) 34 true,Gate.mk (Form.mk 900545462578 371504185344) 21 true,Gate.mk (Form.mk 45538694009650 18786186952704) 33 true,Gate.mk (Form.mk 66707071282 27518828544) 22 false,Gate.mk (Form.mk 93701016370 38654705664) 32 true]
private def case18 : Case where
  residue := 43
  period := 81
  offset := 70814
  source := source18
  selected := gate18
  sides := sides18
  positive := by decide
  precise := by decide
  safe := by decide +kernel
  links := by decide +kernel
  budget := by decide +kernel
  source_base := by decide +kernel
  source_stride := by decide +kernel
  child_base := by decide +kernel
  child_stride := by decide +kernel

-- Original fixed book: b41472_13490; no receipt, clock or direction changed.
private def source19 : Form := Form.mk 27773074 11943936
private def gate19 : Gate := Gate.mk (Form.mk 15622354 6718464) 10 false
private def sides19 : List Gate := [Gate.mk (Form.mk 75839007538 32614907904) 27 true,Gate.mk (Form.mk 2157198439474 927712935936) 35 true,Gate.mk (Form.mk 719066147122 309237645312) 35 true]
private def case19 : Case where
  residue := 54
  period := 81
  offset := 88614
  source := source19
  selected := gate19
  sides := sides19
  positive := by decide
  precise := by decide
  safe := by decide +kernel
  links := by decide +kernel
  budget := by decide +kernel
  source_base := by decide +kernel
  source_stride := by decide +kernel
  child_base := by decide +kernel
  child_stride := by decide +kernel

-- Original fixed book: b41472_41138; no receipt, clock or direction changed.
private def source20 : Form := Form.mk 23791762 11943936
private def gate20 : Gate := Gate.mk (Form.mk 13382866 6718464) 10 false
private def sides20 : List Gate := [Gate.mk (Form.mk 146176586290 73383542784) 25 true,Gate.mk (Form.mk 519738974002 260919263232) 30 true,Gate.mk (Form.mk 153996733234 77309411328) 33 true]
private def case20 : Case where
  residue := 0
  period := 81
  offset := 1233
  source := source20
  selected := gate20
  sides := sides20
  positive := by decide
  precise := by decide
  safe := by decide +kernel
  links := by decide +kernel
  budget := by decide +kernel
  source_base := by decide +kernel
  source_stride := by decide +kernel
  child_base := by decide +kernel
  child_stride := by decide +kernel

-- Original fixed book: b124416_73906; no receipt, clock or direction changed.
private def source21 : Form := Form.mk 92948626 35831808
private def gate21 : Gate := Gate.mk (Form.mk 52283602 20155392) 10 false
private def sides21 : List Gate := [Gate.mk (Form.mk 109646660800306 42268920643584) 31 false,Gate.mk (Form.mk 21658599663922 8349416423424) 35 true,Gate.mk (Form.mk 10829299834162 4174708211712) 34 false,Gate.mk (Form.mk 986819947388722 380420285792256) 31 false,Gate.mk (Form.mk 1665258661218610 641959232274432) 27 true,Gate.mk (Form.mk 2631519859700530 1014454095446016) 34 false,Gate.mk (Form.mk 3045740578354 1174136684544) 29 true,Gate.mk (Form.mk 802170358066 309237645312) 35 true]
private def case21 : Case where
  residue := 74
  period := 243
  offset := 40324
  source := source21
  selected := gate21
  sides := sides21
  positive := by decide
  precise := by decide
  safe := by decide +kernel
  links := by decide +kernel
  budget := by decide +kernel
  source_base := by decide +kernel
  source_stride := by decide +kernel
  child_base := by decide +kernel
  child_stride := by decide +kernel

open private Form Gate Form.mk Form.constant Form.slope Gate.mk Gate.form Gate.clocks Gate.backwards Q value endpoint upper connects Gate.entry Gate.exit
  from Collatz.Community.Ledger.Row314NonseedQuarterTransfer
set_option maxRecDepth 40000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 2048

-- Original fixed book: b124416_115378; no receipt, clock or direction changed.
private def source22 : Form := Form.mk 104892562 35831808
private def gate22 : Gate := Gate.mk (Form.mk 59002066 20155392) 10 false
private def sides22 : List Gate := [Gate.mk (Form.mk 452624785714 154618822656) 34 true]
private def case22 : Case where
  residue := 236
  period := 243
  offset := 127705
  source := source22
  selected := gate22
  sides := sides22
  positive := by decide
  precise := by decide
  safe := by decide +kernel
  links := by decide +kernel
  budget := by decide +kernel
  source_base := by decide +kernel
  source_stride := by decide +kernel
  child_base := by decide +kernel
  child_stride := by decide +kernel

-- Original fixed book: b124416_89266; no receipt, clock or direction changed.
private def source23 : Form := Form.mk 97372306 35831808
private def gate23 : Gate := Gate.mk (Form.mk 54771922 20155392) 10 false
private def sides23 : List Gate := [Gate.mk (Form.mk 8508521935666 3131031158784) 32 false,Gate.mk (Form.mk 612613579371058 225434243432448) 35 true,Gate.mk (Form.mk 229730092259122 84537841287168) 32 false,Gate.mk (Form.mk 57432523064626 21134460321792) 30 false,Gate.mk (Form.mk 918920368991026 338151365148672) 34 false,Gate.mk (Form.mk 102102263221042 37572373905408) 34 false,Gate.mk (Form.mk 327096166500658 120367356051456) 23 false,Gate.mk (Form.mk 13956103104028210 5135673858195456) 30 false,Gate.mk (Form.mk 16540566641809714 6086724572676096) 35 true,Gate.mk (Form.mk 1550678122669618 570630428688384) 30 false,Gate.mk (Form.mk 5513522213928754 2028908190892032) 35 false,Gate.mk (Form.mk 8270283320893234 3043362286338048) 34 true,Gate.mk (Form.mk 1744512888001330 641959232274432) 27 true,Gate.mk (Form.mk 2127130483762 782757789696) 30 true,Gate.mk (Form.mk 840347845426 309237645312) 35 false,Gate.mk (Form.mk 420173922610 154618822656) 34 false]
private def case23 : Case where
  residue := 215
  period := 243
  offset := 116378
  source := source23
  selected := gate23
  sides := sides23
  positive := by decide
  precise := by decide
  safe := by decide +kernel
  links := by decide +kernel
  budget := by decide +kernel
  source_base := by decide +kernel
  source_stride := by decide +kernel
  child_base := by decide +kernel
  child_stride := by decide +kernel

-- Original fixed book: b124416_20146; no receipt, clock or direction changed.
private def source24 : Form := Form.mk 41633938 35831808
private def gate24 : Gate := Gate.mk (Form.mk 23419090 20155392) 10 false
private def sides24 : List Gate := [Gate.mk (Form.mk 44913938482 38654705664) 32 true]
private def case24 : Case where
  residue := 188
  period := 243
  offset := 101816
  source := source24
  selected := gate24
  sides := sides24
  positive := by decide
  precise := by decide
  safe := by decide +kernel
  links := by decide +kernel
  budget := by decide +kernel
  source_base := by decide +kernel
  source_stride := by decide +kernel
  child_base := by decide +kernel
  child_stride := by decide +kernel

-- Original fixed book: b124416_33970; no receipt, clock or direction changed.
private def source25 : Form := Form.mk 45615250 35831808
private def gate25 : Gate := Gate.mk (Form.mk 25658578 20155392) 10 false
private def sides25 : List Gate := [Gate.mk (Form.mk 147626716978 115964116992) 32 false,Gate.mk (Form.mk 105097535794 82556485632) 22 false,Gate.mk (Form.mk 98417811250 77309411328) 33 true]
private def case25 : Case where
  residue := 242
  period := 243
  offset := 130943
  source := source25
  selected := gate25
  sides := sides25
  positive := by decide
  precise := by decide
  safe := by decide +kernel
  links := by decide +kernel
  budget := by decide +kernel
  source_base := by decide +kernel
  source_stride := by decide +kernel
  child_base := by decide +kernel
  child_stride := by decide +kernel

-- Original fixed book: b124416_44722; no receipt, clock or direction changed.
private def source26 : Form := Form.mk 84543634 35831808
private def gate26 : Gate := Gate.mk (Form.mk 47555794 20155392) 10 false
private def sides26 : List Gate := [Gate.mk (Form.mk 1038872171314 440301256704) 26 false,Gate.mk (Form.mk 29550141761842 12524124635136) 34 false,Gate.mk (Form.mk 88650425281330 37572373905408) 34 false,Gate.mk (Form.mk 132975637922098 56358560858112) 33 true,Gate.mk (Form.mk 59100283526194 25048249270272) 35 true,Gate.mk (Form.mk 364816564786 154618822656) 34 true,Gate.mk (Form.mk 91204141618 38654705664) 32 false]
private def case26 : Case where
  residue := 122
  period := 243
  offset := 66215
  source := source26
  selected := gate26
  sides := sides26
  positive := by decide
  precise := by decide
  safe := by decide +kernel
  links := by decide +kernel
  budget := by decide +kernel
  source_base := by decide +kernel
  source_stride := by decide +kernel
  child_base := by decide +kernel
  child_stride := by decide +kernel

-- Original fixed book: b124416_86194; no receipt, clock or direction changed.
private def source27 : Form := Form.mk 96487570 35831808
private def gate27 : Gate := Gate.mk (Form.mk 54274258 20155392) 10 false
private def sides27 : List Gate := [Gate.mk (Form.mk 416356173874 154618822656) 34 true,Gate.mk (Form.mk 832712347954 309237645312) 35 true]
private def case27 : Case where
  residue := 41
  period := 243
  offset := 22524
  source := source27
  selected := gate27
  sides := sides27
  positive := by decide
  precise := by decide
  safe := by decide +kernel
  links := by decide +kernel
  budget := by decide +kernel
  source_base := by decide +kernel
  source_stride := by decide +kernel
  child_base := by decide +kernel
  child_stride := by decide +kernel

-- Original fixed book: b124416_113842; no receipt, clock or direction changed.
private def source28 : Form := Form.mk 104450194 35831808
private def gate28 : Gate := Gate.mk (Form.mk 58753234 20155392) 10 false
private def sides28 : List Gate := [Gate.mk (Form.mk 641741992498 220150628352) 25 true,Gate.mk (Form.mk 450715912498 154618822656) 34 true,Gate.mk (Form.mk 901431825202 309237645312) 35 true]
private def case28 : Case where
  residue := 149
  period := 243
  offset := 80778
  source := source28
  selected := gate28
  sides := sides28
  positive := by decide
  precise := by decide
  safe := by decide +kernel
  links := by decide +kernel
  budget := by decide +kernel
  source_base := by decide +kernel
  source_stride := by decide +kernel
  child_base := by decide +kernel
  child_stride := by decide +kernel

-- Original fixed book: b124416_32946; no receipt, clock or direction changed.
private def source29 : Form := Form.mk 81152146 35831808
private def gate29 : Gate := Gate.mk (Form.mk 45648082 20155392) 10 false
private def sides29 : List Gate := [Gate.mk (Form.mk 3151636763698 1391569403904) 34 false,Gate.mk (Form.mk 87545465650 38654705664) 32 true,Gate.mk (Form.mk 175090931506 77309411328) 33 true]
private def case29 : Case where
  residue := 22
  period := 243
  offset := 12276
  source := source29
  selected := gate29
  sides := sides29
  positive := by decide
  precise := by decide
  safe := by decide +kernel
  links := by decide +kernel
  budget := by decide +kernel
  source_base := by decide +kernel
  source_stride := by decide +kernel
  child_base := by decide +kernel
  child_stride := by decide +kernel

-- Original fixed book: b124416_9906; no receipt, clock or direction changed.
private def source30 : Form := Form.mk 74516626 35831808
private def gate30 : Gate := Gate.mk (Form.mk 41915602 20155392) 10 false
private def sides30 : List Gate := [Gate.mk (Form.mk 542613509938 260919263232) 30 false,Gate.mk (Form.mk 52090896941362 25048249270272) 35 false,Gate.mk (Form.mk 296673936486706 142657607172096) 28 false,Gate.mk (Form.mk 18987131935150642 9130086859014144) 34 false,Gate.mk (Form.mk 1582260994595890 760840571584512) 32 true,Gate.mk (Form.mk 3164521989191986 1521681143169024) 33 true,Gate.mk (Form.mk 43951694293810 21134460321792) 30 false,Gate.mk (Form.mk 2002549071262258 962938848411648) 26 true,Gate.mk (Form.mk 6329043978310450 3043362286338048) 34 true,Gate.mk (Form.mk 321548746546 154618822656) 34 true]
private def case30 : Case where
  residue := 175
  period := 243
  offset := 94803
  source := source30
  selected := gate30
  sides := sides30
  positive := by decide
  precise := by decide
  safe := by decide +kernel
  links := by decide +kernel
  budget := by decide +kernel
  source_base := by decide +kernel
  source_stride := by decide +kernel
  child_base := by decide +kernel
  child_stride := by decide +kernel

-- Original fixed book: b124416_51378; no receipt, clock or direction changed.
private def source31 : Form := Form.mk 86460562 35831808
private def gate31 : Gate := Gate.mk (Form.mk 48634066 20155392) 10 false
private def sides31 : List Gate := [Gate.mk (Form.mk 746176709170 309237645312) 35 false]
private def case31 : Case where
  residue := 94
  period := 243
  offset := 51112
  source := source31
  selected := gate31
  sides := sides31
  positive := by decide
  precise := by decide
  safe := by decide +kernel
  links := by decide +kernel
  budget := by decide +kernel
  source_base := by decide +kernel
  source_stride := by decide +kernel
  child_base := by decide +kernel
  child_stride := by decide +kernel

-- Original fixed book: b124416_65202; no receipt, clock or direction changed.
private def source32 : Form := Form.mk 90441874 35831808
private def gate32 : Gate := Gate.mk (Form.mk 50873554 20155392) 10 false
private def sides32 : List Gate := [Gate.mk (Form.mk 658577626930 260919263232) 30 false,Gate.mk (Form.mk 439051751218 173946175488) 31 true,Gate.mk (Form.mk 208378077490 82556485632) 22 true,Gate.mk (Form.mk 390268223794 154618822656) 34 true]
private def case32 : Case where
  residue := 148
  period := 243
  offset := 80239
  source := source32
  selected := gate32
  sides := sides32
  positive := by decide
  precise := by decide
  safe := by decide +kernel
  links := by decide +kernel
  budget := by decide +kernel
  source_base := by decide +kernel
  source_stride := by decide +kernel
  child_base := by decide +kernel
  child_stride := by decide +kernel

open private Form Gate Form.mk Form.constant Form.slope Gate.mk Gate.form Gate.clocks Gate.backwards Q value endpoint upper connects Gate.entry Gate.exit
  from Collatz.Community.Ledger.Row314NonseedQuarterTransfer
set_option maxRecDepth 40000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 2048

-- Original fixed book: b124416_106674; no receipt, clock or direction changed.
private def source33 : Form := Form.mk 102385810 35831808
private def gate33 : Gate := Gate.mk (Form.mk 57592018 20155392) 10 false
private def sides33 : List Gate := [Gate.mk (Form.mk 629058417202 220150628352) 25 true,Gate.mk (Form.mk 8946608601394 3131031158784) 32 true,Gate.mk (Form.mk 35786434406194 12524124635136) 34 true,Gate.mk (Form.mk 110451958066 38654705664) 32 true]
private def case33 : Case where
  residue := 67
  period := 243
  offset := 36548
  source := source33
  selected := gate33
  sides := sides33
  positive := by decide
  precise := by decide
  safe := by decide +kernel
  links := by decide +kernel
  budget := by decide +kernel
  source_base := by decide +kernel
  source_stride := by decide +kernel
  child_base := by decide +kernel
  child_stride := by decide +kernel

-- Original fixed book: b124416_79026; no receipt, clock or direction changed.
private def source34 : Form := Form.mk 94423186 35831808
private def gate34 : Gate := Gate.mk (Form.mk 53113042 20155392) 10 false
private def sides34 : List Gate := [Gate.mk (Form.mk 687568656178 260919263232) 30 false,Gate.mk (Form.mk 458379104050 173946175488) 31 true,Gate.mk (Form.mk 217551020338 82556485632) 22 true,Gate.mk (Form.mk 22002197024818 8349416423424) 35 false,Gate.mk (Form.mk 74257414960690 28179280429056) 32 false,Gate.mk (Form.mk 326326530610 123834728448) 21 true,Gate.mk (Form.mk 445544489926450 169075682574336) 33 false,Gate.mk (Form.mk 66006591100210 25048249270272) 35 true,Gate.mk (Form.mk 814896186418 309237645312) 35 true,Gate.mk (Form.mk 24752471689522 9393093476352) 32 false,Gate.mk (Form.mk 12376235844658 4696546738176) 31 false,Gate.mk (Form.mk 2673266942446642 1014454095446016) 34 true,Gate.mk (Form.mk 211459592127538 80244904034304) 24 true,Gate.mk (Form.mk 1833516421426 695784701952) 33 true,Gate.mk (Form.mk 2444688561970 927712935936) 35 true]
private def case34 : Case where
  residue := 202
  period := 243
  offset := 109366
  source := source34
  selected := gate34
  sides := sides34
  positive := by decide
  precise := by decide
  safe := by decide +kernel
  links := by decide +kernel
  budget := by decide +kernel
  source_base := by decide +kernel
  source_stride := by decide +kernel
  child_base := by decide +kernel
  child_stride := by decide +kernel

-- Original fixed book: b124416_20658; no receipt, clock or direction changed.
private def source35 : Form := Form.mk 77613202 35831808
private def gate35 : Gate := Gate.mk (Form.mk 43657426 20155392) 10 false
private def sides35 : List Gate := [Gate.mk (Form.mk 2260648359730 1043677052928) 32 false,Gate.mk (Form.mk 2543229404722 1174136684544) 29 false,Gate.mk (Form.mk 2197350205682482 1014454095446016) 34 true,Gate.mk (Form.mk 309002372674354 142657607172096) 28 false,Gate.mk (Form.mk 732450068561458 338151365148672) 34 false,Gate.mk (Form.mk 412003163565874 190210142896128) 30 true,Gate.mk (Form.mk 81383340943666 37572373905408) 34 false,Gate.mk (Form.mk 4394700410964274 2028908190892032) 35 false,Gate.mk (Form.mk 162766681887538 75144747810816) 35 true,Gate.mk (Form.mk 1130324179762 521838526464) 31 false,Gate.mk (Form.mk 167455434034 77309411328) 33 true]
private def case35 : Case where
  residue := 55
  period := 243
  offset := 30076
  source := source35
  selected := gate35
  sides := sides35
  positive := by decide
  precise := by decide
  safe := by decide +kernel
  links := by decide +kernel
  budget := by decide +kernel
  source_base := by decide +kernel
  source_stride := by decide +kernel
  child_base := by decide +kernel
  child_stride := by decide +kernel

-- Original fixed book: b124416_103602; no receipt, clock or direction changed.
private def source36 : Form := Form.mk 101501074 35831808
private def gate36 : Gate := Gate.mk (Form.mk 57094354 20155392) 10 false
private def sides36 : List Gate := [Gate.mk (Form.mk 119735538978610 42268920643584) 31 false,Gate.mk (Form.mk 739108265266 260919263232) 30 false,Gate.mk (Form.mk 319294770596146 112717121716224) 34 true,Gate.mk (Form.mk 875980166194 309237645312) 35 true]
private def case36 : Case where
  residue := 136
  period := 243
  offset := 73766
  source := source36
  selected := gate36
  sides := sides36
  positive := by decide
  precise := by decide
  safe := by decide +kernel
  links := by decide +kernel
  budget := by decide +kernel
  source_base := by decide +kernel
  source_stride := by decide +kernel
  child_base := by decide +kernel
  child_stride := by decide +kernel

-- Original fixed book: b124416_75954; no receipt, clock or direction changed.
private def source37 : Form := Form.mk 57706642 35831808
private def gate37 : Gate := Gate.mk (Form.mk 32459986 20155392) 10 false
private def sides37 : List Gate := [Gate.mk (Form.mk 7781610034 4831838208) 29 true]
private def case37 : Case where
  residue := 28
  period := 243
  offset := 15513
  source := source37
  selected := gate37
  sides := sides37
  positive := by decide
  precise := by decide
  safe := by decide +kernel
  links := by decide +kernel
  budget := by decide +kernel
  source_base := by decide +kernel
  source_stride := by decide +kernel
  child_base := by decide +kernel
  child_stride := by decide +kernel

-- Original fixed book: b124416_31410; no receipt, clock or direction changed.
private def source38 : Form := Form.mk 80709778 35831808
private def gate38 : Gate := Gate.mk (Form.mk 45399250 20155392) 10 false
private def sides38 : List Gate := [Gate.mk (Form.mk 495880876594 220150628352) 25 true,Gate.mk (Form.mk 7052528023858 3131031158784) 32 true,Gate.mk (Form.mk 28210112096050 12524124635136) 34 true,Gate.mk (Form.mk 696545977906 309237645312) 35 false,Gate.mk (Form.mk 126945504511282 56358560858112) 33 false,Gate.mk (Form.mk 3526264014130 1565515579392) 31 false,Gate.mk (Form.mk 146927667250 65229815808) 28 true,Gate.mk (Form.mk 107110269466930 47552535724032) 28 false,Gate.mk (Form.mk 6268913805106 2783138807808) 35 true,Gate.mk (Form.mk 174136494898 77309411328) 33 true]
private def case38 : Case where
  residue := 178
  period := 243
  offset := 96421
  source := source38
  selected := gate38
  sides := sides38
  positive := by decide
  precise := by decide
  safe := by decide +kernel
  links := by decide +kernel
  budget := by decide +kernel
  source_base := by decide +kernel
  source_stride := by decide +kernel
  child_base := by decide +kernel
  child_stride := by decide +kernel

-- Original fixed book: b124416_114354; no receipt, clock or direction changed.
private def source39 : Form := Form.mk 104597650 35831808
private def gate39 : Gate := Gate.mk (Form.mk 58836178 20155392) 10 false
private def sides39 : List Gate := [Gate.mk (Form.mk 123388408663858 42268920643584) 31 false,Gate.mk (Form.mk 12186509497138 4174708211712) 34 false,Gate.mk (Form.mk 329035756423474 112717121716224) 34 true,Gate.mk (Form.mk 2570591846962 880602513408) 27 false,Gate.mk (Form.mk 2220991355731762 760840571584512) 32 false,Gate.mk (Form.mk 14991691651183666 5135673858195456) 30 false,Gate.mk (Form.mk 416435879199538 142657607172096) 28 true,Gate.mk (Form.mk 658071512810290 225434243432448) 35 false,Gate.mk (Form.mk 451352203570 154618822656) 34 true]
private def case39 : Case where
  residue := 16
  period := 243
  offset := 9039
  source := source39
  selected := gate39
  sides := sides39
  positive := by decide
  precise := by decide
  safe := by decide +kernel
  links := by decide +kernel
  budget := by decide +kernel
  source_base := by decide +kernel
  source_stride := by decide +kernel
  child_base := by decide +kernel
  child_stride := by decide +kernel

-- Original fixed book: b124416_8370; no receipt, clock or direction changed.
private def source40 : Form := Form.mk 38242450 35831808
private def gate40 : Gate := Gate.mk (Form.mk 21511378 20155392) 10 false
private def sides40 : List Gate := [Gate.mk (Form.mk 41255262514 38654705664) 32 false]
private def case40 : Case where
  residue := 88
  period := 243
  offset := 47877
  source := source40
  selected := gate40
  sides := sides40
  positive := by decide
  precise := by decide
  safe := by decide +kernel
  links := by decide +kernel
  budget := by decide +kernel
  source_base := by decide +kernel
  source_stride := by decide +kernel
  child_base := by decide +kernel
  child_stride := by decide +kernel

-- Original fixed book: b124416_49842; no receipt, clock or direction changed.
private def source41 : Form := Form.mk 86018194 35831808
private def gate41 : Gate := Gate.mk (Form.mk 48385234 20155392) 10 false
private def sides41 : List Gate := [Gate.mk (Form.mk 626365372978 260919263232) 30 false,Gate.mk (Form.mk 2227076881714 927712935936) 35 false,Gate.mk (Form.mk 2675509903666 1114512556032) 21 true,Gate.mk (Form.mk 135294920561458 56358560858112) 33 true,Gate.mk (Form.mk 198185918770 82556485632) 22 false,Gate.mk (Form.mk 180393227352370 75144747810816) 35 false,Gate.mk (Form.mk 14611851415544626 6086724572676096) 35 true,Gate.mk (Form.mk 2739722140415026 1141260857376768) 31 true,Gate.mk (Form.mk 770546851992370 320979616137216) 26 true,Gate.mk (Form.mk 16911865064242 7044820107264) 30 false,Gate.mk (Form.mk 28538772295474 11888133931008) 26 false,Gate.mk (Form.mk 270589841024050 112717121716224) 34 false,Gate.mk (Form.mk 4870617138385714 2028908190892032) 35 false,Gate.mk (Form.mk 456620356723762 190210142896128) 30 true,Gate.mk (Form.mk 171232633771570 71328803586048) 27 true,Gate.mk (Form.mk 27739686670995250 11555266180939776) 28 false,Gate.mk (Form.mk 270589841021746 112717121716224) 34 true,Gate.mk (Form.mk 15032768944690 6262062317568) 33 false,Gate.mk (Form.mk 371179480114 154618822656) 34 true]
private def case41 : Case where
  residue := 7
  period := 243
  offset := 4185
  source := source41
  selected := gate41
  sides := sides41
  positive := by decide
  precise := by decide
  safe := by decide +kernel
  links := by decide +kernel
  budget := by decide +kernel
  source_base := by decide +kernel
  source_stride := by decide +kernel
  child_base := by decide +kernel
  child_stride := by decide +kernel

-- Original fixed book: b124416_77490; no receipt, clock or direction changed.
private def source42 : Form := Form.mk 93980818 35831808
private def gate42 : Gate := Gate.mk (Form.mk 52864210 20155392) 10 false
private def sides42 : List Gate := [Gate.mk (Form.mk 405539218738 154618822656) 34 true]
private def case42 : Case where
  residue := 115
  period := 243
  offset := 62439
  source := source42
  selected := gate42
  sides := sides42
  positive := by decide
  precise := by decide
  safe := by decide +kernel
  links := by decide +kernel
  budget := by decide +kernel
  source_base := by decide +kernel
  source_stride := by decide +kernel
  child_base := by decide +kernel
  child_stride := by decide +kernel

-- Original fixed book: b124416_27314; no receipt, clock or direction changed.
private def source43 : Form := Form.mk 79530130 35831808
private def gate43 : Gate := Gate.mk (Form.mk 44735698 20155392) 10 false
private def sides43 : List Gate := [Gate.mk (Form.mk 217170275122 97844723712) 27 true,Gate.mk (Form.mk 343182656818 154618822656) 34 true]
private def case43 : Case where
  residue := 27
  period := 243
  offset := 14973
  source := source43
  selected := gate43
  sides := sides43
  positive := by decide
  precise := by decide
  safe := by decide +kernel
  links := by decide +kernel
  budget := by decide +kernel
  source_base := by decide +kernel
  source_stride := by decide +kernel
  child_base := by decide +kernel
  child_stride := by decide +kernel

open private Form Gate Form.mk Form.constant Form.slope Gate.mk Gate.form Gate.clocks Gate.backwards value from Collatz.Community.Ledger.Row314NonseedQuarterTransfer
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

private def sidePriceCheck (g : Gate) : Bool := decide
  ((Form.constant (Gate.form g))%2304=2098 ∧ (Form.slope (Gate.form g))%2304=0 ∧
    Avoids (Form.constant (Gate.form g)) (Form.slope (Gate.form g)) 9437184 6010930)

private structure PricedCase extends Case where
  own_class : (Form.constant (Gate.form selected))%576=82 ∧ (Form.slope (Gate.form selected))%576=0
  sides_class : sides.all sidePriceCheck=true

private theorem priced_case_paid {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    {R S A X : ℕ → Prop} {G : ℕ → ℕ} {L : ℕ}
    (r : PricedCase) (k : ℕ)
    (donors : ∀ g∈r.sides, A (value (Gate.form g) (parameter r.toCase k)))
    (below : ∀ d : ℕ, 0<d → d%9=1 →
      Row314TwoFamilyPrice.weight R S A X G L d < Row314TwoFamilyPrice.weight R S A X G L (child r.toCase k) →
      (P d ↔ P (9*d-1))) :
    P (child r.toCase k) ↔ P (9*child r.toCase k-1) := by
  apply case_paid inv r.toCase k _ _ below
  · apply own_floor
    unfold child
    omega
  · intro d mem
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp mem
    have cert := of_decide_eq_true (List.all_eq_true.mp r.sides_class g hg)
    change (Form.constant (Gate.form g))%2304=2098 ∧ (Form.slope (Gate.form g))%2304=0 ∧
      Avoids (Form.constant (Gate.form g)) (Form.slope (Gate.form g)) 9437184 6010930 at cert
    obtain ⟨row,flat,exception⟩ := cert
    exact le_of_eq (five_fee
      (congruent_at row flat _) (avoids_at exception _) (donors g hg))

set_option maxRecDepth 40000
set_option maxHeartbeats 2000000
private def priced0 : PricedCase where
  toCase := case0
  own_class := by decide +kernel
  sides_class := by decide +kernel

private def priced1 : PricedCase where
  toCase := case1
  own_class := by decide +kernel
  sides_class := by decide +kernel

private def priced2 : PricedCase where
  toCase := case2
  own_class := by decide +kernel
  sides_class := by decide +kernel

private def priced3 : PricedCase where
  toCase := case3
  own_class := by decide +kernel
  sides_class := by decide +kernel

private def priced4 : PricedCase where
  toCase := case4
  own_class := by decide +kernel
  sides_class := by decide +kernel

private def priced5 : PricedCase where
  toCase := case5
  own_class := by decide +kernel
  sides_class := by decide +kernel

private def priced6 : PricedCase where
  toCase := case6
  own_class := by decide +kernel
  sides_class := by decide +kernel

private def priced7 : PricedCase where
  toCase := case7
  own_class := by decide +kernel
  sides_class := by decide +kernel

private def priced8 : PricedCase where
  toCase := case8
  own_class := by decide +kernel
  sides_class := by decide +kernel

private def priced9 : PricedCase where
  toCase := case9
  own_class := by decide +kernel
  sides_class := by decide +kernel

private def priced10 : PricedCase where
  toCase := case10
  own_class := by decide +kernel
  sides_class := by decide +kernel

private def priced11 : PricedCase where
  toCase := case11
  own_class := by decide +kernel
  sides_class := by decide +kernel

private def priced12 : PricedCase where
  toCase := case12
  own_class := by decide +kernel
  sides_class := by decide +kernel

private def priced13 : PricedCase where
  toCase := case13
  own_class := by decide +kernel
  sides_class := by decide +kernel

private def priced14 : PricedCase where
  toCase := case14
  own_class := by decide +kernel
  sides_class := by decide +kernel

private def priced15 : PricedCase where
  toCase := case15
  own_class := by decide +kernel
  sides_class := by decide +kernel

private def priced16 : PricedCase where
  toCase := case16
  own_class := by decide +kernel
  sides_class := by decide +kernel

private def priced17 : PricedCase where
  toCase := case17
  own_class := by decide +kernel
  sides_class := by decide +kernel

private def priced18 : PricedCase where
  toCase := case18
  own_class := by decide +kernel
  sides_class := by decide +kernel

private def priced19 : PricedCase where
  toCase := case19
  own_class := by decide +kernel
  sides_class := by decide +kernel

private def priced20 : PricedCase where
  toCase := case20
  own_class := by decide +kernel
  sides_class := by decide +kernel

private def priced21 : PricedCase where
  toCase := case21
  own_class := by decide +kernel
  sides_class := by decide +kernel

private def priced22 : PricedCase where
  toCase := case22
  own_class := by decide +kernel
  sides_class := by decide +kernel

private def priced23 : PricedCase where
  toCase := case23
  own_class := by decide +kernel
  sides_class := by decide +kernel

private def priced24 : PricedCase where
  toCase := case24
  own_class := by decide +kernel
  sides_class := by decide +kernel

private def priced25 : PricedCase where
  toCase := case25
  own_class := by decide +kernel
  sides_class := by decide +kernel

private def priced26 : PricedCase where
  toCase := case26
  own_class := by decide +kernel
  sides_class := by decide +kernel

private def priced27 : PricedCase where
  toCase := case27
  own_class := by decide +kernel
  sides_class := by decide +kernel

private def priced28 : PricedCase where
  toCase := case28
  own_class := by decide +kernel
  sides_class := by decide +kernel

private def priced29 : PricedCase where
  toCase := case29
  own_class := by decide +kernel
  sides_class := by decide +kernel

private def priced30 : PricedCase where
  toCase := case30
  own_class := by decide +kernel
  sides_class := by decide +kernel

private def priced31 : PricedCase where
  toCase := case31
  own_class := by decide +kernel
  sides_class := by decide +kernel

private def priced32 : PricedCase where
  toCase := case32
  own_class := by decide +kernel
  sides_class := by decide +kernel

private def priced33 : PricedCase where
  toCase := case33
  own_class := by decide +kernel
  sides_class := by decide +kernel

private def priced34 : PricedCase where
  toCase := case34
  own_class := by decide +kernel
  sides_class := by decide +kernel

private def priced35 : PricedCase where
  toCase := case35
  own_class := by decide +kernel
  sides_class := by decide +kernel

private def priced36 : PricedCase where
  toCase := case36
  own_class := by decide +kernel
  sides_class := by decide +kernel

private def priced37 : PricedCase where
  toCase := case37
  own_class := by decide +kernel
  sides_class := by decide +kernel

private def priced38 : PricedCase where
  toCase := case38
  own_class := by decide +kernel
  sides_class := by decide +kernel

private def priced39 : PricedCase where
  toCase := case39
  own_class := by decide +kernel
  sides_class := by decide +kernel

private def priced40 : PricedCase where
  toCase := case40
  own_class := by decide +kernel
  sides_class := by decide +kernel

private def priced41 : PricedCase where
  toCase := case41
  own_class := by decide +kernel
  sides_class := by decide +kernel

private def priced42 : PricedCase where
  toCase := case42
  own_class := by decide +kernel
  sides_class := by decide +kernel

private def priced43 : PricedCase where
  toCase := case43
  own_class := by decide +kernel
  sides_class := by decide +kernel

private def choose (i : Fin 44) : PricedCase :=
  match i.val with
  | 0 => priced0
  | 1 => priced1
  | 2 => priced2
  | 3 => priced3
  | 4 => priced4
  | 5 => priced5
  | 6 => priced6
  | 7 => priced7
  | 8 => priced8
  | 9 => priced9
  | 10 => priced10
  | 11 => priced11
  | 12 => priced12
  | 13 => priced13
  | 14 => priced14
  | 15 => priced15
  | 16 => priced16
  | 17 => priced17
  | 18 => priced18
  | 19 => priced19
  | 20 => priced20
  | 21 => priced21
  | 22 => priced22
  | 23 => priced23
  | 24 => priced24
  | 25 => priced25
  | 26 => priced26
  | 27 => priced27
  | 28 => priced28
  | 29 => priced29
  | 30 => priced30
  | 31 => priced31
  | 32 => priced32
  | 33 => priced33
  | 34 => priced34
  | 35 => priced35
  | 36 => priced36
  | 37 => priced37
  | 38 => priced38
  | 39 => priced39
  | 40 => priced40
  | 41 => priced41
  | 42 => priced42
  | _ => priced43

private def Covered (s : ℕ) : Prop :=
    s%9 ∈ [3,6] ∨
    s%27 ∈ [2,9,17,18,19,23,25] ∨
    s%81 ∈ [0,1,5,14,32,35,37,38,43,54,59,65] ∨
    s%243 ∈ [7,16,22,27,28,41,55,67,74,88,94,115,122,136,148,149,175,178,188,202,215,236,242]

private theorem address_of_covered (s : ℕ) (covered : Covered s) :
    ∃ i : Fin 44, ∃ k : ℕ, s=(choose i).residue+(choose i).period*k := by
  rcases covered with h9 | h27 | h81 | h243
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h9
    rcases h9 with h0 | h1
    · refine ⟨⟨1,by decide⟩,s/9,?_⟩
      change s=3+9*(s/9)
      omega
    · refine ⟨⟨0,by decide⟩,s/9,?_⟩
      change s=6+9*(s/9)
      omega
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h27
    rcases h27 with h0 | h1 | h2 | h3 | h4 | h5 | h6
    · refine ⟨⟨2,by decide⟩,s/27,?_⟩
      change s=2+27*(s/27)
      omega
    · refine ⟨⟨8,by decide⟩,s/27,?_⟩
      change s=9+27*(s/27)
      omega
    · refine ⟨⟨3,by decide⟩,s/27,?_⟩
      change s=17+27*(s/27)
      omega
    · refine ⟨⟨7,by decide⟩,s/27,?_⟩
      change s=18+27*(s/27)
      omega
    · refine ⟨⟨5,by decide⟩,s/27,?_⟩
      change s=19+27*(s/27)
      omega
    · refine ⟨⟨4,by decide⟩,s/27,?_⟩
      change s=23+27*(s/27)
      omega
    · refine ⟨⟨6,by decide⟩,s/27,?_⟩
      change s=25+27*(s/27)
      omega
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h81
    rcases h81 with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11
    · refine ⟨⟨20,by decide⟩,s/81,?_⟩
      change s=0+81*(s/81)
      omega
    · refine ⟨⟨17,by decide⟩,s/81,?_⟩
      change s=1+81*(s/81)
      omega
    · refine ⟨⟨15,by decide⟩,s/81,?_⟩
      change s=5+81*(s/81)
      omega
    · refine ⟨⟨12,by decide⟩,s/81,?_⟩
      change s=14+81*(s/81)
      omega
    · refine ⟨⟨14,by decide⟩,s/81,?_⟩
      change s=32+81*(s/81)
      omega
    · refine ⟨⟨11,by decide⟩,s/81,?_⟩
      change s=35+81*(s/81)
      omega
    · refine ⟨⟨16,by decide⟩,s/81,?_⟩
      change s=37+81*(s/81)
      omega
    · refine ⟨⟨10,by decide⟩,s/81,?_⟩
      change s=38+81*(s/81)
      omega
    · refine ⟨⟨18,by decide⟩,s/81,?_⟩
      change s=43+81*(s/81)
      omega
    · refine ⟨⟨19,by decide⟩,s/81,?_⟩
      change s=54+81*(s/81)
      omega
    · refine ⟨⟨13,by decide⟩,s/81,?_⟩
      change s=59+81*(s/81)
      omega
    · refine ⟨⟨9,by decide⟩,s/81,?_⟩
      change s=65+81*(s/81)
      omega
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h243
    rcases h243 with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22
    · refine ⟨⟨41,by decide⟩,s/243,?_⟩
      change s=7+243*(s/243)
      omega
    · refine ⟨⟨39,by decide⟩,s/243,?_⟩
      change s=16+243*(s/243)
      omega
    · refine ⟨⟨29,by decide⟩,s/243,?_⟩
      change s=22+243*(s/243)
      omega
    · refine ⟨⟨43,by decide⟩,s/243,?_⟩
      change s=27+243*(s/243)
      omega
    · refine ⟨⟨37,by decide⟩,s/243,?_⟩
      change s=28+243*(s/243)
      omega
    · refine ⟨⟨27,by decide⟩,s/243,?_⟩
      change s=41+243*(s/243)
      omega
    · refine ⟨⟨35,by decide⟩,s/243,?_⟩
      change s=55+243*(s/243)
      omega
    · refine ⟨⟨33,by decide⟩,s/243,?_⟩
      change s=67+243*(s/243)
      omega
    · refine ⟨⟨21,by decide⟩,s/243,?_⟩
      change s=74+243*(s/243)
      omega
    · refine ⟨⟨40,by decide⟩,s/243,?_⟩
      change s=88+243*(s/243)
      omega
    · refine ⟨⟨31,by decide⟩,s/243,?_⟩
      change s=94+243*(s/243)
      omega
    · refine ⟨⟨42,by decide⟩,s/243,?_⟩
      change s=115+243*(s/243)
      omega
    · refine ⟨⟨26,by decide⟩,s/243,?_⟩
      change s=122+243*(s/243)
      omega
    · refine ⟨⟨36,by decide⟩,s/243,?_⟩
      change s=136+243*(s/243)
      omega
    · refine ⟨⟨32,by decide⟩,s/243,?_⟩
      change s=148+243*(s/243)
      omega
    · refine ⟨⟨28,by decide⟩,s/243,?_⟩
      change s=149+243*(s/243)
      omega
    · refine ⟨⟨30,by decide⟩,s/243,?_⟩
      change s=175+243*(s/243)
      omega
    · refine ⟨⟨38,by decide⟩,s/243,?_⟩
      change s=178+243*(s/243)
      omega
    · refine ⟨⟨24,by decide⟩,s/243,?_⟩
      change s=188+243*(s/243)
      omega
    · refine ⟨⟨34,by decide⟩,s/243,?_⟩
      change s=202+243*(s/243)
      omega
    · refine ⟨⟨23,by decide⟩,s/243,?_⟩
      change s=215+243*(s/243)
      omega
    · refine ⟨⟨22,by decide⟩,s/243,?_⟩
      change s=236+243*(s/243)
      omega
    · refine ⟨⟨25,by decide⟩,s/243,?_⟩
      change s=242+243*(s/243)
      omega

open private Form Gate Form.mk Form.constant Form.slope Gate.mk Gate.form Gate.clocks Gate.backwards value from Collatz.Community.Ledger.Row314NonseedQuarterTransfer
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

namespace RegistryBridge
open private found from Collatz.Community.Ledger.Row314JointInteriorCore
private abbrev Receipt := Row314FootInterior.Receipt
private def projectReceipt (r : Receipt) : Gate :=
  Gate.mk (Form.mk r.gate.form.constant r.gate.form.slope) r.gate.clocks r.gate.backwards

private def book (i : Fin 44) : List Receipt :=
  match i.val with
  | 0 => Row314JointInterior.b4608_1202
  | 1 => Row314JointInterior.b4608_2738
  | 2 => Row314JointInterior.b13824_178
  | 3 => Row314JointInterior.b13824_10930
  | 4 => Row314JointInterior.b13824_12466
  | 5 => Row314JointInterior.b13824_11442
  | 6 => Row314JointInterior.b13824_12978
  | 7 => Row314JointInterior.b13824_4274
  | 8 => Row314JointInterior.b13824_8882
  | 9 => Row314JointInterior.b41472_9394
  | 10 => Row314JointInterior.b41472_23218
  | 11 => Row314JointInterior.b41472_1714
  | 12 => Row314JointInterior.b41472_17074
  | 13 => Row314JointInterior.b41472_7858
  | 14 => Row314JointInterior.b41472_21682
  | 15 => Row314JointInterior.b41472_35506
  | 16 => Row314JointInterior.b41472_16050
  | 17 => Row314JointInterior.b41472_6834
  | 18 => Row314JointInterior.b41472_17586
  | 19 => Row314JointInterior.b41472_13490
  | 20 => Row314JointInterior.b41472_41138
  | 21 => Row314JointInterior.b124416_73906
  | 22 => Row314JointInterior.b124416_115378
  | 23 => Row314JointInterior.b124416_89266
  | 24 => Row314JointInterior.b124416_20146
  | 25 => Row314JointInterior.b124416_33970
  | 26 => Row314JointInterior.b124416_44722
  | 27 => Row314JointInterior.b124416_86194
  | 28 => Row314JointInterior.b124416_113842
  | 29 => Row314JointInterior.b124416_32946
  | 30 => Row314JointInterior.b124416_9906
  | 31 => Row314JointInterior.b124416_51378
  | 32 => Row314JointInterior.b124416_65202
  | 33 => Row314JointInterior.b124416_106674
  | 34 => Row314JointInterior.b124416_79026
  | 35 => Row314JointInterior.b124416_20658
  | 36 => Row314JointInterior.b124416_103602
  | 37 => Row314JointInterior.b124416_75954
  | 38 => Row314JointInterior.b124416_31410
  | 39 => Row314JointInterior.b124416_114354
  | 40 => Row314JointInterior.b124416_8370
  | 41 => Row314JointInterior.b124416_49842
  | 42 => Row314JointInterior.b124416_77490
  | _ => Row314JointInterior.b124416_27314

private theorem registered (i : Fin 44) : Row314JointInterior.PathData (book i) := by
  fin_cases i
  · exact Row314JointInterior.PathData.b4608_1202Path
  · exact Row314JointInterior.PathData.b4608_2738Path
  · exact Row314JointInterior.PathData.b13824_178Path
  · exact Row314JointInterior.PathData.b13824_10930Path
  · exact Row314JointInterior.PathData.b13824_12466Path
  · exact Row314JointInterior.PathData.b13824_11442Path
  · exact Row314JointInterior.PathData.b13824_12978Path
  · exact Row314JointInterior.PathData.b13824_4274Path
  · exact Row314JointInterior.PathData.b13824_8882Path
  · exact Row314JointInterior.PathData.b41472_9394Path
  · exact Row314JointInterior.PathData.b41472_23218Path
  · exact Row314JointInterior.PathData.b41472_1714Path
  · exact Row314JointInterior.PathData.b41472_17074Path
  · exact Row314JointInterior.PathData.b41472_7858Path
  · exact Row314JointInterior.PathData.b41472_21682Path
  · exact Row314JointInterior.PathData.b41472_35506Path
  · exact Row314JointInterior.PathData.b41472_16050Path
  · exact Row314JointInterior.PathData.b41472_6834Path
  · exact Row314JointInterior.PathData.b41472_17586Path
  · exact Row314JointInterior.PathData.b41472_13490Path
  · exact Row314JointInterior.PathData.b41472_41138Path
  · exact Row314JointInterior.PathData.b124416_73906Path
  · exact Row314JointInterior.PathData.b124416_115378Path
  · exact Row314JointInterior.PathData.b124416_89266Path
  · exact Row314JointInterior.PathData.b124416_20146Path
  · exact Row314JointInterior.PathData.b124416_33970Path
  · exact Row314JointInterior.PathData.b124416_44722Path
  · exact Row314JointInterior.PathData.b124416_86194Path
  · exact Row314JointInterior.PathData.b124416_113842Path
  · exact Row314JointInterior.PathData.b124416_32946Path
  · exact Row314JointInterior.PathData.b124416_9906Path
  · exact Row314JointInterior.PathData.b124416_51378Path
  · exact Row314JointInterior.PathData.b124416_65202Path
  · exact Row314JointInterior.PathData.b124416_106674Path
  · exact Row314JointInterior.PathData.b124416_79026Path
  · exact Row314JointInterior.PathData.b124416_20658Path
  · exact Row314JointInterior.PathData.b124416_103602Path
  · exact Row314JointInterior.PathData.b124416_75954Path
  · exact Row314JointInterior.PathData.b124416_31410Path
  · exact Row314JointInterior.PathData.b124416_114354Path
  · exact Row314JointInterior.PathData.b124416_8370Path
  · exact Row314JointInterior.PathData.b124416_49842Path
  · exact Row314JointInterior.PathData.b124416_77490Path
  · exact Row314JointInterior.PathData.b124416_27314Path

private theorem original_book (i : Fin 44) :
    (choose i).selected :: (choose i).sides = (book i).map projectReceipt := by
  fin_cases i <;> rfl

private theorem side_donor (i : Fin 44) (k : ℕ) {g : Gate} (mem : g∈(choose i).sides) :
    Row314JointInterior.Donors (value (Gate.form g) (parameter (choose i).toCase k)) := by
  have gm : g∈(book i).map projectReceipt := by
    rw [← original_book]
    exact List.mem_cons_of_mem _ mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp gm
  exact found (registered i) hr (parameter (choose i).toCase k)
end RegistryBridge


private theorem middle_case_paid {P E : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ}
    (r : PricedCase) (k : ℕ)
    (donors : ∀ g∈r.sides,
      Row314LocalizedFootprints.LowDonors (value (Gate.form g) (parameter r.toCase k)))
    (below : TriplingAgreementBelowWith (Row314MiddleRaise.weight E L) P (child r.toCase k)) :
    P (child r.toCase k) ↔ P (9*child r.toCase k-1) := by
  apply case_paid inv r.toCase k _ _ below
  · have prior : 2^30*child r.toCase k ≤
        Row314TwoFamilyIndependentFootprints.weight L (child r.toCase k) := by
      apply own_floor
      unfold child
      omega
    exact prior.trans (Row314MiddleRaise.weight_le E L _)
  · intro d mem
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp mem
    have cert := of_decide_eq_true (List.all_eq_true.mp r.sides_class g hg)
    change (Form.constant (Gate.form g))%2304=2098 ∧ (Form.slope (Gate.form g))%2304=0 ∧
      Avoids (Form.constant (Gate.form g)) (Form.slope (Gate.form g)) 9437184 6010930 at cert
    obtain ⟨row,flat,exception⟩ := cert
    have off : ¬Row314MiddleRaise.Promoted E (value (Gate.form g) (parameter r.toCase k)) :=
      fun hit => hit.2.2.2.1 (Or.inl (donors g hg))
    rw [Row314MiddleRaise.weight_eq off L]
    exact le_of_eq (five_fee
      (congruent_at row flat _) (avoids_at exception _) (donors g hg))

/-- Each listed child is paid at its original caller under the Middle rank.
The actual side donors remain at the floor tariff for every promotion predicate. -/
theorem children_of_middle_below {P E : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ}
    (s : ℕ) (covered : s%9 ∈ [3,6] ∨
    s%27 ∈ [2,9,17,18,19,23,25] ∨
    s%81 ∈ [0,1,5,14,32,35,37,38,43,54,59,65] ∨
    s%243 ∈ [7,16,22,27,28,41,55,67,74,88,94,115,122,136,148,149,175,178,188,202,215,236,242]) :
    let c := 8297248978+10871635968*s
    TriplingAgreementBelowWith (Row314MiddleRaise.weight E L) P c →
      (P c ↔ P (9*c-1)) := by
  dsimp only
  intro below
  obtain ⟨i,k,eq⟩ := address_of_covered s covered
  rw [eq] at below ⊢
  exact middle_case_paid inv (choose i) k
    (fun g mem => Or.inr (Or.inl (RegistryBridge.side_donor i k mem))) below

open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

theorem open_steps_iff_remaining {L : ℕ} (big : 2^77<L) :
    (CollatzConjecture.NoNontrivialCycle ∧ CollatzConjecture.NoDivergentOrbit) ↔
    (∀ h : ℕ,
      ((h%2=0 ∧
        CollatzConjecture.Row314TwoFamilyIndependentFootprints.Shield (82+288*h) ∧
        ¬∃ s : ℕ,
          (s%9 ∈ [3,6] ∨ s%27 ∈ [2,9,17,18,19,23,25] ∨
           s%81 ∈ [0,1,5,14,32,35,37,38,43,54,59,65] ∨
           s%243 ∈ [7,16,22,27,28,41,55,67,74,88,94,115,122,136,148,149,175,178,188,202,215,236,242]) ∧
          82+288*h=8297248978+10871635968*s) ∨
       (h%8=7 ∧ CollatzConjecture.Row314MiddleFootprints.Kept (82+288*h))) →
      h%32768≠20871 →
      ¬CollatzConjecture.Row314CompSixCuts.Six h →
      ¬CollatzConjecture.Row314CommonRank.Paid
        (CollatzConjecture.Row314MiddleFootprints.weight L) h →
      ¬CollatzConjecture.Row314TwoFamilyIndependentFootprints.Checked h →
      CollatzConjecture.TriplingAgreementBelowWith
        (CollatzConjecture.Row314MiddleFootprints.weight L)
        CollatzConjecture.ReachesOne (82+288*h) →
      (CollatzConjecture.ReachesOne (82+288*h) ↔
        CollatzConjecture.ReachesOne (9*(82+288*h)-1))) := by
  classical
  refine (Row314MiddleFootprints.open_steps_iff_remaining big).trans ?_
  constructor
  · intro old h tight sp six paid extra below
    apply old h ?_ sp six paid extra below
    rcases tight with ⟨even,held,_⟩ | five
    · exact Or.inl ⟨even,held⟩
    · exact Or.inr five
  · intro rest h tight sp six paid extra below
    rcases tight with ⟨even,held⟩ | five
    · by_cases member : ∃ s : ℕ, Covered s ∧ 82+288*h=8297248978+10871635968*s
      · obtain ⟨s,covered,eq⟩ := member
        change TriplingAgreementBelowWith (Row314MiddleFootprints.weight L)
          ReachesOne (82+288*h) at below
        change ReachesOne (82+288*h) ↔ ReachesOne (9*(82+288*h)-1)
        rw [eq] at below ⊢
        exact children_of_middle_below invariant s covered below
      · exact rest h (Or.inl ⟨even,held,member⟩) sp six paid extra below
    · exact rest h (Or.inr five) sp six paid extra below

#print axioms children_of_middle_below
#print axioms open_steps_iff_remaining
end CollatzConjecture.Row314MiddleQuarterCriterion
