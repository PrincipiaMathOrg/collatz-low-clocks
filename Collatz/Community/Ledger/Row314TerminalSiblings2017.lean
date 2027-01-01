import Collatz.Community.Ledger.Row314BatchSiblingCircuits
namespace CollatzConjecture.Row314TerminalSiblings2017
open ThreeHeightSixGateCertificates (Form value)
open Row314EnvelopePaths (Claim Edge)
open Row314EnvelopeFootprintBatch (Node Header)
open Row314AffineTerminals (Terminal)
open Row314CompFiveData
set_option maxRecDepth 32000
set_option maxHeartbeats 12000000
private def caller (z : ℕ) := 46310470692076583892370+153177439332441840943104*z
private structure Target where
  form : Form
  p : ℕ
  q : ℕ
  deriving DecidableEq
private def targets : List Target := [
  ⟨⟨38158651998476189074,126214320739011526656⟩,32768,27⟩,
  ⟨⟨67837603552846558354,224381014647131602944⟩,2048,3⟩,
  ⟨⟨8479700444105819794,28047626830891450368⟩,16384,3⟩,
  ⟨⟨40200061364649811090,132966527198300209152⟩,1152,1⟩,
  ⟨⟨180900276140924149906,598349372392350941184⟩,256,1⟩,
  ⟨⟨5025007670581226386,16620815899787526144⟩,9216,1⟩,
  ⟨⟨1447202209127393248210,4786794979138807529472⟩,32,1⟩,
  ⟨⟨1447202209127393247634,4786794979138807529472⟩,32,1⟩,
  ⟨⟨7537511505871839826,24931223849681289216⟩,6144,1⟩]
private def apart (a b c d : ℕ) : Prop := a % Nat.gcd b d ≠ c % Nat.gcd b d
private instance (a b c d : ℕ) : Decidable (apart a b c d) := by
  unfold apart
  infer_instance

private theorem apart_ne {a b c d : ℕ} (h : apart a b c d) (u l : ℕ) :
    a+b*u ≠ c+d*l := by
  intro e
  have hb := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left b d)
  have hd := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right b d)
  apply h
  have hm := congrArg (fun x => x % Nat.gcd b d) e
  simpa [Nat.add_mod,Nat.mul_mod,hb,hd] using hm


private def sibling (d : Target) (e s : Edge) : Prop := s.prior=none ∧ 0<d.p ∧
  d.p*d.form.slope=d.q*153177439332441840943104 ∧
  d.p*s.gate.form.constant+d.q*46310470692076583892370=
    d.q*e.gate.form.constant+d.p*d.form.constant ∧
  d.p*s.gate.form.slope=d.q*e.gate.form.slope
private instance (d : Target) (e s : Edge) : Decidable (sibling d e s) := by
  unfold sibling
  infer_instance

private theorem sibling_value {d : Target} {e s : Edge} (safe : sibling d e s)
    (u z : ℕ) (eq : value e.gate.form u=caller z) :
    value s.gate.form u=value d.form z := by
  obtain ⟨_,hp,hd,hc,hs⟩ := safe
  have relation : d.p*value s.gate.form u+d.q*46310470692076583892370=
      d.q*value e.gate.form u+d.p*d.form.constant := by
    dsimp [value]
    calc
      _ =(d.p*s.gate.form.constant+d.q*46310470692076583892370)+
          (d.p*s.gate.form.slope)*u := by ring
      _ =(d.q*e.gate.form.constant+d.p*d.form.constant)+
          (d.q*e.gate.form.slope)*u := by rw [hc,hs]
      _ =_ := by ring
  have scaled : d.p*value s.gate.form u+d.q*46310470692076583892370=
      d.p*value d.form z+d.q*46310470692076583892370 := by
    calc
      _ = d.q*value e.gate.form u+d.p*d.form.constant := relation
      _ = d.q*caller z+d.p*d.form.constant := by rw [eq]
      _ = _ := by
        dsimp [caller,value]
        calc
          _ =(d.p*d.form.constant+(d.q*153177439332441840943104)*z)+
              d.q*46310470692076583892370 := by ring
          _ =(d.p*d.form.constant+(d.p*d.form.slope)*z)+
              d.q*46310470692076583892370 := by rw [hd]
          _ =_ := by ring
  exact Nat.eq_of_mul_eq_mul_left hp (Nat.add_right_cancel scaled)

private def edgeOK (_header : Header) (n : Node) (e : Edge) : Prop :=
  match e.prior with
  | none => apart e.gate.form.constant e.gate.form.slope
      46310470692076583892370 153177439332441840943104 ∨
      targets.all (fun d => n.edges.any (fun s => decide (sibling d e s)))=true
  | some _ => True
private instance (header : Header) (n : Node) (e : Edge) : Decidable (edgeOK header n e) := by
  unfold edgeOK
  split <;> infer_instance
private def Matches (header : Header) (i : ℕ) (n : Claim) : Prop :=
  match header i with
  | none => False
  | some d => d.form=n.form ∧ d.fee=n.fee
private instance (header : Header) (i : ℕ) (n : Claim) : Decidable (Matches header i n) := by
  unfold Matches
  split <;> infer_instance

private theorem matched {header : Header} {i : ℕ} {n : Claim} (h : Matches header i n) :
    header i=some n := by
  cases eq : header i with
  | none => simp [Matches,eq] at h
  | some d =>
    have pair : d.form=n.form ∧ d.fee=n.fee := by simpa [Matches,eq] using h
    have dn : d=n := by
      cases d
      cases n
      obtain ⟨rfl,rfl⟩ := pair
      rfl
    exact congrArg some dn

private def checkNodes (header : Header) : ℕ → List Node → Bool
  | _,[] => true
  | i,n::ns => decide (Matches header i n.claim) &&
      n.edges.all (fun e => decide (edgeOK header n e)) && checkNodes header (i+1) ns

private def GetOK (header : Header) (start : ℕ) (get : ℕ → Option Node) : Prop :=
  ∀ k n, get k=some n → Matches header (start+k) n.claim ∧
    n.edges.all (fun e => decide (edgeOK header n e))=true

private theorem check_get {header : Header} {start : ℕ} {nodes : List Node}
    (ok : checkNodes header start nodes=true) : GetOK header start (fun k => nodes[k]?) := by
  intro k n hit
  induction nodes generalizing start k with
  | nil => simp at hit
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨same,edges⟩ := Bool.and_eq_true_iff.mp head
    cases k with
    | zero =>
      have nx : x=n := by simpa using hit
      subst n
      exact ⟨by simpa using of_decide_eq_true same, edges⟩
    | succ k =>
      have rest : xs[k]?=some n := by simpa using hit
      have result := ih tail k rest
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using result

private theorem append_get {header : Header} {start a : ℕ} {f g : ℕ → Option Node}
    (hf : GetOK header start f) (hg : GetOK header (start+a) g) :
    GetOK header start (fun k => if k<a then f k else g (k-a)) := by
  intro k n hit
  by_cases lt : k<a
  · exact hf k n (by simpa [lt] using hit)
  · have eq : start+a+(k-a)=start+k := by omega
    have result := hg (k-a) n (by simpa [lt] using hit)
    simpa only [eq] using result


private theorem terminal_transfer {header : Header} {get : ℕ → Option Node}
    (ok : GetOK header 0 get) {i u c : ℕ} (t : Terminal get header i u c) :
    ∀ z, c=caller z → ∀ d ∈ targets, Terminal get header i u (value d.form z) := by
  induction t with
  | @primitive i u n e hit mem bare =>
    intro z eq d dmem
    obtain ⟨_,edges⟩ := ok i n hit
    have safe : edgeOK header n e := of_decide_eq_true (List.all_eq_true.mp edges e mem)
    simp only [edgeOK,bare] at safe
    rcases safe with apart | paired
    · exact False.elim (apart_ne apart u z eq)
    have paired_d := List.all_eq_true.mp paired d dmem
    obtain ⟨s,smem,test⟩ := List.any_eq_true.mp paired_d
    have ss : sibling d e s := of_decide_eq_true test
    rw [←sibling_value ss u z eq]
    exact Terminal.primitive hit smem ss.1
  | @via i u n e k d j c hit mem ref dep member index below ih =>
    intro z eq target tmem
    exact Terminal.via hit mem ref dep member index (ih z eq target tmem)

private theorem side_lt (d : Target) (mem : d ∈ targets) (z : ℕ) : value d.form z<caller z := by
  simp [targets] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp [value,caller] <;> omega

private theorem checked0 : checkNodes header 0 chunk0=true := by decide +kernel
private theorem checked1 : checkNodes header 20 chunk1=true := by decide +kernel
private theorem checked2 : checkNodes header 38 chunk2=true := by decide +kernel
private theorem checked3 : checkNodes header 52 chunk3=true := by decide +kernel
private theorem checked4 : checkNodes header 63 chunk4=true := by decide +kernel
private theorem checked5 : checkNodes header 78 chunk5=true := by decide +kernel
private theorem checked6 : checkNodes header 90 chunk6=true := by decide +kernel
private theorem checked7 : checkNodes header 94 chunk7=true := by decide +kernel
private theorem checked8 : checkNodes header 99 chunk8=true := by decide +kernel
private theorem checked9 : checkNodes header 104 chunk9=true := by decide +kernel
private theorem checked10 : checkNodes header 108 chunk10=true := by decide +kernel
private theorem checked11 : checkNodes header 113 chunk11=true := by decide +kernel
private theorem checked12 : checkNodes header 119 chunk12=true := by decide +kernel
private theorem checked13 : checkNodes header 125 chunk13=true := by decide +kernel
private theorem checked14 : checkNodes header 131 chunk14=true := by decide +kernel
private theorem checked15 : checkNodes header 137 chunk15=true := by decide +kernel
private theorem checked16 : checkNodes header 142 chunk16=true := by decide +kernel
private theorem checked17 : checkNodes header 147 chunk17=true := by decide +kernel
private theorem checked18 : checkNodes header 153 chunk18=true := by decide +kernel
private theorem checked19 : checkNodes header 158 chunk19=true := by decide +kernel
private theorem checked20 : checkNodes header 163 chunk20=true := by decide +kernel
private theorem checked21 : checkNodes header 169 chunk21=true := by decide +kernel
private theorem checked22 : checkNodes header 175 chunk22=true := by decide +kernel
private theorem checked23 : checkNodes header 183 chunk23=true := by decide +kernel
private theorem checked24 : checkNodes header 189 chunk24=true := by decide +kernel
private theorem checked25 : checkNodes header 194 chunk25=true := by decide +kernel
private theorem checked26 : checkNodes header 199 chunk26=true := by decide +kernel
private theorem checked27 : checkNodes header 205 chunk27=true := by decide +kernel
private theorem checked28 : checkNodes header 211 chunk28=true := by decide +kernel
private theorem checked29 : checkNodes header 216 chunk29=true := by decide +kernel
private theorem checked30 : checkNodes header 225 chunk30=true := by decide +kernel
private theorem checked31 : checkNodes header 232 chunk31=true := by decide +kernel
private theorem checked32 : checkNodes header 240 chunk32=true := by decide +kernel
private theorem checked33 : checkNodes header 248 chunk33=true := by decide +kernel
private theorem checked34 : checkNodes header 255 chunk34=true := by decide +kernel
private theorem checked35 : checkNodes header 261 chunk35=true := by decide +kernel
private theorem checked36 : checkNodes header 266 chunk36=true := by decide +kernel
private theorem checked37 : checkNodes header 273 chunk37=true := by decide +kernel
private theorem checked38 : checkNodes header 283 chunk38=true := by decide +kernel
private theorem checked39 : checkNodes header 288 chunk39=true := by decide +kernel
private theorem checked40 : checkNodes header 295 chunk40=true := by decide +kernel
private theorem checked41 : checkNodes header 312 chunk41=true := by decide +kernel
private theorem checked42 : checkNodes header 323 chunk42=true := by decide +kernel
private theorem checked43 : checkNodes header 339 chunk43=true := by decide +kernel
private theorem checked44 : checkNodes header 353 chunk44=true := by decide +kernel
private theorem checked45 : checkNodes header 366 chunk45=true := by decide +kernel
private theorem checked46 : checkNodes header 376 chunk46=true := by decide +kernel
private theorem checked47 : checkNodes header 383 chunk47=true := by decide +kernel
private theorem checked48 : checkNodes header 388 chunk48=true := by decide +kernel
private theorem checked49 : checkNodes header 393 chunk49=true := by decide +kernel
private theorem checked50 : checkNodes header 402 chunk50=true := by decide +kernel
private theorem checked51 : checkNodes header 420 chunk51=true := by decide +kernel
private theorem checked52 : checkNodes header 432 chunk52=true := by decide +kernel
private theorem checked53 : checkNodes header 438 chunk53=true := by decide +kernel
private theorem checked54 : checkNodes header 447 chunk54=true := by decide +kernel
private theorem checked55 : checkNodes header 464 chunk55=true := by decide +kernel
private theorem checked56 : checkNodes header 480 chunk56=true := by decide +kernel
private theorem checked57 : checkNodes header 491 chunk57=true := by decide +kernel
private theorem checked58 : checkNodes header 501 chunk58=true := by decide +kernel
private theorem checked59 : checkNodes header 516 chunk59=true := by decide +kernel
private theorem checked60 : checkNodes header 535 chunk60=true := by decide +kernel
private theorem checked61 : checkNodes header 545 chunk61=true := by decide +kernel
private theorem checked62 : checkNodes header 557 chunk62=true := by decide +kernel
private theorem checked63 : checkNodes header 574 chunk63=true := by decide +kernel
private theorem checked64 : checkNodes header 583 chunk64=true := by decide +kernel
private theorem checked65 : checkNodes header 591 chunk65=true := by decide +kernel
private theorem checked66 : checkNodes header 598 chunk66=true := by decide +kernel
private theorem checked67 : checkNodes header 606 chunk67=true := by decide +kernel
private theorem checked68 : checkNodes header 618 chunk68=true := by decide +kernel
private theorem checked69 : checkNodes header 629 chunk69=true := by decide +kernel
private theorem checked70 : checkNodes header 643 chunk70=true := by decide +kernel
private theorem checked71 : checkNodes header 658 chunk71=true := by decide +kernel
private theorem checked72 : checkNodes header 674 chunk72=true := by decide +kernel
private theorem checked73 : checkNodes header 687 chunk73=true := by decide +kernel
private theorem checked74 : checkNodes header 698 chunk74=true := by decide +kernel
private theorem checked75 : checkNodes header 712 chunk75=true := by decide +kernel
private theorem checked76 : checkNodes header 731 chunk76=true := by decide +kernel
private theorem checked77 : checkNodes header 740 chunk77=true := by decide +kernel
private theorem checked78 : checkNodes header 749 chunk78=true := by decide +kernel
private theorem checked79 : checkNodes header 756 chunk79=true := by decide +kernel
private theorem checked80 : checkNodes header 766 chunk80=true := by decide +kernel
private theorem checked81 : checkNodes header 776 chunk81=true := by decide +kernel
private theorem checked82 : checkNodes header 783 chunk82=true := by decide +kernel
private theorem checked83 : checkNodes header 790 chunk83=true := by decide +kernel
private theorem checked84 : checkNodes header 799 chunk84=true := by decide +kernel
private theorem checked85 : checkNodes header 808 chunk85=true := by decide +kernel
private theorem checked86 : checkNodes header 817 chunk86=true := by decide +kernel
private theorem checked87 : checkNodes header 827 chunk87=true := by decide +kernel
private theorem checked88 : checkNodes header 837 chunk88=true := by decide +kernel
private theorem checked89 : checkNodes header 846 chunk89=true := by decide +kernel
private theorem checked90 : checkNodes header 854 chunk90=true := by decide +kernel
private theorem checked91 : checkNodes header 863 chunk91=true := by decide +kernel
private theorem checked92 : checkNodes header 869 chunk92=true := by decide +kernel
private theorem checked93 : checkNodes header 876 chunk93=true := by decide +kernel
private theorem checked94 : checkNodes header 885 chunk94=true := by decide +kernel
private theorem checked95 : checkNodes header 897 chunk95=true := by decide +kernel
private theorem checked96 : checkNodes header 906 chunk96=true := by decide +kernel
private theorem checked97 : checkNodes header 911 chunk97=true := by decide +kernel
private theorem checked98 : checkNodes header 917 chunk98=true := by decide +kernel
private theorem checked99 : checkNodes header 930 chunk99=true := by decide +kernel
private theorem checked100 : checkNodes header 941 chunk100=true := by decide +kernel
private theorem checked101 : checkNodes header 954 chunk101=true := by decide +kernel
private theorem checked102 : checkNodes header 964 chunk102=true := by decide +kernel
private theorem checked103 : checkNodes header 983 chunk103=true := by decide +kernel
private theorem checked104 : checkNodes header 999 chunk104=true := by decide +kernel
private theorem checked105 : checkNodes header 1018 chunk105=true := by decide +kernel
private theorem checked106 : checkNodes header 1031 chunk106=true := by decide +kernel
private theorem checked107 : checkNodes header 1038 chunk107=true := by decide +kernel
private theorem checked108 : checkNodes header 1048 chunk108=true := by decide +kernel
private theorem checked109 : checkNodes header 1061 chunk109=true := by decide +kernel
private theorem checked110 : checkNodes header 1068 chunk110=true := by decide +kernel
private theorem checked111 : checkNodes header 1080 chunk111=true := by decide +kernel
private theorem checked112 : checkNodes header 1090 chunk112=true := by decide +kernel
private theorem checked113 : checkNodes header 1105 chunk113=true := by decide +kernel
private theorem checked114 : checkNodes header 1114 chunk114=true := by decide +kernel
private theorem checked115 : checkNodes header 1126 chunk115=true := by decide +kernel
private theorem checked116 : checkNodes header 1137 chunk116=true := by decide +kernel
private theorem checked117 : checkNodes header 1145 chunk117=true := by decide +kernel
private theorem checked118 : checkNodes header 1155 chunk118=true := by decide +kernel
private theorem checked119 : checkNodes header 1161 chunk119=true := by decide +kernel
private theorem checked120 : checkNodes header 1169 chunk120=true := by decide +kernel
private theorem checked121 : checkNodes header 1179 chunk121=true := by decide +kernel
private theorem checked122 : checkNodes header 1195 chunk122=true := by decide +kernel
private theorem checked123 : checkNodes header 1207 chunk123=true := by decide +kernel
private theorem checked124 : checkNodes header 1216 chunk124=true := by decide +kernel
private theorem checked125 : checkNodes header 1230 chunk125=true := by decide +kernel
private theorem checked126 : checkNodes header 1239 chunk126=true := by decide +kernel
private theorem checked127 : checkNodes header 1254 chunk127=true := by decide +kernel
private theorem checked128 : checkNodes header 1271 chunk128=true := by decide +kernel
private theorem checked129 : checkNodes header 1286 chunk129=true := by decide +kernel
private theorem checked130 : checkNodes header 1299 chunk130=true := by decide +kernel
private theorem checked131 : checkNodes header 1312 chunk131=true := by decide +kernel
private theorem checked132 : checkNodes header 1328 chunk132=true := by decide +kernel
private theorem checked133 : checkNodes header 1340 chunk133=true := by decide +kernel
private theorem checked134 : checkNodes header 1352 chunk134=true := by decide +kernel
private theorem checked135 : checkNodes header 1365 chunk135=true := by decide +kernel
private theorem checked136 : checkNodes header 1382 chunk136=true := by decide +kernel
private theorem checked137 : checkNodes header 1398 chunk137=true := by decide +kernel
private theorem checked138 : checkNodes header 1411 chunk138=true := by decide +kernel
private theorem checked139 : checkNodes header 1420 chunk139=true := by decide +kernel
private theorem checked140 : checkNodes header 1430 chunk140=true := by decide +kernel
private theorem checked141 : checkNodes header 1444 chunk141=true := by decide +kernel
private theorem checked142 : checkNodes header 1453 chunk142=true := by decide +kernel
private theorem checked143 : checkNodes header 1462 chunk143=true := by decide +kernel
private theorem checked144 : checkNodes header 1479 chunk144=true := by decide +kernel
private theorem checked145 : checkNodes header 1491 chunk145=true := by decide +kernel
private theorem checked146 : checkNodes header 1505 chunk146=true := by decide +kernel
private theorem checked147 : checkNodes header 1516 chunk147=true := by decide +kernel
private theorem checked148 : checkNodes header 1530 chunk148=true := by decide +kernel
private theorem checked149 : checkNodes header 1544 chunk149=true := by decide +kernel
private theorem checked150 : checkNodes header 1557 chunk150=true := by decide +kernel
private theorem checked151 : checkNodes header 1570 chunk151=true := by decide +kernel
private theorem checked152 : checkNodes header 1585 chunk152=true := by decide +kernel
private theorem checked153 : checkNodes header 1602 chunk153=true := by decide +kernel
private theorem checked154 : checkNodes header 1617 chunk154=true := by decide +kernel
private theorem checked155 : checkNodes header 1632 chunk155=true := by decide +kernel
private theorem checked156 : checkNodes header 1652 chunk156=true := by decide +kernel
private theorem checked157 : checkNodes header 1672 chunk157=true := by decide +kernel
private theorem checked158 : checkNodes header 1681 chunk158=true := by decide +kernel
private theorem checked159 : checkNodes header 1691 chunk159=true := by decide +kernel
private theorem checked160 : checkNodes header 1704 chunk160=true := by decide +kernel
private theorem checked161 : checkNodes header 1716 chunk161=true := by decide +kernel
private theorem checked162 : checkNodes header 1727 chunk162=true := by decide +kernel
private theorem checked163 : checkNodes header 1735 chunk163=true := by decide +kernel
private theorem checked164 : checkNodes header 1742 chunk164=true := by decide +kernel
private theorem checked165 : checkNodes header 1753 chunk165=true := by decide +kernel
private theorem checked166 : checkNodes header 1762 chunk166=true := by decide +kernel
private theorem checked167 : checkNodes header 1770 chunk167=true := by decide +kernel
private theorem checked168 : checkNodes header 1776 chunk168=true := by decide +kernel
private theorem checked169 : checkNodes header 1783 chunk169=true := by decide +kernel
private theorem checked170 : checkNodes header 1790 chunk170=true := by decide +kernel
private theorem checked171 : checkNodes header 1798 chunk171=true := by decide +kernel
private theorem checked172 : checkNodes header 1805 chunk172=true := by decide +kernel
private theorem checked173 : checkNodes header 1812 chunk173=true := by decide +kernel
private theorem checked174 : checkNodes header 1820 chunk174=true := by decide +kernel
private theorem checked175 : checkNodes header 1826 chunk175=true := by decide +kernel
private theorem checked176 : checkNodes header 1833 chunk176=true := by decide +kernel
private theorem checked177 : checkNodes header 1839 chunk177=true := by decide +kernel
private theorem checked178 : checkNodes header 1848 chunk178=true := by decide +kernel
private theorem checked179 : checkNodes header 1856 chunk179=true := by decide +kernel
private theorem checked180 : checkNodes header 1874 chunk180=true := by decide +kernel
private theorem checked181 : checkNodes header 1892 chunk181=true := by decide +kernel
private theorem checked182 : checkNodes header 1909 chunk182=true := by decide +kernel
private theorem checked183 : checkNodes header 1929 chunk183=true := by decide +kernel
private theorem checked184 : checkNodes header 1940 chunk184=true := by decide +kernel
private theorem checked185 : checkNodes header 1957 chunk185=true := by decide +kernel
private theorem checked186 : checkNodes header 1970 chunk186=true := by decide +kernel
private theorem checked187 : checkNodes header 1984 chunk187=true := by decide +kernel
private theorem checked188 : checkNodes header 1990 chunk188=true := by decide +kernel
private theorem checked189 : checkNodes header 1994 chunk189=true := by decide +kernel
private theorem checked190 : checkNodes header 2007 chunk190=true := by decide +kernel
private theorem checked191 : checkNodes header 2013 chunk191=true := by decide +kernel
private theorem checked192 : checkNodes header 2017 chunk192=true := by decide +kernel
private theorem checked193 : checkNodes header 2021 chunk193=true := by decide +kernel
private theorem checked194 : checkNodes header 2028 chunk194=true := by decide +kernel
private theorem checked195 : checkNodes header 2044 chunk195=true := by decide +kernel
private theorem checked196 : checkNodes header 2052 chunk196=true := by decide +kernel
private theorem checked197 : checkNodes header 2057 chunk197=true := by decide +kernel
private theorem checked198 : checkNodes header 2064 chunk198=true := by decide +kernel
private theorem checked199 : checkNodes header 2071 chunk199=true := by decide +kernel
private theorem checked200 : checkNodes header 2078 chunk200=true := by decide +kernel
private theorem checked201 : checkNodes header 2087 chunk201=true := by decide +kernel
private theorem checked202 : checkNodes header 2097 chunk202=true := by decide +kernel
private theorem checked203 : checkNodes header 2102 chunk203=true := by decide +kernel
private theorem checked204 : checkNodes header 2107 chunk204=true := by decide +kernel
private theorem checked205 : checkNodes header 2111 chunk205=true := by decide +kernel
private theorem checked206 : checkNodes header 2116 chunk206=true := by decide +kernel
private theorem checked207 : checkNodes header 2121 chunk207=true := by decide +kernel
private theorem checked208 : checkNodes header 2126 chunk208=true := by decide +kernel
private theorem checked209 : checkNodes header 2132 chunk209=true := by decide +kernel
private theorem checked210 : checkNodes header 2137 chunk210=true := by decide +kernel
private theorem checked211 : checkNodes header 2142 chunk211=true := by decide +kernel
private theorem checked212 : checkNodes header 2146 chunk212=true := by decide +kernel
private theorem checked213 : checkNodes header 2150 chunk213=true := by decide +kernel
private theorem checked214 : checkNodes header 2155 chunk214=true := by decide +kernel
private theorem checked215 : checkNodes header 2160 chunk215=true := by decide +kernel
private theorem checked216 : checkNodes header 2166 chunk216=true := by decide +kernel
private theorem checked217 : checkNodes header 2172 chunk217=true := by decide +kernel
private theorem checked218 : checkNodes header 2177 chunk218=true := by decide +kernel
private theorem checked219 : checkNodes header 2184 chunk219=true := by decide +kernel
private theorem checked220 : checkNodes header 2189 chunk220=true := by decide +kernel
private theorem checked221 : checkNodes header 2193 chunk221=true := by decide +kernel
private theorem checked222 : checkNodes header 2198 chunk222=true := by decide +kernel
private theorem checked223 : checkNodes header 2202 chunk223=true := by decide +kernel
private theorem checked224 : checkNodes header 2207 chunk224=true := by decide +kernel
private theorem checked225 : checkNodes header 2212 chunk225=true := by decide +kernel
private theorem checked226 : checkNodes header 2217 chunk226=true := by decide +kernel
private theorem checked227 : checkNodes header 2224 chunk227=true := by decide +kernel
private theorem checked228 : checkNodes header 2233 chunk228=true := by decide +kernel
private theorem checked229 : checkNodes header 2243 chunk229=true := by decide +kernel
private theorem checked230 : checkNodes header 2249 chunk230=true := by decide +kernel
private theorem checked231 : checkNodes header 2255 chunk231=true := by decide +kernel
private theorem checked232 : checkNodes header 2261 chunk232=true := by decide +kernel
private theorem checked233 : checkNodes header 2266 chunk233=true := by decide +kernel
private theorem checked234 : checkNodes header 2271 chunk234=true := by decide +kernel
private theorem checked235 : checkNodes header 2276 chunk235=true := by decide +kernel
private theorem checked236 : checkNodes header 2281 chunk236=true := by decide +kernel
private theorem checked237 : checkNodes header 2286 chunk237=true := by decide +kernel
private theorem checked238 : checkNodes header 2293 chunk238=true := by decide +kernel
private theorem checked239 : checkNodes header 2301 chunk239=true := by decide +kernel
private theorem checked240 : checkNodes header 2307 chunk240=true := by decide +kernel
private theorem checked241 : checkNodes header 2317 chunk241=true := by decide +kernel
private theorem checked242 : checkNodes header 2329 chunk242=true := by decide +kernel
private theorem checked243 : checkNodes header 2338 chunk243=true := by decide +kernel
private theorem checked244 : checkNodes header 2347 chunk244=true := by decide +kernel
private theorem checked245 : checkNodes header 2353 chunk245=true := by decide +kernel
private theorem checked246 : checkNodes header 2360 chunk246=true := by decide +kernel
private theorem checked247 : checkNodes header 2370 chunk247=true := by decide +kernel
private theorem checked248 : checkNodes header 2375 chunk248=true := by decide +kernel
private theorem checked249 : checkNodes header 2381 chunk249=true := by decide +kernel
private theorem checked250 : checkNodes header 2386 chunk250=true := by decide +kernel
private theorem checked251 : checkNodes header 2392 chunk251=true := by decide +kernel
private theorem checked252 : checkNodes header 2402 chunk252=true := by decide +kernel
private theorem checked253 : checkNodes header 2409 chunk253=true := by decide +kernel
private theorem checked254 : checkNodes header 2420 chunk254=true := by decide +kernel
private theorem checked255 : checkNodes header 2429 chunk255=true := by decide +kernel
private theorem checked256 : checkNodes header 2435 chunk256=true := by decide +kernel
private theorem checked257 : checkNodes header 2449 chunk257=true := by decide +kernel
private theorem checked258 : checkNodes header 2454 chunk258=true := by decide +kernel
private theorem checked259 : checkNodes header 2463 chunk259=true := by decide +kernel
private theorem checked260 : checkNodes header 2469 chunk260=true := by decide +kernel
private theorem checked261 : checkNodes header 2474 chunk261=true := by decide +kernel
private theorem checked262 : checkNodes header 2481 chunk262=true := by decide +kernel
private theorem checked263 : checkNodes header 2487 chunk263=true := by decide +kernel
private theorem checked264 : checkNodes header 2498 chunk264=true := by decide +kernel
private theorem checked265 : checkNodes header 2506 chunk265=true := by decide +kernel
private theorem checked266 : checkNodes header 2518 chunk266=true := by decide +kernel
private theorem checked267 : checkNodes header 2523 chunk267=true := by decide +kernel
private theorem checked268 : checkNodes header 2529 chunk268=true := by decide +kernel
private theorem checked269 : checkNodes header 2537 chunk269=true := by decide +kernel
private theorem checked270 : checkNodes header 2542 chunk270=true := by decide +kernel
private theorem checked271 : checkNodes header 2548 chunk271=true := by decide +kernel
private theorem checked272 : checkNodes header 2553 chunk272=true := by decide +kernel
private theorem checked273 : checkNodes header 2560 chunk273=true := by decide +kernel
private theorem checked274 : checkNodes header 2565 chunk274=true := by decide +kernel
private theorem checked275 : checkNodes header 2571 chunk275=true := by decide +kernel
private theorem checked276 : checkNodes header 2578 chunk276=true := by decide +kernel
private theorem checked277 : checkNodes header 2586 chunk277=true := by decide +kernel
private theorem checked278 : checkNodes header 2593 chunk278=true := by decide +kernel
private theorem checked279 : checkNodes header 2599 chunk279=true := by decide +kernel
private theorem checked280 : checkNodes header 2606 chunk280=true := by decide +kernel
private theorem checked281 : checkNodes header 2613 chunk281=true := by decide +kernel
private theorem checked282 : checkNodes header 2619 chunk282=true := by decide +kernel
private theorem checked283 : checkNodes header 2626 chunk283=true := by decide +kernel
private theorem checked284 : checkNodes header 2632 chunk284=true := by decide +kernel
private theorem checked285 : checkNodes header 2638 chunk285=true := by decide +kernel
private theorem checked286 : checkNodes header 2642 chunk286=true := by decide +kernel
private theorem checked287 : checkNodes header 2648 chunk287=true := by decide +kernel
private theorem checked288 : checkNodes header 2657 chunk288=true := by decide +kernel
private theorem checked289 : checkNodes header 2665 chunk289=true := by decide +kernel
private theorem checked290 : checkNodes header 2672 chunk290=true := by decide +kernel
private theorem checked291 : checkNodes header 2679 chunk291=true := by decide +kernel
private theorem checked292 : checkNodes header 2688 chunk292=true := by decide +kernel
private theorem checked293 : checkNodes header 2697 chunk293=true := by decide +kernel
private theorem checked294 : checkNodes header 2709 chunk294=true := by decide +kernel
private theorem checked295 : checkNodes header 2719 chunk295=true := by decide +kernel
private theorem checked296 : checkNodes header 2727 chunk296=true := by decide +kernel
private theorem checked297 : checkNodes header 2733 chunk297=true := by decide +kernel
private theorem checked298 : checkNodes header 2739 chunk298=true := by decide +kernel
private theorem checked299 : checkNodes header 2745 chunk299=true := by decide +kernel
private theorem checked300 : checkNodes header 2751 chunk300=true := by decide +kernel
private theorem checked301 : checkNodes header 2757 chunk301=true := by decide +kernel
private theorem checked302 : checkNodes header 2766 chunk302=true := by decide +kernel
private theorem checked303 : checkNodes header 2772 chunk303=true := by decide +kernel
private theorem checked304 : checkNodes header 2777 chunk304=true := by decide +kernel
private theorem checked305 : checkNodes header 2783 chunk305=true := by decide +kernel
private theorem checked306 : checkNodes header 2788 chunk306=true := by decide +kernel
private theorem checked307 : checkNodes header 2793 chunk307=true := by decide +kernel
private theorem checked308 : checkNodes header 2798 chunk308=true := by decide +kernel
private theorem checked309 : checkNodes header 2805 chunk309=true := by decide +kernel
private theorem checked310 : checkNodes header 2812 chunk310=true := by decide +kernel
private theorem checked311 : checkNodes header 2818 chunk311=true := by decide +kernel
private theorem checked312 : checkNodes header 2825 chunk312=true := by decide +kernel
private theorem checked313 : checkNodes header 2830 chunk313=true := by decide +kernel
private theorem checked314 : checkNodes header 2834 chunk314=true := by decide +kernel
private theorem checked315 : checkNodes header 2839 chunk315=true := by decide +kernel
private theorem checked316 : checkNodes header 2847 chunk316=true := by decide +kernel
private theorem checked317 : checkNodes header 2856 chunk317=true := by decide +kernel
private theorem checked318 : checkNodes header 2868 chunk318=true := by decide +kernel
private theorem checked319 : checkNodes header 2876 chunk319=true := by decide +kernel
private theorem checked320 : checkNodes header 2886 chunk320=true := by decide +kernel
private theorem checked321 : checkNodes header 2897 chunk321=true := by decide +kernel
private theorem checked322 : checkNodes header 2905 chunk322=true := by decide +kernel
private theorem checked323 : checkNodes header 2912 chunk323=true := by decide +kernel
private theorem checked324 : checkNodes header 2920 chunk324=true := by decide +kernel
private theorem checked325 : checkNodes header 2927 chunk325=true := by decide +kernel
private theorem checked326 : checkNodes header 2934 chunk326=true := by decide +kernel
private theorem checked327 : checkNodes header 2944 chunk327=true := by decide +kernel
private theorem checked328 : checkNodes header 2952 chunk328=true := by decide +kernel
private theorem checked329 : checkNodes header 2961 chunk329=true := by decide +kernel
private theorem checked330 : checkNodes header 2969 chunk330=true := by decide +kernel
private theorem checked331 : checkNodes header 2978 chunk331=true := by decide +kernel
private theorem checked332 : checkNodes header 2985 chunk332=true := by decide +kernel
private theorem checked333 : checkNodes header 2992 chunk333=true := by decide +kernel
private theorem checked334 : checkNodes header 3000 chunk334=true := by decide +kernel
private theorem checked335 : checkNodes header 3008 chunk335=true := by decide +kernel
private theorem checked336 : checkNodes header 3015 chunk336=true := by decide +kernel
private theorem checked337 : checkNodes header 3022 chunk337=true := by decide +kernel
private theorem checked338 : checkNodes header 3030 chunk338=true := by decide +kernel
private theorem checked339 : checkNodes header 3037 chunk339=true := by decide +kernel
private theorem checked340 : checkNodes header 3043 chunk340=true := by decide +kernel
private theorem checked341 : checkNodes header 3048 chunk341=true := by decide +kernel
private theorem checked342 : checkNodes header 3055 chunk342=true := by decide +kernel
private theorem checked343 : checkNodes header 3063 chunk343=true := by decide +kernel
private theorem checked344 : checkNodes header 3075 chunk344=true := by decide +kernel
private theorem checked345 : checkNodes header 3085 chunk345=true := by decide +kernel
private theorem checked346 : checkNodes header 3093 chunk346=true := by decide +kernel
private theorem checked347 : checkNodes header 3103 chunk347=true := by decide +kernel
private theorem checked348 : checkNodes header 3114 chunk348=true := by decide +kernel
private theorem checked349 : checkNodes header 3124 chunk349=true := by decide +kernel
private theorem checked350 : checkNodes header 3133 chunk350=true := by decide +kernel
private theorem checked351 : checkNodes header 3149 chunk351=true := by decide +kernel
private theorem checked352 : checkNodes header 3155 chunk352=true := by decide +kernel
private theorem checked353 : checkNodes header 3162 chunk353=true := by decide +kernel
private theorem checked354 : checkNodes header 3171 chunk354=true := by decide +kernel
private theorem checked355 : checkNodes header 3178 chunk355=true := by decide +kernel
private theorem checked356 : checkNodes header 3185 chunk356=true := by decide +kernel
private theorem checked357 : checkNodes header 3193 chunk357=true := by decide +kernel
private theorem checked358 : checkNodes header 3201 chunk358=true := by decide +kernel
private theorem checked359 : checkNodes header 3209 chunk359=true := by decide +kernel
private theorem checked360 : checkNodes header 3218 chunk360=true := by decide +kernel
private theorem checked361 : checkNodes header 3225 chunk361=true := by decide +kernel
private theorem checked362 : checkNodes header 3229 chunk362=true := by decide +kernel
private theorem checked363 : checkNodes header 3234 chunk363=true := by decide +kernel
private theorem checked364 : checkNodes header 3239 chunk364=true := by decide +kernel
private theorem checked365 : checkNodes header 3242 chunk365=true := by decide +kernel
private theorem checked366 : checkNodes header 3247 chunk366=true := by decide +kernel
private theorem checked367 : checkNodes header 3251 chunk367=true := by decide +kernel
private theorem checked368 : checkNodes header 3259 chunk368=true := by decide +kernel
private theorem checked369 : checkNodes header 3264 chunk369=true := by decide +kernel
private theorem checked370 : checkNodes header 3269 chunk370=true := by decide +kernel
private theorem checked371 : checkNodes header 3275 chunk371=true := by decide +kernel
private theorem checked372 : checkNodes header 3280 chunk372=true := by decide +kernel
private theorem checked373 : checkNodes header 3286 chunk373=true := by decide +kernel
private theorem checked374 : checkNodes header 3291 chunk374=true := by decide +kernel
private theorem checked375 : checkNodes header 3295 chunk375=true := by decide +kernel
private theorem checked376 : checkNodes header 3304 chunk376=true := by decide +kernel
private theorem checked377 : checkNodes header 3314 chunk377=true := by decide +kernel
private theorem checked378 : checkNodes header 3324 chunk378=true := by decide +kernel
private theorem checked379 : checkNodes header 3336 chunk379=true := by decide +kernel
private theorem checked380 : checkNodes header 3347 chunk380=true := by decide +kernel
private theorem checked381 : checkNodes header 3357 chunk381=true := by decide +kernel
private theorem checked382 : checkNodes header 3367 chunk382=true := by decide +kernel
private theorem checked383 : checkNodes header 3373 chunk383=true := by decide +kernel
private theorem checked384 : checkNodes header 3380 chunk384=true := by decide +kernel
private theorem checked385 : checkNodes header 3388 chunk385=true := by decide +kernel
private theorem checked386 : checkNodes header 3395 chunk386=true := by decide +kernel
private theorem checked387 : checkNodes header 3400 chunk387=true := by decide +kernel
private theorem checked388 : checkNodes header 3405 chunk388=true := by decide +kernel
private theorem checked389 : checkNodes header 3410 chunk389=true := by decide +kernel
private theorem checked390 : checkNodes header 3414 chunk390=true := by decide +kernel
private theorem checked391 : checkNodes header 3419 chunk391=true := by decide +kernel
private theorem checked392 : checkNodes header 3425 chunk392=true := by decide +kernel
private theorem checked393 : checkNodes header 3430 chunk393=true := by decide +kernel
private theorem checked394 : checkNodes header 3436 chunk394=true := by decide +kernel
private theorem checked395 : checkNodes header 3440 chunk395=true := by decide +kernel
private theorem checked396 : checkNodes header 3444 chunk396=true := by decide +kernel
private theorem checked397 : checkNodes header 3448 chunk397=true := by decide +kernel
private theorem checked398 : checkNodes header 3452 chunk398=true := by decide +kernel
private theorem checked399 : checkNodes header 3456 chunk399=true := by decide +kernel
private theorem checked400 : checkNodes header 3461 chunk400=true := by decide +kernel
private theorem checked401 : checkNodes header 3466 chunk401=true := by decide +kernel
private theorem checked402 : checkNodes header 3471 chunk402=true := by decide +kernel
private theorem checked403 : checkNodes header 3477 chunk403=true := by decide +kernel
private theorem checked404 : checkNodes header 3483 chunk404=true := by decide +kernel
private theorem checked405 : checkNodes header 3488 chunk405=true := by decide +kernel
private theorem checked406 : checkNodes header 3493 chunk406=true := by decide +kernel
private theorem checked407 : checkNodes header 3497 chunk407=true := by decide +kernel
private theorem checked408 : checkNodes header 3501 chunk408=true := by decide +kernel
private theorem checked409 : checkNodes header 3505 chunk409=true := by decide +kernel
private theorem checked410 : checkNodes header 3509 chunk410=true := by decide +kernel
private theorem checked411 : checkNodes header 3515 chunk411=true := by decide +kernel
private theorem checked412 : checkNodes header 3520 chunk412=true := by decide +kernel
private theorem checked413 : checkNodes header 3525 chunk413=true := by decide +kernel
private theorem checked414 : checkNodes header 3533 chunk414=true := by decide +kernel
private theorem checked415 : checkNodes header 3541 chunk415=true := by decide +kernel
private theorem checked416 : checkNodes header 3547 chunk416=true := by decide +kernel
private theorem checked417 : checkNodes header 3553 chunk417=true := by decide +kernel
private theorem checked418 : checkNodes header 3560 chunk418=true := by decide +kernel
private theorem checked419 : checkNodes header 3565 chunk419=true := by decide +kernel
private theorem checked420 : checkNodes header 3570 chunk420=true := by decide +kernel
private theorem checked421 : checkNodes header 3577 chunk421=true := by decide +kernel
private theorem checked422 : checkNodes header 3582 chunk422=true := by decide +kernel
private theorem checked423 : checkNodes header 3587 chunk423=true := by decide +kernel
private theorem checked424 : checkNodes header 3592 chunk424=true := by decide +kernel
private theorem checked425 : checkNodes header 3598 chunk425=true := by decide +kernel
private theorem checked426 : checkNodes header 3604 chunk426=true := by decide +kernel
private theorem checked427 : checkNodes header 3611 chunk427=true := by decide +kernel
private theorem checked428 : checkNodes header 3620 chunk428=true := by decide +kernel
private theorem checked429 : checkNodes header 3627 chunk429=true := by decide +kernel
private theorem checked430 : checkNodes header 3635 chunk430=true := by decide +kernel
private theorem checked431 : checkNodes header 3646 chunk431=true := by decide +kernel
private theorem checked432 : checkNodes header 3652 chunk432=true := by decide +kernel
private theorem checked433 : checkNodes header 3659 chunk433=true := by decide +kernel
private theorem checked434 : checkNodes header 3665 chunk434=true := by decide +kernel
private theorem checked435 : checkNodes header 3672 chunk435=true := by decide +kernel
private theorem checked436 : checkNodes header 3678 chunk436=true := by decide +kernel
private theorem checked437 : checkNodes header 3687 chunk437=true := by decide +kernel
private theorem checked438 : checkNodes header 3694 chunk438=true := by decide +kernel
private theorem checked439 : checkNodes header 3700 chunk439=true := by decide +kernel
private theorem checked440 : checkNodes header 3707 chunk440=true := by decide +kernel
private theorem checked441 : checkNodes header 3714 chunk441=true := by decide +kernel
private theorem checked442 : checkNodes header 3722 chunk442=true := by decide +kernel
private theorem checked443 : checkNodes header 3728 chunk443=true := by decide +kernel
private theorem checked444 : checkNodes header 3736 chunk444=true := by decide +kernel
private theorem checked445 : checkNodes header 3743 chunk445=true := by decide +kernel
private theorem checked446 : checkNodes header 3752 chunk446=true := by decide +kernel
private theorem checked447 : checkNodes header 3757 chunk447=true := by decide +kernel
private theorem checked448 : checkNodes header 3763 chunk448=true := by decide +kernel
private theorem checked449 : checkNodes header 3771 chunk449=true := by decide +kernel
private theorem checked450 : checkNodes header 3781 chunk450=true := by decide +kernel
private theorem checked451 : checkNodes header 3786 chunk451=true := by decide +kernel
private theorem checked452 : checkNodes header 3791 chunk452=true := by decide +kernel
private theorem checked453 : checkNodes header 3798 chunk453=true := by decide +kernel
private theorem checked454 : checkNodes header 3804 chunk454=true := by decide +kernel
private theorem checked455 : checkNodes header 3812 chunk455=true := by decide +kernel
private theorem checked456 : checkNodes header 3820 chunk456=true := by decide +kernel
private theorem checked457 : checkNodes header 3827 chunk457=true := by decide +kernel
private theorem checked458 : checkNodes header 3833 chunk458=true := by decide +kernel
private theorem checked459 : checkNodes header 3838 chunk459=true := by decide +kernel
private theorem checked460 : checkNodes header 3844 chunk460=true := by decide +kernel
private theorem checked461 : checkNodes header 3849 chunk461=true := by decide +kernel
private theorem checked462 : checkNodes header 3854 chunk462=true := by decide +kernel
private theorem checked463 : checkNodes header 3862 chunk463=true := by decide +kernel
private theorem checked464 : checkNodes header 3867 chunk464=true := by decide +kernel
private theorem checked465 : checkNodes header 3873 chunk465=true := by decide +kernel
private theorem checked466 : checkNodes header 3880 chunk466=true := by decide +kernel
private theorem checked467 : checkNodes header 3885 chunk467=true := by decide +kernel
private theorem checked468 : checkNodes header 3891 chunk468=true := by decide +kernel
private theorem checked469 : checkNodes header 3898 chunk469=true := by decide +kernel
private theorem checked470 : checkNodes header 3904 chunk470=true := by decide +kernel
private theorem checked471 : checkNodes header 3909 chunk471=true := by decide +kernel
private theorem checked472 : checkNodes header 3915 chunk472=true := by decide +kernel
private theorem checked473 : checkNodes header 3921 chunk473=true := by decide +kernel
private theorem checked474 : checkNodes header 3927 chunk474=true := by decide +kernel
private theorem checked475 : checkNodes header 3932 chunk475=true := by decide +kernel
private theorem checked476 : checkNodes header 3939 chunk476=true := by decide +kernel
private theorem checked477 : checkNodes header 3947 chunk477=true := by decide +kernel
private theorem checked478 : checkNodes header 3952 chunk478=true := by decide +kernel
private theorem checked479 : checkNodes header 3960 chunk479=true := by decide +kernel
private theorem checked480 : checkNodes header 3967 chunk480=true := by decide +kernel
private theorem checked481 : checkNodes header 3973 chunk481=true := by decide +kernel
private theorem checked482 : checkNodes header 3979 chunk482=true := by decide +kernel
private theorem checked483 : checkNodes header 3987 chunk483=true := by decide +kernel
private theorem checked484 : checkNodes header 3994 chunk484=true := by decide +kernel
private theorem checked485 : checkNodes header 4002 chunk485=true := by decide +kernel
private theorem checked486 : checkNodes header 4009 chunk486=true := by decide +kernel
private theorem checked487 : checkNodes header 4014 chunk487=true := by decide +kernel
private theorem checked488 : checkNodes header 4022 chunk488=true := by decide +kernel
private theorem checked489 : checkNodes header 4028 chunk489=true := by decide +kernel
private theorem checked490 : checkNodes header 4035 chunk490=true := by decide +kernel
private theorem checked491 : checkNodes header 4043 chunk491=true := by decide +kernel
private theorem checked492 : checkNodes header 4053 chunk492=true := by decide +kernel
private theorem checked493 : checkNodes header 4060 chunk493=true := by decide +kernel
private theorem checked494 : checkNodes header 4068 chunk494=true := by decide +kernel
private theorem checked495 : checkNodes header 4078 chunk495=true := by decide +kernel
private theorem checked496 : checkNodes header 4085 chunk496=true := by decide +kernel
private theorem checked497 : checkNodes header 4091 chunk497=true := by decide +kernel
private theorem checked498 : checkNodes header 4098 chunk498=true := by decide +kernel
private theorem checked499 : checkNodes header 4105 chunk499=true := by decide +kernel
private theorem checked500 : checkNodes header 4111 chunk500=true := by decide +kernel
private theorem checked501 : checkNodes header 4116 chunk501=true := by decide +kernel
private theorem checked502 : checkNodes header 4124 chunk502=true := by decide +kernel
private theorem checked503 : checkNodes header 4130 chunk503=true := by decide +kernel
private theorem checked504 : checkNodes header 4137 chunk504=true := by decide +kernel
private theorem checked505 : checkNodes header 4143 chunk505=true := by decide +kernel
private theorem checked506 : checkNodes header 4152 chunk506=true := by decide +kernel
private theorem checked507 : checkNodes header 4159 chunk507=true := by decide +kernel
private theorem checked508 : checkNodes header 4167 chunk508=true := by decide +kernel
private theorem checked509 : checkNodes header 4176 chunk509=true := by decide +kernel
private theorem checked510 : checkNodes header 4185 chunk510=true := by decide +kernel
private theorem checked511 : checkNodes header 4191 chunk511=true := by decide +kernel
private theorem checked512 : checkNodes header 4197 chunk512=true := by decide +kernel
private theorem checked513 : checkNodes header 4202 chunk513=true := by decide +kernel
private theorem checked514 : checkNodes header 4209 chunk514=true := by decide +kernel
private theorem checked515 : checkNodes header 4217 chunk515=true := by decide +kernel
private theorem checked516 : checkNodes header 4223 chunk516=true := by decide +kernel
private theorem checked517 : checkNodes header 4229 chunk517=true := by decide +kernel
private theorem checked518 : checkNodes header 4233 chunk518=true := by decide +kernel
private theorem checked519 : checkNodes header 4237 chunk519=true := by decide +kernel
private theorem checked520 : checkNodes header 4240 chunk520=true := by decide +kernel
private theorem checked521 : checkNodes header 4245 chunk521=true := by decide +kernel
private theorem checked522 : checkNodes header 4250 chunk522=true := by decide +kernel
private theorem checked523 : checkNodes header 4256 chunk523=true := by decide +kernel
private theorem checked524 : checkNodes header 4261 chunk524=true := by decide +kernel
private theorem checked525 : checkNodes header 4265 chunk525=true := by decide +kernel
private theorem checked526 : checkNodes header 4269 chunk526=true := by decide +kernel
private theorem checked527 : checkNodes header 4274 chunk527=true := by decide +kernel
private theorem checked528 : checkNodes header 4280 chunk528=true := by decide +kernel
private theorem checked529 : checkNodes header 4286 chunk529=true := by decide +kernel
private theorem checked530 : checkNodes header 4295 chunk530=true := by decide +kernel
private theorem checked531 : checkNodes header 4302 chunk531=true := by decide +kernel
private theorem checked532 : checkNodes header 4311 chunk532=true := by decide +kernel
private theorem checked533 : checkNodes header 4319 chunk533=true := by decide +kernel
private theorem checked534 : checkNodes header 4328 chunk534=true := by decide +kernel
private theorem checked535 : checkNodes header 4335 chunk535=true := by decide +kernel
private theorem checked536 : checkNodes header 4341 chunk536=true := by decide +kernel
private theorem checked537 : checkNodes header 4346 chunk537=true := by decide +kernel
private theorem checked538 : checkNodes header 4352 chunk538=true := by decide +kernel
private theorem checked539 : checkNodes header 4358 chunk539=true := by decide +kernel
private theorem checked540 : checkNodes header 4362 chunk540=true := by decide +kernel
private theorem checked541 : checkNodes header 4367 chunk541=true := by decide +kernel
private theorem checked542 : checkNodes header 4372 chunk542=true := by decide +kernel
private theorem checked543 : checkNodes header 4377 chunk543=true := by decide +kernel
private theorem checked544 : checkNodes header 4381 chunk544=true := by decide +kernel
private theorem checked545 : checkNodes header 4385 chunk545=true := by decide +kernel
private theorem checked546 : checkNodes header 4390 chunk546=true := by decide +kernel
private theorem checked547 : checkNodes header 4394 chunk547=true := by decide +kernel
private theorem checked548 : checkNodes header 4399 chunk548=true := by decide +kernel
private theorem checked549 : checkNodes header 4404 chunk549=true := by decide +kernel
private theorem checked550 : checkNodes header 4409 chunk550=true := by decide +kernel
private theorem checked551 : checkNodes header 4415 chunk551=true := by decide +kernel
private theorem checked552 : checkNodes header 4422 chunk552=true := by decide +kernel
private theorem checked553 : checkNodes header 4430 chunk553=true := by decide +kernel
private theorem checked554 : checkNodes header 4435 chunk554=true := by decide +kernel
private theorem checked555 : checkNodes header 4440 chunk555=true := by decide +kernel
private theorem checked556 : checkNodes header 4445 chunk556=true := by decide +kernel
private theorem checked557 : checkNodes header 4451 chunk557=true := by decide +kernel
private theorem checked558 : checkNodes header 4459 chunk558=true := by decide +kernel
private theorem checked559 : checkNodes header 4470 chunk559=true := by decide +kernel
private theorem checked560 : checkNodes header 4477 chunk560=true := by decide +kernel
private theorem checked561 : checkNodes header 4482 chunk561=true := by decide +kernel
private theorem checked562 : checkNodes header 4489 chunk562=true := by decide +kernel
private theorem checked563 : checkNodes header 4498 chunk563=true := by decide +kernel
private theorem checked564 : checkNodes header 4505 chunk564=true := by decide +kernel
private theorem checked565 : checkNodes header 4511 chunk565=true := by decide +kernel
private theorem checked566 : checkNodes header 4517 chunk566=true := by decide +kernel
private theorem checked567 : checkNodes header 4523 chunk567=true := by decide +kernel
private theorem checked568 : checkNodes header 4528 chunk568=true := by decide +kernel
private theorem checked569 : checkNodes header 4533 chunk569=true := by decide +kernel
private theorem checked570 : checkNodes header 4539 chunk570=true := by decide +kernel
private theorem checked571 : checkNodes header 4548 chunk571=true := by decide +kernel
private theorem checked572 : checkNodes header 4554 chunk572=true := by decide +kernel
private theorem checked573 : checkNodes header 4561 chunk573=true := by decide +kernel
private theorem checked574 : checkNodes header 4567 chunk574=true := by decide +kernel
private theorem checked575 : checkNodes header 4574 chunk575=true := by decide +kernel
private theorem checked576 : checkNodes header 4580 chunk576=true := by decide +kernel
private theorem checked577 : checkNodes header 4586 chunk577=true := by decide +kernel
private theorem checked578 : checkNodes header 4593 chunk578=true := by decide +kernel
private theorem checked579 : checkNodes header 4599 chunk579=true := by decide +kernel
private theorem checked580 : checkNodes header 4604 chunk580=true := by decide +kernel
private theorem checked581 : checkNodes header 4611 chunk581=true := by decide +kernel
private theorem checked582 : checkNodes header 4616 chunk582=true := by decide +kernel
private theorem checked583 : checkNodes header 4623 chunk583=true := by decide +kernel
private theorem checked584 : checkNodes header 4629 chunk584=true := by decide +kernel
private theorem checked585 : checkNodes header 4637 chunk585=true := by decide +kernel
private theorem checked586 : checkNodes header 4645 chunk586=true := by decide +kernel
private theorem checked587 : checkNodes header 4652 chunk587=true := by decide +kernel
private theorem checked588 : checkNodes header 4660 chunk588=true := by decide +kernel
private theorem checked589 : checkNodes header 4666 chunk589=true := by decide +kernel
private theorem checked590 : checkNodes header 4674 chunk590=true := by decide +kernel
private theorem checked591 : checkNodes header 4680 chunk591=true := by decide +kernel
private theorem checked592 : checkNodes header 4688 chunk592=true := by decide +kernel
private theorem checked593 : checkNodes header 4695 chunk593=true := by decide +kernel
private theorem checked594 : checkNodes header 4701 chunk594=true := by decide +kernel
private theorem checked595 : checkNodes header 4708 chunk595=true := by decide +kernel
private theorem checked596 : checkNodes header 4715 chunk596=true := by decide +kernel
private theorem checked597 : checkNodes header 4723 chunk597=true := by decide +kernel
private theorem checked598 : checkNodes header 4732 chunk598=true := by decide +kernel
private theorem checked599 : checkNodes header 4740 chunk599=true := by decide +kernel
private theorem checked600 : checkNodes header 4748 chunk600=true := by decide +kernel
private theorem checked601 : checkNodes header 4755 chunk601=true := by decide +kernel
private theorem checked602 : checkNodes header 4761 chunk602=true := by decide +kernel
private theorem checked603 : checkNodes header 4764 chunk603=true := by decide +kernel
private theorem checked604 : checkNodes header 4768 chunk604=true := by decide +kernel
private theorem checked605 : checkNodes header 4773 chunk605=true := by decide +kernel
private theorem checked606 : checkNodes header 4777 chunk606=true := by decide +kernel
private theorem checked607 : checkNodes header 4781 chunk607=true := by decide +kernel
private theorem checked608 : checkNodes header 4788 chunk608=true := by decide +kernel
private theorem checked609 : checkNodes header 4794 chunk609=true := by decide +kernel
private theorem checked610 : checkNodes header 4804 chunk610=true := by decide +kernel
private theorem checked611 : checkNodes header 4811 chunk611=true := by decide +kernel
private theorem checked612 : checkNodes header 4816 chunk612=true := by decide +kernel
private theorem checked613 : checkNodes header 4821 chunk613=true := by decide +kernel
private theorem checked614 : checkNodes header 4826 chunk614=true := by decide +kernel
private theorem checked615 : checkNodes header 4832 chunk615=true := by decide +kernel
private theorem checked616 : checkNodes header 4838 chunk616=true := by decide +kernel
private theorem checked617 : checkNodes header 4843 chunk617=true := by decide +kernel
private theorem checked618 : checkNodes header 4848 chunk618=true := by decide +kernel
private theorem checked619 : checkNodes header 4854 chunk619=true := by decide +kernel
private theorem checked620 : checkNodes header 4860 chunk620=true := by decide +kernel
private theorem partOK0 : GetOK header 0 Row314CompFiveGraph.part0.get := (append_get (a:=119) (append_get (a:=90) (append_get (a:=52) (append_get (a:=20) (check_get checked0) (append_get (a:=18) (check_get checked1) (check_get checked2))) (append_get (a:=11) (check_get checked3) (append_get (a:=15) (check_get checked4) (check_get checked5)))) (append_get (a:=14) (append_get (a:=4) (check_get checked6) (append_get (a:=5) (check_get checked7) (check_get checked8))) (append_get (a:=4) (check_get checked9) (append_get (a:=5) (check_get checked10) (check_get checked11))))) (append_get (a:=34) (append_get (a:=18) (append_get (a:=6) (check_get checked12) (append_get (a:=6) (check_get checked13) (check_get checked14))) (append_get (a:=5) (check_get checked15) (append_get (a:=5) (check_get checked16) (check_get checked17)))) (append_get (a:=16) (append_get (a:=5) (check_get checked18) (append_get (a:=5) (check_get checked19) (check_get checked20))) (append_get (a:=6) (check_get checked21) (append_get (a:=8) (check_get checked22) (check_get checked23))))))
private theorem partOK1 : GetOK header 189 Row314CompFiveGraph.part1.get := (append_get (a:=77) (append_get (a:=36) (append_get (a:=16) (append_get (a:=5) (check_get checked24) (append_get (a:=5) (check_get checked25) (check_get checked26))) (append_get (a:=6) (check_get checked27) (append_get (a:=5) (check_get checked28) (check_get checked29)))) (append_get (a:=23) (append_get (a:=7) (check_get checked30) (append_get (a:=8) (check_get checked31) (check_get checked32))) (append_get (a:=7) (check_get checked33) (append_get (a:=6) (check_get checked34) (check_get checked35))))) (append_get (a:=57) (append_get (a:=22) (append_get (a:=7) (check_get checked36) (append_get (a:=10) (check_get checked37) (check_get checked38))) (append_get (a:=7) (check_get checked39) (append_get (a:=17) (check_get checked40) (check_get checked41)))) (append_get (a:=43) (append_get (a:=16) (check_get checked42) (append_get (a:=14) (check_get checked43) (check_get checked44))) (append_get (a:=10) (check_get checked45) (append_get (a:=7) (check_get checked46) (check_get checked47))))))
private theorem partOK2 : GetOK header 388 Row314CompFiveGraph.part2.get := (append_get (a:=147) (append_get (a:=59) (append_get (a:=32) (append_get (a:=5) (check_get checked48) (append_get (a:=9) (check_get checked49) (check_get checked50))) (append_get (a:=12) (check_get checked51) (append_get (a:=6) (check_get checked52) (check_get checked53)))) (append_get (a:=44) (append_get (a:=17) (check_get checked54) (append_get (a:=16) (check_get checked55) (check_get checked56))) (append_get (a:=10) (check_get checked57) (append_get (a:=15) (check_get checked58) (check_get checked59))))) (append_get (a:=63) (append_get (a:=39) (append_get (a:=10) (check_get checked60) (append_get (a:=12) (check_get checked61) (check_get checked62))) (append_get (a:=9) (check_get checked63) (append_get (a:=8) (check_get checked64) (check_get checked65)))) (append_get (a:=31) (append_get (a:=8) (check_get checked66) (append_get (a:=12) (check_get checked67) (check_get checked68))) (append_get (a:=14) (check_get checked69) (append_get (a:=15) (check_get checked70) (check_get checked71))))))
private theorem partOK3 : GetOK header 674 Row314CompFiveGraph.part3.get := (append_get (a:=125) (append_get (a:=75) (append_get (a:=38) (append_get (a:=13) (check_get checked72) (append_get (a:=11) (check_get checked73) (check_get checked74))) (append_get (a:=19) (check_get checked75) (append_get (a:=9) (check_get checked76) (check_get checked77)))) (append_get (a:=27) (append_get (a:=7) (check_get checked78) (append_get (a:=10) (check_get checked79) (check_get checked80))) (append_get (a:=7) (check_get checked81) (append_get (a:=7) (check_get checked82) (check_get checked83))))) (append_get (a:=55) (append_get (a:=28) (append_get (a:=9) (check_get checked84) (append_get (a:=9) (check_get checked85) (check_get checked86))) (append_get (a:=10) (check_get checked87) (append_get (a:=9) (check_get checked88) (check_get checked89)))) (append_get (a:=22) (append_get (a:=9) (check_get checked90) (append_get (a:=6) (check_get checked91) (check_get checked92))) (append_get (a:=9) (check_get checked93) (append_get (a:=12) (check_get checked94) (check_get checked95))))))
private theorem partOK4 : GetOK header 906 Row314CompFiveGraph.part4.get := (append_get (a:=142) (append_get (a:=58) (append_get (a:=24) (append_get (a:=5) (check_get checked96) (append_get (a:=6) (check_get checked97) (check_get checked98))) (append_get (a:=11) (check_get checked99) (append_get (a:=13) (check_get checked100) (check_get checked101)))) (append_get (a:=54) (append_get (a:=19) (check_get checked102) (append_get (a:=16) (check_get checked103) (check_get checked104))) (append_get (a:=13) (check_get checked105) (append_get (a:=7) (check_get checked106) (check_get checked107))))) (append_get (a:=66) (append_get (a:=32) (append_get (a:=13) (check_get checked108) (append_get (a:=7) (check_get checked109) (check_get checked110))) (append_get (a:=10) (check_get checked111) (append_get (a:=15) (check_get checked112) (check_get checked113)))) (append_get (a:=31) (append_get (a:=12) (check_get checked114) (append_get (a:=11) (check_get checked115) (check_get checked116))) (append_get (a:=10) (check_get checked117) (append_get (a:=6) (check_get checked118) (check_get checked119))))))
private theorem partOK5 : GetOK header 1169 Row314CompFiveGraph.part5.get := (append_get (a:=159) (append_get (a:=70) (append_get (a:=38) (append_get (a:=10) (check_get checked120) (append_get (a:=16) (check_get checked121) (check_get checked122))) (append_get (a:=9) (check_get checked123) (append_get (a:=14) (check_get checked124) (check_get checked125)))) (append_get (a:=47) (append_get (a:=15) (check_get checked126) (append_get (a:=17) (check_get checked127) (check_get checked128))) (append_get (a:=13) (check_get checked129) (append_get (a:=13) (check_get checked130) (check_get checked131))))) (append_get (a:=83) (append_get (a:=37) (append_get (a:=12) (check_get checked132) (append_get (a:=12) (check_get checked133) (check_get checked134))) (append_get (a:=17) (check_get checked135) (append_get (a:=16) (check_get checked136) (check_get checked137)))) (append_get (a:=33) (append_get (a:=9) (check_get checked138) (append_get (a:=10) (check_get checked139) (check_get checked140))) (append_get (a:=9) (check_get checked141) (append_get (a:=9) (check_get checked142) (check_get checked143))))))
private theorem partOK6 : GetOK header 1479 Row314CompFiveGraph.part6.get := (append_get (a:=173) (append_get (a:=78) (append_get (a:=37) (append_get (a:=12) (check_get checked144) (append_get (a:=14) (check_get checked145) (check_get checked146))) (append_get (a:=14) (check_get checked147) (append_get (a:=14) (check_get checked148) (check_get checked149)))) (append_get (a:=45) (append_get (a:=13) (check_get checked150) (append_get (a:=15) (check_get checked151) (check_get checked152))) (append_get (a:=15) (check_get checked153) (append_get (a:=15) (check_get checked154) (check_get checked155))))) (append_get (a:=75) (append_get (a:=39) (append_get (a:=20) (check_get checked156) (append_get (a:=9) (check_get checked157) (check_get checked158))) (append_get (a:=13) (check_get checked159) (append_get (a:=12) (check_get checked160) (check_get checked161)))) (append_get (a:=26) (append_get (a:=8) (check_get checked162) (append_get (a:=7) (check_get checked163) (check_get checked164))) (append_get (a:=9) (check_get checked165) (append_get (a:=8) (check_get checked166) (check_get checked167))))))
private theorem partOK7 : GetOK header 1776 Row314CompFiveGraph.part7.get := (append_get (a:=98) (append_get (a:=44) (append_get (a:=22) (append_get (a:=7) (check_get checked168) (append_get (a:=7) (check_get checked169) (check_get checked170))) (append_get (a:=7) (check_get checked171) (append_get (a:=7) (check_get checked172) (check_get checked173)))) (append_get (a:=19) (append_get (a:=6) (check_get checked174) (append_get (a:=7) (check_get checked175) (check_get checked176))) (append_get (a:=9) (check_get checked177) (append_get (a:=8) (check_get checked178) (check_get checked179))))) (append_get (a:=96) (append_get (a:=55) (append_get (a:=18) (check_get checked180) (append_get (a:=17) (check_get checked181) (check_get checked182))) (append_get (a:=11) (check_get checked183) (append_get (a:=17) (check_get checked184) (check_get checked185)))) (append_get (a:=24) (append_get (a:=14) (check_get checked186) (append_get (a:=6) (check_get checked187) (check_get checked188))) (append_get (a:=13) (check_get checked189) (append_get (a:=6) (check_get checked190) (check_get checked191))))))
private theorem partOK8 : GetOK header 2017 Row314CompFiveGraph.part8.get := (append_get (a:=90) (append_get (a:=47) (append_get (a:=27) (append_get (a:=4) (check_get checked192) (append_get (a:=7) (check_get checked193) (check_get checked194))) (append_get (a:=8) (check_get checked195) (append_get (a:=5) (check_get checked196) (check_get checked197)))) (append_get (a:=23) (append_get (a:=7) (check_get checked198) (append_get (a:=7) (check_get checked199) (check_get checked200))) (append_get (a:=10) (check_get checked201) (append_get (a:=5) (check_get checked202) (check_get checked203))))) (append_get (a:=30) (append_get (a:=14) (append_get (a:=4) (check_get checked204) (append_get (a:=5) (check_get checked205) (check_get checked206))) (append_get (a:=5) (check_get checked207) (append_get (a:=6) (check_get checked208) (check_get checked209)))) (append_get (a:=13) (append_get (a:=5) (check_get checked210) (append_get (a:=4) (check_get checked211) (check_get checked212))) (append_get (a:=5) (check_get checked213) (append_get (a:=5) (check_get checked214) (check_get checked215))))))
private theorem partOK9 : GetOK header 2166 Row314CompFiveGraph.part9.get := (append_get (a:=67) (append_get (a:=32) (append_get (a:=18) (append_get (a:=6) (check_get checked216) (append_get (a:=5) (check_get checked217) (check_get checked218))) (append_get (a:=5) (check_get checked219) (append_get (a:=4) (check_get checked220) (check_get checked221)))) (append_get (a:=14) (append_get (a:=4) (check_get checked222) (append_get (a:=5) (check_get checked223) (check_get checked224))) (append_get (a:=5) (check_get checked225) (append_get (a:=7) (check_get checked226) (check_get checked227))))) (append_get (a:=38) (append_get (a:=22) (append_get (a:=10) (check_get checked228) (append_get (a:=6) (check_get checked229) (check_get checked230))) (append_get (a:=6) (check_get checked231) (append_get (a:=5) (check_get checked232) (check_get checked233)))) (append_get (a:=15) (append_get (a:=5) (check_get checked234) (append_get (a:=5) (check_get checked235) (check_get checked236))) (append_get (a:=7) (check_get checked237) (append_get (a:=8) (check_get checked238) (check_get checked239))))))
private theorem partOK10 : GetOK header 2307 Row314CompFiveGraph.part10.get := (append_get (a:=95) (append_get (a:=53) (append_get (a:=31) (append_get (a:=10) (check_get checked240) (append_get (a:=12) (check_get checked241) (check_get checked242))) (append_get (a:=9) (check_get checked243) (append_get (a:=6) (check_get checked244) (check_get checked245)))) (append_get (a:=21) (append_get (a:=10) (check_get checked246) (append_get (a:=5) (check_get checked247) (check_get checked248))) (append_get (a:=5) (check_get checked249) (append_get (a:=6) (check_get checked250) (check_get checked251))))) (append_get (a:=52) (append_get (a:=27) (append_get (a:=7) (check_get checked252) (append_get (a:=11) (check_get checked253) (check_get checked254))) (append_get (a:=6) (check_get checked255) (append_get (a:=14) (check_get checked256) (check_get checked257)))) (append_get (a:=20) (append_get (a:=9) (check_get checked258) (append_get (a:=6) (check_get checked259) (check_get checked260))) (append_get (a:=7) (check_get checked261) (append_get (a:=6) (check_get checked262) (check_get checked263))))))
private theorem partOK11 : GetOK header 2498 Row314CompFiveGraph.part11.get := (append_get (a:=80) (append_get (a:=44) (append_get (a:=25) (append_get (a:=8) (check_get checked264) (append_get (a:=12) (check_get checked265) (check_get checked266))) (append_get (a:=6) (check_get checked267) (append_get (a:=8) (check_get checked268) (check_get checked269)))) (append_get (a:=18) (append_get (a:=6) (check_get checked270) (append_get (a:=5) (check_get checked271) (check_get checked272))) (append_get (a:=5) (check_get checked273) (append_get (a:=6) (check_get checked274) (check_get checked275))))) (append_get (a:=41) (append_get (a:=21) (append_get (a:=8) (check_get checked276) (append_get (a:=7) (check_get checked277) (check_get checked278))) (append_get (a:=7) (check_get checked279) (append_get (a:=7) (check_get checked280) (check_get checked281)))) (append_get (a:=19) (append_get (a:=7) (check_get checked282) (append_get (a:=6) (check_get checked283) (check_get checked284))) (append_get (a:=4) (check_get checked285) (append_get (a:=6) (check_get checked286) (check_get checked287))))))
private theorem partOK12 : GetOK header 2657 Row314CompFiveGraph.part12.get := (append_get (a:=94) (append_get (a:=52) (append_get (a:=22) (append_get (a:=8) (check_get checked288) (append_get (a:=7) (check_get checked289) (check_get checked290))) (append_get (a:=9) (check_get checked291) (append_get (a:=9) (check_get checked292) (check_get checked293)))) (append_get (a:=24) (append_get (a:=10) (check_get checked294) (append_get (a:=8) (check_get checked295) (check_get checked296))) (append_get (a:=6) (check_get checked297) (append_get (a:=6) (check_get checked298) (check_get checked299))))) (append_get (a:=37) (append_get (a:=21) (append_get (a:=6) (check_get checked300) (append_get (a:=9) (check_get checked301) (check_get checked302))) (append_get (a:=5) (check_get checked303) (append_get (a:=6) (check_get checked304) (check_get checked305)))) (append_get (a:=17) (append_get (a:=5) (check_get checked306) (append_get (a:=5) (check_get checked307) (check_get checked308))) (append_get (a:=7) (check_get checked309) (append_get (a:=6) (check_get checked310) (check_get checked311))))))
private theorem partOK13 : GetOK header 2825 Row314CompFiveGraph.part13.get := (append_get (a:=95) (append_get (a:=43) (append_get (a:=14) (append_get (a:=5) (check_get checked312) (append_get (a:=4) (check_get checked313) (check_get checked314))) (append_get (a:=8) (check_get checked315) (append_get (a:=9) (check_get checked316) (check_get checked317)))) (append_get (a:=29) (append_get (a:=8) (check_get checked318) (append_get (a:=10) (check_get checked319) (check_get checked320))) (append_get (a:=8) (check_get checked321) (append_get (a:=7) (check_get checked322) (check_get checked323))))) (append_get (a:=49) (append_get (a:=24) (append_get (a:=7) (check_get checked324) (append_get (a:=7) (check_get checked325) (check_get checked326))) (append_get (a:=8) (check_get checked327) (append_get (a:=9) (check_get checked328) (check_get checked329)))) (append_get (a:=23) (append_get (a:=9) (check_get checked330) (append_get (a:=7) (check_get checked331) (check_get checked332))) (append_get (a:=8) (check_get checked333) (append_get (a:=8) (check_get checked334) (check_get checked335))))))
private theorem partOK14 : GetOK header 3015 Row314CompFiveGraph.part14.get := (append_get (a:=99) (append_get (a:=40) (append_get (a:=22) (append_get (a:=7) (check_get checked336) (append_get (a:=8) (check_get checked337) (check_get checked338))) (append_get (a:=6) (check_get checked339) (append_get (a:=5) (check_get checked340) (check_get checked341)))) (append_get (a:=30) (append_get (a:=8) (check_get checked342) (append_get (a:=12) (check_get checked343) (check_get checked344))) (append_get (a:=8) (check_get checked345) (append_get (a:=10) (check_get checked346) (check_get checked347))))) (append_get (a:=57) (append_get (a:=35) (append_get (a:=10) (check_get checked348) (append_get (a:=9) (check_get checked349) (check_get checked350))) (append_get (a:=6) (check_get checked351) (append_get (a:=7) (check_get checked352) (check_get checked353)))) (append_get (a:=22) (append_get (a:=7) (check_get checked354) (append_get (a:=7) (check_get checked355) (check_get checked356))) (append_get (a:=8) (check_get checked357) (append_get (a:=8) (check_get checked358) (check_get checked359))))))
private theorem partOK15 : GetOK header 3218 Row314CompFiveGraph.part15.get := (append_get (a:=62) (append_get (a:=29) (append_get (a:=16) (append_get (a:=7) (check_get checked360) (append_get (a:=4) (check_get checked361) (check_get checked362))) (append_get (a:=5) (check_get checked363) (append_get (a:=3) (check_get checked364) (check_get checked365)))) (append_get (a:=17) (append_get (a:=4) (check_get checked366) (append_get (a:=8) (check_get checked367) (check_get checked368))) (append_get (a:=5) (check_get checked369) (append_get (a:=6) (check_get checked370) (check_get checked371))))) (append_get (a:=44) (append_get (a:=15) (append_get (a:=6) (check_get checked372) (append_get (a:=5) (check_get checked373) (check_get checked374))) (append_get (a:=9) (check_get checked375) (append_get (a:=10) (check_get checked376) (check_get checked377)))) (append_get (a:=33) (append_get (a:=12) (check_get checked378) (append_get (a:=11) (check_get checked379) (check_get checked380))) (append_get (a:=10) (check_get checked381) (append_get (a:=6) (check_get checked382) (check_get checked383))))))
private theorem partOK16 : GetOK header 3380 Row314CompFiveGraph.part16.get := (append_get (a:=64) (append_get (a:=34) (append_get (a:=20) (append_get (a:=8) (check_get checked384) (append_get (a:=7) (check_get checked385) (check_get checked386))) (append_get (a:=5) (check_get checked387) (append_get (a:=5) (check_get checked388) (check_get checked389)))) (append_get (a:=16) (append_get (a:=5) (check_get checked390) (append_get (a:=6) (check_get checked391) (check_get checked392))) (append_get (a:=6) (check_get checked393) (append_get (a:=4) (check_get checked394) (check_get checked395))))) (append_get (a:=27) (append_get (a:=12) (append_get (a:=4) (check_get checked396) (append_get (a:=4) (check_get checked397) (check_get checked398))) (append_get (a:=5) (check_get checked399) (append_get (a:=5) (check_get checked400) (check_get checked401)))) (append_get (a:=17) (append_get (a:=6) (check_get checked402) (append_get (a:=6) (check_get checked403) (check_get checked404))) (append_get (a:=5) (check_get checked405) (append_get (a:=4) (check_get checked406) (check_get checked407))))))
private theorem partOK17 : GetOK header 3501 Row314CompFiveGraph.part17.get := (append_get (a:=69) (append_get (a:=32) (append_get (a:=14) (append_get (a:=4) (check_get checked408) (append_get (a:=4) (check_get checked409) (check_get checked410))) (append_get (a:=5) (check_get checked411) (append_get (a:=5) (check_get checked412) (check_get checked413)))) (append_get (a:=20) (append_get (a:=8) (check_get checked414) (append_get (a:=6) (check_get checked415) (check_get checked416))) (append_get (a:=7) (check_get checked417) (append_get (a:=5) (check_get checked418) (check_get checked419))))) (append_get (a:=34) (append_get (a:=17) (append_get (a:=7) (check_get checked420) (append_get (a:=5) (check_get checked421) (check_get checked422))) (append_get (a:=5) (check_get checked423) (append_get (a:=6) (check_get checked424) (check_get checked425)))) (append_get (a:=23) (append_get (a:=7) (check_get checked426) (append_get (a:=9) (check_get checked427) (check_get checked428))) (append_get (a:=8) (check_get checked429) (append_get (a:=11) (check_get checked430) (check_get checked431))))))
private theorem partOK18 : GetOK header 3652 Row314CompFiveGraph.part18.get := (append_get (a:=84) (append_get (a:=42) (append_get (a:=20) (append_get (a:=7) (check_get checked432) (append_get (a:=6) (check_get checked433) (check_get checked434))) (append_get (a:=6) (check_get checked435) (append_get (a:=9) (check_get checked436) (check_get checked437)))) (append_get (a:=20) (append_get (a:=6) (check_get checked438) (append_get (a:=7) (check_get checked439) (check_get checked440))) (append_get (a:=8) (check_get checked441) (append_get (a:=6) (check_get checked442) (check_get checked443))))) (append_get (a:=45) (append_get (a:=21) (append_get (a:=7) (check_get checked444) (append_get (a:=9) (check_get checked445) (check_get checked446))) (append_get (a:=6) (check_get checked447) (append_get (a:=8) (check_get checked448) (check_get checked449)))) (append_get (a:=17) (append_get (a:=5) (check_get checked450) (append_get (a:=5) (check_get checked451) (check_get checked452))) (append_get (a:=6) (check_get checked453) (append_get (a:=8) (check_get checked454) (check_get checked455))))))
private theorem partOK19 : GetOK header 3820 Row314CompFiveGraph.part19.get := (append_get (a:=71) (append_get (a:=34) (append_get (a:=18) (append_get (a:=7) (check_get checked456) (append_get (a:=6) (check_get checked457) (check_get checked458))) (append_get (a:=6) (check_get checked459) (append_get (a:=5) (check_get checked460) (check_get checked461)))) (append_get (a:=19) (append_get (a:=8) (check_get checked462) (append_get (a:=5) (check_get checked463) (check_get checked464))) (append_get (a:=7) (check_get checked465) (append_get (a:=5) (check_get checked466) (check_get checked467))))) (append_get (a:=36) (append_get (a:=18) (append_get (a:=7) (check_get checked468) (append_get (a:=6) (check_get checked469) (check_get checked470))) (append_get (a:=6) (check_get checked471) (append_get (a:=6) (check_get checked472) (check_get checked473)))) (append_get (a:=20) (append_get (a:=5) (check_get checked474) (append_get (a:=7) (check_get checked475) (check_get checked476))) (append_get (a:=5) (check_get checked477) (append_get (a:=8) (check_get checked478) (check_get checked479))))))
private theorem partOK20 : GetOK header 3967 Row314CompFiveGraph.part20.get := (append_get (a:=86) (append_get (a:=42) (append_get (a:=20) (append_get (a:=6) (check_get checked480) (append_get (a:=6) (check_get checked481) (check_get checked482))) (append_get (a:=7) (check_get checked483) (append_get (a:=8) (check_get checked484) (check_get checked485)))) (append_get (a:=19) (append_get (a:=5) (check_get checked486) (append_get (a:=8) (check_get checked487) (check_get checked488))) (append_get (a:=7) (check_get checked489) (append_get (a:=8) (check_get checked490) (check_get checked491))))) (append_get (a:=45) (append_get (a:=25) (append_get (a:=7) (check_get checked492) (append_get (a:=8) (check_get checked493) (check_get checked494))) (append_get (a:=7) (check_get checked495) (append_get (a:=6) (check_get checked496) (check_get checked497)))) (append_get (a:=18) (append_get (a:=7) (check_get checked498) (append_get (a:=6) (check_get checked499) (check_get checked500))) (append_get (a:=8) (check_get checked501) (append_get (a:=6) (check_get checked502) (check_get checked503))))))
private theorem partOK21 : GetOK header 4137 Row314CompFiveGraph.part21.get := (append_get (a:=86) (append_get (a:=48) (append_get (a:=22) (append_get (a:=6) (check_get checked504) (append_get (a:=9) (check_get checked505) (check_get checked506))) (append_get (a:=8) (check_get checked507) (append_get (a:=9) (check_get checked508) (check_get checked509)))) (append_get (a:=17) (append_get (a:=6) (check_get checked510) (append_get (a:=6) (check_get checked511) (check_get checked512))) (append_get (a:=7) (check_get checked513) (append_get (a:=8) (check_get checked514) (check_get checked515))))) (append_get (a:=27) (append_get (a:=14) (append_get (a:=6) (check_get checked516) (append_get (a:=4) (check_get checked517) (check_get checked518))) (append_get (a:=3) (check_get checked519) (append_get (a:=5) (check_get checked520) (check_get checked521)))) (append_get (a:=15) (append_get (a:=6) (check_get checked522) (append_get (a:=5) (check_get checked523) (check_get checked524))) (append_get (a:=4) (check_get checked525) (append_get (a:=5) (check_get checked526) (check_get checked527))))))
private theorem partOK22 : GetOK header 4280 Row314CompFiveGraph.part22.get := (append_get (a:=82) (append_get (a:=48) (append_get (a:=22) (append_get (a:=6) (check_get checked528) (append_get (a:=9) (check_get checked529) (check_get checked530))) (append_get (a:=9) (check_get checked531) (append_get (a:=8) (check_get checked532) (check_get checked533)))) (append_get (a:=18) (append_get (a:=7) (check_get checked534) (append_get (a:=6) (check_get checked535) (check_get checked536))) (append_get (a:=6) (check_get checked537) (append_get (a:=6) (check_get checked538) (check_get checked539))))) (append_get (a:=28) (append_get (a:=15) (append_get (a:=5) (check_get checked540) (append_get (a:=5) (check_get checked541) (check_get checked542))) (append_get (a:=4) (check_get checked543) (append_get (a:=4) (check_get checked544) (check_get checked545)))) (append_get (a:=14) (append_get (a:=4) (check_get checked546) (append_get (a:=5) (check_get checked547) (check_get checked548))) (append_get (a:=5) (check_get checked549) (append_get (a:=6) (check_get checked550) (check_get checked551))))))
private theorem partOK23 : GetOK header 4422 Row314CompFiveGraph.part23.get := (append_get (a:=83) (append_get (a:=37) (append_get (a:=18) (append_get (a:=8) (check_get checked552) (append_get (a:=5) (check_get checked553) (check_get checked554))) (append_get (a:=5) (check_get checked555) (append_get (a:=6) (check_get checked556) (check_get checked557)))) (append_get (a:=23) (append_get (a:=11) (check_get checked558) (append_get (a:=7) (check_get checked559) (check_get checked560))) (append_get (a:=7) (check_get checked561) (append_get (a:=9) (check_get checked562) (check_get checked563))))) (append_get (a:=34) (append_get (a:=18) (append_get (a:=6) (check_get checked564) (append_get (a:=6) (check_get checked565) (check_get checked566))) (append_get (a:=5) (check_get checked567) (append_get (a:=5) (check_get checked568) (check_get checked569)))) (append_get (a:=22) (append_get (a:=9) (check_get checked570) (append_get (a:=6) (check_get checked571) (check_get checked572))) (append_get (a:=6) (check_get checked573) (append_get (a:=7) (check_get checked574) (check_get checked575))))))
private theorem partOK24 : GetOK header 4580 Row314CompFiveGraph.part24.get := (append_get (a:=80) (append_get (a:=36) (append_get (a:=19) (append_get (a:=6) (check_get checked576) (append_get (a:=7) (check_get checked577) (check_get checked578))) (append_get (a:=5) (check_get checked579) (append_get (a:=7) (check_get checked580) (check_get checked581)))) (append_get (a:=21) (append_get (a:=7) (check_get checked582) (append_get (a:=6) (check_get checked583) (check_get checked584))) (append_get (a:=8) (check_get checked585) (append_get (a:=7) (check_get checked586) (check_get checked587))))) (append_get (a:=41) (append_get (a:=20) (append_get (a:=6) (check_get checked588) (append_get (a:=8) (check_get checked589) (check_get checked590))) (append_get (a:=8) (check_get checked591) (append_get (a:=7) (check_get checked592) (check_get checked593)))) (append_get (a:=22) (append_get (a:=7) (check_get checked594) (append_get (a:=7) (check_get checked595) (check_get checked596))) (append_get (a:=9) (check_get checked597) (append_get (a:=8) (check_get checked598) (check_get checked599))))))
private theorem partOK25 : GetOK header 4748 Row314CompFiveGraph.part25.get := (append_get (a:=56) (append_get (a:=25) (append_get (a:=13) (append_get (a:=7) (check_get checked600) (check_get checked601)) (append_get (a:=3) (check_get checked602) (append_get (a:=4) (check_get checked603) (check_get checked604)))) (append_get (a:=8) (append_get (a:=4) (check_get checked605) (check_get checked606)) (append_get (a:=7) (check_get checked607) (append_get (a:=6) (check_get checked608) (check_get checked609))))) (append_get (a:=28) (append_get (a:=12) (append_get (a:=7) (check_get checked610) (check_get checked611)) (append_get (a:=5) (check_get checked612) (append_get (a:=5) (check_get checked613) (check_get checked614)))) (append_get (a:=16) (append_get (a:=6) (check_get checked615) (append_get (a:=5) (check_get checked616) (check_get checked617))) (append_get (a:=6) (check_get checked618) (append_get (a:=6) (check_get checked619) (check_get checked620))))))
private theorem bookOK : GetOK header 0 Row314CompFiveGraph.book.get := (append_get (a:=2825) (append_get (a:=1479) (append_get (a:=674) (append_get (a:=189) partOK0 (append_get (a:=199) partOK1 partOK2)) (append_get (a:=232) partOK3 (append_get (a:=263) partOK4 partOK5))) (append_get (a:=687) (append_get (a:=297) partOK6 (append_get (a:=241) partOK7 partOK8)) (append_get (a:=332) (append_get (a:=141) partOK9 partOK10) (append_get (a:=159) partOK11 partOK12)))) (append_get (a:=995) (append_get (a:=555) (append_get (a:=190) partOK13 (append_get (a:=203) partOK14 partOK15)) (append_get (a:=121) partOK16 (append_get (a:=151) partOK17 partOK18))) (append_get (a:=460) (append_get (a:=147) partOK19 (append_get (a:=170) partOK20 partOK21)) (append_get (a:=300) (append_get (a:=142) partOK22 partOK23) (append_get (a:=168) partOK24 partOK25)))))

theorem used_sides (i u z : ℕ)
    (hit : Row314CompFiveGraph.Used i u
      (46310470692076583892370+153177439332441840943104*z)) :
    Row314CompFiveGraph.Used i u (38158651998476189074+126214320739011526656*z) ∧
    Row314CompFiveGraph.Used i u (67837603552846558354+224381014647131602944*z) ∧
    Row314CompFiveGraph.Used i u (8479700444105819794+28047626830891450368*z) ∧
    Row314CompFiveGraph.Used i u (40200061364649811090+132966527198300209152*z) ∧
    Row314CompFiveGraph.Used i u (180900276140924149906+598349372392350941184*z) ∧
    Row314CompFiveGraph.Used i u (5025007670581226386+16620815899787526144*z) ∧
    Row314CompFiveGraph.Used i u (1447202209127393248210+4786794979138807529472*z) ∧
    Row314CompFiveGraph.Used i u (1447202209127393247634+4786794979138807529472*z) ∧
    Row314CompFiveGraph.Used i u (7537511505871839826+24931223849681289216*z) := by
  have h0 := terminal_transfer bookOK hit z rfl ⟨⟨38158651998476189074,126214320739011526656⟩,32768,27⟩ (by decide +kernel)
  have h1 := terminal_transfer bookOK hit z rfl ⟨⟨67837603552846558354,224381014647131602944⟩,2048,3⟩ (by decide +kernel)
  have h2 := terminal_transfer bookOK hit z rfl ⟨⟨8479700444105819794,28047626830891450368⟩,16384,3⟩ (by decide +kernel)
  have h3 := terminal_transfer bookOK hit z rfl ⟨⟨40200061364649811090,132966527198300209152⟩,1152,1⟩ (by decide +kernel)
  have h4 := terminal_transfer bookOK hit z rfl ⟨⟨180900276140924149906,598349372392350941184⟩,256,1⟩ (by decide +kernel)
  have h5 := terminal_transfer bookOK hit z rfl ⟨⟨5025007670581226386,16620815899787526144⟩,9216,1⟩ (by decide +kernel)
  have h6 := terminal_transfer bookOK hit z rfl ⟨⟨1447202209127393248210,4786794979138807529472⟩,32,1⟩ (by decide +kernel)
  have h7 := terminal_transfer bookOK hit z rfl ⟨⟨1447202209127393247634,4786794979138807529472⟩,32,1⟩ (by decide +kernel)
  have h8 := terminal_transfer bookOK hit z rfl ⟨⟨7537511505871839826,24931223849681289216⟩,6144,1⟩ (by decide +kernel)
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩

theorem terminal_sides (h z : ℕ)
    (hit : Row314CostedPointed.terminal h
      (46310470692076583892370+153177439332441840943104*z)) :
    Row314CostedPointed.terminal h (38158651998476189074+126214320739011526656*z) ∧
    Row314CostedPointed.terminal h (67837603552846558354+224381014647131602944*z) ∧
    Row314CostedPointed.terminal h (8479700444105819794+28047626830891450368*z) ∧
    Row314CostedPointed.terminal h (40200061364649811090+132966527198300209152*z) ∧
    Row314CostedPointed.terminal h (180900276140924149906+598349372392350941184*z) ∧
    Row314CostedPointed.terminal h (5025007670581226386+16620815899787526144*z) ∧
    Row314CostedPointed.terminal h (1447202209127393248210+4786794979138807529472*z) ∧
    Row314CostedPointed.terminal h (1447202209127393247634+4786794979138807529472*z) ∧
    Row314CostedPointed.terminal h (7537511505871839826+24931223849681289216*z) := by
  obtain ⟨q,selected,used,budget⟩ := hit
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := used_sides _ _ z used
  have b0 : (38158651998476189074+126214320739011526656*z)≤q.claim.fee*Row314CommonRank.parent h := (Nat.le_of_lt (side_lt ⟨⟨38158651998476189074,126214320739011526656⟩,32768,27⟩ (by decide +kernel) z)).trans budget
  have b1 : (67837603552846558354+224381014647131602944*z)≤q.claim.fee*Row314CommonRank.parent h := (Nat.le_of_lt (side_lt ⟨⟨67837603552846558354,224381014647131602944⟩,2048,3⟩ (by decide +kernel) z)).trans budget
  have b2 : (8479700444105819794+28047626830891450368*z)≤q.claim.fee*Row314CommonRank.parent h := (Nat.le_of_lt (side_lt ⟨⟨8479700444105819794,28047626830891450368⟩,16384,3⟩ (by decide +kernel) z)).trans budget
  have b3 : (40200061364649811090+132966527198300209152*z)≤q.claim.fee*Row314CommonRank.parent h := (Nat.le_of_lt (side_lt ⟨⟨40200061364649811090,132966527198300209152⟩,1152,1⟩ (by decide +kernel) z)).trans budget
  have b4 : (180900276140924149906+598349372392350941184*z)≤q.claim.fee*Row314CommonRank.parent h := (Nat.le_of_lt (side_lt ⟨⟨180900276140924149906,598349372392350941184⟩,256,1⟩ (by decide +kernel) z)).trans budget
  have b5 : (5025007670581226386+16620815899787526144*z)≤q.claim.fee*Row314CommonRank.parent h := (Nat.le_of_lt (side_lt ⟨⟨5025007670581226386,16620815899787526144⟩,9216,1⟩ (by decide +kernel) z)).trans budget
  have b6 : (1447202209127393248210+4786794979138807529472*z)≤q.claim.fee*Row314CommonRank.parent h := (Nat.le_of_lt (side_lt ⟨⟨1447202209127393248210,4786794979138807529472⟩,32,1⟩ (by decide +kernel) z)).trans budget
  have b7 : (1447202209127393247634+4786794979138807529472*z)≤q.claim.fee*Row314CommonRank.parent h := (Nat.le_of_lt (side_lt ⟨⟨1447202209127393247634,4786794979138807529472⟩,32,1⟩ (by decide +kernel) z)).trans budget
  have b8 : (7537511505871839826+24931223849681289216*z)≤q.claim.fee*Row314CommonRank.parent h := (Nat.le_of_lt (side_lt ⟨⟨7537511505871839826,24931223849681289216⟩,6144,1⟩ (by decide +kernel) z)).trans budget
  exact ⟨⟨q,selected,h0,b0⟩,⟨q,selected,h1,b1⟩,⟨q,selected,h2,b2⟩,⟨q,selected,h3,b3⟩,⟨q,selected,h4,b4⟩,⟨q,selected,h5,b5⟩,⟨q,selected,h6,b6⟩,⟨q,selected,h7,b7⟩,⟨q,selected,h8,b8⟩⟩

#print axioms used_sides
#print axioms terminal_sides
end CollatzConjecture.Row314TerminalSiblings2017
