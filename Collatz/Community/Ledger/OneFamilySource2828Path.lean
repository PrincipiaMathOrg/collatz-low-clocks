import Collatz.Community.Ledger.OneFamilySourcePathReduction
import Collatz.Community.Ledger.OneFamilySparse14567

namespace CollatzConjecture.OneFamilySource2828

open TriplingOneFamilySparseRequests (RequestRay source parent Q)
open TriplingMersenneSupport (paperRequests S)
open OneFamilySourcePathReduction (Live Issued Path)
open OneFamilyChainEndToEnd (V)
private def decoderFactors
    {rows : ℕ → ℕ → ℕ → List RequestRay} {packed : String → ℕ}
    (_ : paperRequests = TriplingMersenneSupport.initialRequests ++ TriplingMersenneSupport.chunks.flatMap
      (fun r => rows r.1 r.2.1 (packed r.2.2))) := (rows, packed)

private abbrev originalRows := (decoderFactors (by rfl)).1
private abbrev originalPacked := (decoderFactors (by rfl)).2

private def digitFactor {digit : Char → ℕ}
    (_ : originalPacked = fun s => s.toList.foldr (fun c n => digit c + 64*n) 0) := digit

private abbrev originalDigit := digitFactor (by rfl)

private theorem asynchronous (h i a b p q u : ℕ)
    (head : shortcutStep^[h] a = shortcutStep^[i] b)
    (slope : shortcutSlope h a*p = shortcutSlope i b*q) :
    shortcutStep^[h] (a+2^h*(p*u)) = shortcutStep^[i] (b+2^i*(q*u)) := by
  rw [shortcutIterate_add_pow, shortcutIterate_add_pow, head, ← Nat.mul_assoc,
    slope, Nat.mul_assoc]

private theorem chunk_mem (r : RequestRay) (j n prev bits : ℕ) (cs : List Char)
    (literal : TriplingMersenneSupport.chunks[j]! = (n,prev,String.ofList cs))
    (valid : j < TriplingMersenneSupport.chunks.length)
    (code : cs.foldr (fun c k => originalDigit c + 64*k) 0 = bits)
    (mem : r ∈ originalRows n prev bits) : r ∈ paperRequests := by
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨TriplingMersenneSupport.chunks[j]!, ?_, ?_⟩
  · rw [getElem!_pos _ j valid]
    exact List.getElem_mem ..
  · rw [literal]
    change r ∈ originalRows n prev (originalPacked (String.ofList cs))
    change r ∈ originalRows n prev ((String.ofList cs).toList.foldr (fun c k => originalDigit c + 64*k) 0)
    rw [String.toList_ofList,code]
    exact mem


def buyer (u : ℕ) := 378082666+339738624*u
def first (u : ℕ) := 179441578+161243136*u
def second (u : ℕ) := 336073546+301989888*u
def issuer (u : ℕ) := 553831+497664*u
def root : RequestRay := ⟨553831,497664,378082666,339738624⟩
def rD : RequestRay := ⟨553831,497664,179441578,161243136⟩
def rE : RequestRay := ⟨553831,497664,336073546,301989888⟩
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

private theorem mem_root : root ∈ paperRequests := by
  exact chunk_mem _ 44 64 913255 33913946227849769435516845109891855078534708496795902494954840356388944726917375557173194869108349868540051913828945998202519147628178248575862513531850542086503306676752305884428244958758487621350916724095228045658027348195391437956772181580679362802593694671080 ['o','D','u','f','6','4','U','W','R','s','p','l','H','Q','R','j','D','A','K','r','W','J','D','N','H','a','8','o','j','T','Z','N','V','y','Q','z','h','G','P','6','4','U','W','n','N','x','m','W','e','Q','5','A','I','O','K','J','6','Z','e','U','r','x','B','A','l','V','n','G','H','A','U','W','n','K','N','O','A','o','s','W','X','j','D','A','K','r','O','N','O','A','o','s','a','I','e','H','x','n','Q','8','H','I','i','N','g','6','F','C','A','o','s','K','h','A','A','K','r','I','2','A','a','V','h','A','A','K','r','I','2','A','a','s','G','N','a','0','o','R','X','i','d','A','1','t','T','E'] (by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem issued_root (u : ℕ) : Issued paperRequests (issuer u) (buyer u) := by
  refine ⟨root,mem_root,u,rfl,rfl,by decide,?_,?_⟩ <;> dsimp [buyer] <;> omega
private theorem mem_rD : rD ∈ paperRequests := by
  exact chunk_mem _ 44 64 913255 33913946227849769435516845109891855078534708496795902494954840356388944726917375557173194869108349868540051913828945998202519147628178248575862513531850542086503306676752305884428244958758487621350916724095228045658027348195391437956772181580679362802593694671080 ['o','D','u','f','6','4','U','W','R','s','p','l','H','Q','R','j','D','A','K','r','W','J','D','N','H','a','8','o','j','T','Z','N','V','y','Q','z','h','G','P','6','4','U','W','n','N','x','m','W','e','Q','5','A','I','O','K','J','6','Z','e','U','r','x','B','A','l','V','n','G','H','A','U','W','n','K','N','O','A','o','s','W','X','j','D','A','K','r','O','N','O','A','o','s','a','I','e','H','x','n','Q','8','H','I','i','N','g','6','F','C','A','o','s','K','h','A','A','K','r','I','2','A','a','V','h','A','A','K','r','I','2','A','a','s','G','N','a','0','o','R','X','i','d','A','1','t','T','E'] (by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem issued_rD (u : ℕ) : Issued paperRequests (issuer u) (first u) := by
  refine ⟨rD,mem_rD,u,rfl,rfl,by decide,?_,?_⟩ <;> dsimp [first] <;> omega
private theorem mem_rE : rE ∈ paperRequests := by
  exact chunk_mem _ 44 64 913255 33913946227849769435516845109891855078534708496795902494954840356388944726917375557173194869108349868540051913828945998202519147628178248575862513531850542086503306676752305884428244958758487621350916724095228045658027348195391437956772181580679362802593694671080 ['o','D','u','f','6','4','U','W','R','s','p','l','H','Q','R','j','D','A','K','r','W','J','D','N','H','a','8','o','j','T','Z','N','V','y','Q','z','h','G','P','6','4','U','W','n','N','x','m','W','e','Q','5','A','I','O','K','J','6','Z','e','U','r','x','B','A','l','V','n','G','H','A','U','W','n','K','N','O','A','o','s','W','X','j','D','A','K','r','O','N','O','A','o','s','a','I','e','H','x','n','Q','8','H','I','i','N','g','6','F','C','A','o','s','K','h','A','A','K','r','I','2','A','a','V','h','A','A','K','r','I','2','A','a','s','G','N','a','0','o','R','X','i','d','A','1','t','T','E'] (by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem issued_rE (u : ℕ) : Issued paperRequests (issuer u) (second u) := by
  refine ⟨rE,mem_rE,u,rfl,rfl,by decide,?_,?_⟩ <;> dsimp [second] <;> omega
set_option maxRecDepth 8000
private theorem even_lo (k:ℕ) : shortcutStep^[23] (buyer (2*k))=shortcutStep^[14] (first (2*k)) := by
  have l : buyer (2*k)=378082666+2^23*(81*k) := by dsimp [buyer]; omega
  have r : first (2*k)=179441578+2^14*(19683*k) := by dsimp [first]; omega
  rw [l,r]
  exact asynchronous _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem even_hi (k:ℕ) : shortcutStep^[0] (9*first (2*k)-1)=shortcutStep^[9] (9*buyer (2*k)-1) := by
  have l : 9*first (2*k)-1=1614974201+2^0*(2902376448*k) := by dsimp [first]; omega
  have r : 9*buyer (2*k)-1=3402743993+2^9*(11943936*k) := by dsimp [buyer]; omega
  rw [l,r]
  exact asynchronous _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem odd_lo (k:ℕ) : shortcutStep^[16] (buyer (1+2*k))=shortcutStep^[19] (second (1+2*k)) := by
  have l : buyer (1+2*k)=717821290+2^16*(10368*k) := by dsimp [buyer]; omega
  have r : second (1+2*k)=638063434+2^19*(1152*k) := by dsimp [second]; omega
  rw [l,r]
  exact asynchronous _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem odd_mid (k:ℕ) : shortcutStep^[26] (9*second (1+2*k)-1)=shortcutStep^[14] (first (1+2*k)) := by
  have l : 9*second (1+2*k)-1=5742570905+2^26*(81*k) := by dsimp [second]; omega
  have r : first (1+2*k)=340684714+2^14*(19683*k) := by dsimp [first]; omega
  rw [l,r]
  exact asynchronous _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem odd_hi (k:ℕ) : shortcutStep^[0] (9*first (1+2*k)-1)=shortcutStep^[9] (9*buyer (1+2*k)-1) := by
  have l : 9*first (1+2*k)-1=3066162425+2^0*(2902376448*k) := by dsimp [first]; omega
  have r : 9*buyer (1+2*k)-1=6460391609+2^9*(11943936*k) := by dsimp [buyer]; omega
  rw [l,r]
  exact asynchronous _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem trace (u : ℕ) : Path paperRequests (issuer u) (buyer u) (buyer u) (9*buyer u-1) := by
  have f : first u < buyer u := by dsimp [first,buyer]; omega
  have e : second u < buyer u := by dsimp [second,buyer]; omega
  obtain ⟨k,hu|hu⟩ : ∃ k, u=2*k ∨ u=1+2*k := ⟨u/2,by omega⟩
  · subst u
    exact .trans (.ordinary (even_lo k)) (.trans (.ticket (issued_rD _) f) (.ordinary (even_hi k)))
  · subst u
    exact .trans (.ordinary (odd_lo k)) (.trans (.ticket (issued_rE _) e)
      (.trans (.ordinary (odd_mid k)) (.trans (.ticket (issued_rD _) f) (.ordinary (odd_hi k)))))

/-- This actual removed request can be omitted even from the original SourceRule. -/
theorem prune : TriplingOneFamilySparseRequests.SourceRule paperRequests →
    TriplingOneFamilySparseRequests.SourceRule (paperRequests.filter (fun r => decide (r≠root))) := by
  intro rule
  apply OneFamilySourcePathReduction.prune_rule rule
  intro r mem t _ removed
  have eq : r=root := by
    by_contra ne
    exact removed (List.mem_filter.mpr ⟨mem,decide_eq_true ne⟩)
  subst r
  exact trace t

theorem pay_live {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (u : ℕ) (lives : Live (issuer u)) (low : TriplingAgreementBelowWith V P (buyer u)) :
    Q P (buyer u) :=
  OneFamilySourcePathReduction.pay_path inv
    (OneFamilySourcePathReduction.kept_of_issued (issued_root u) lives) lives (trace u) low

end CollatzConjecture.OneFamilySource2828
