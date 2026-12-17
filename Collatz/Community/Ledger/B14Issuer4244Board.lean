/- B14 issuer 4244 whole-progression contacts (mali n-be96846afa; board kolpakovalexander).
Standalone shortcut arithmetic only: no ledger import, no Paid/Residual claim.
-/
namespace B14Issuer4244Board

def step (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

def iter : Nat -> Nat -> Nat
  | 0, n => n
  | k + 1, n => step (iter k n)

theorem iter_succ (k n : Nat) : iter (k + 1) n = step (iter k n) := rfl

def ownerS (t : Nat) : Nat := 833545882162 + 1174136684544 * t
def buyerB (t : Nat) : Nat := 30007651757842 + 42268920643584 * t
def donorD48 (t : Nat) : Nat := 5395285228017970 + 7599824371187712 * t

theorem buyer_eq (t : Nat) : buyerB t = 36 * ownerS t + 10 := by
  unfold buyerB ownerS; omega


theorem merged_owner (u : Nat) : iter 39 (382427968358962 + 1202315964973056 * u) = 269502253121 + 847288609443 * u := by
  have h0 : iter 0 (382427968358962 + 1202315964973056 * u) = 382427968358962 + 1202315964973056 * u := rfl
  have h1 : iter 1 (382427968358962 + 1202315964973056 * u) = 191213984179481 + 601157982486528 * u := by
    rw [iter_succ, h0]
    have hp : (382427968358962 + 1202315964973056 * u) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h2 : iter 2 (382427968358962 + 1202315964973056 * u) = 286820976269222 + 901736973729792 * u := by
    rw [iter_succ, h1]
    have hp : (191213984179481 + 601157982486528 * u) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h3 : iter 3 (382427968358962 + 1202315964973056 * u) = 143410488134611 + 450868486864896 * u := by
    rw [iter_succ, h2]
    have hp : (286820976269222 + 901736973729792 * u) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h4 : iter 4 (382427968358962 + 1202315964973056 * u) = 215115732201917 + 676302730297344 * u := by
    rw [iter_succ, h3]
    have hp : (143410488134611 + 450868486864896 * u) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h5 : iter 5 (382427968358962 + 1202315964973056 * u) = 322673598302876 + 1014454095446016 * u := by
    rw [iter_succ, h4]
    have hp : (215115732201917 + 676302730297344 * u) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h6 : iter 6 (382427968358962 + 1202315964973056 * u) = 161336799151438 + 507227047723008 * u := by
    rw [iter_succ, h5]
    have hp : (322673598302876 + 1014454095446016 * u) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h7 : iter 7 (382427968358962 + 1202315964973056 * u) = 80668399575719 + 253613523861504 * u := by
    rw [iter_succ, h6]
    have hp : (161336799151438 + 507227047723008 * u) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h8 : iter 8 (382427968358962 + 1202315964973056 * u) = 121002599363579 + 380420285792256 * u := by
    rw [iter_succ, h7]
    have hp : (80668399575719 + 253613523861504 * u) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h9 : iter 9 (382427968358962 + 1202315964973056 * u) = 181503899045369 + 570630428688384 * u := by
    rw [iter_succ, h8]
    have hp : (121002599363579 + 380420285792256 * u) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h10 : iter 10 (382427968358962 + 1202315964973056 * u) = 272255848568054 + 855945643032576 * u := by
    rw [iter_succ, h9]
    have hp : (181503899045369 + 570630428688384 * u) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h11 : iter 11 (382427968358962 + 1202315964973056 * u) = 136127924284027 + 427972821516288 * u := by
    rw [iter_succ, h10]
    have hp : (272255848568054 + 855945643032576 * u) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h12 : iter 12 (382427968358962 + 1202315964973056 * u) = 204191886426041 + 641959232274432 * u := by
    rw [iter_succ, h11]
    have hp : (136127924284027 + 427972821516288 * u) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h13 : iter 13 (382427968358962 + 1202315964973056 * u) = 306287829639062 + 962938848411648 * u := by
    rw [iter_succ, h12]
    have hp : (204191886426041 + 641959232274432 * u) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h14 : iter 14 (382427968358962 + 1202315964973056 * u) = 153143914819531 + 481469424205824 * u := by
    rw [iter_succ, h13]
    have hp : (306287829639062 + 962938848411648 * u) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h15 : iter 15 (382427968358962 + 1202315964973056 * u) = 229715872229297 + 722204136308736 * u := by
    rw [iter_succ, h14]
    have hp : (153143914819531 + 481469424205824 * u) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h16 : iter 16 (382427968358962 + 1202315964973056 * u) = 344573808343946 + 1083306204463104 * u := by
    rw [iter_succ, h15]
    have hp : (229715872229297 + 722204136308736 * u) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h17 : iter 17 (382427968358962 + 1202315964973056 * u) = 172286904171973 + 541653102231552 * u := by
    rw [iter_succ, h16]
    have hp : (344573808343946 + 1083306204463104 * u) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h18 : iter 18 (382427968358962 + 1202315964973056 * u) = 258430356257960 + 812479653347328 * u := by
    rw [iter_succ, h17]
    have hp : (172286904171973 + 541653102231552 * u) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h19 : iter 19 (382427968358962 + 1202315964973056 * u) = 129215178128980 + 406239826673664 * u := by
    rw [iter_succ, h18]
    have hp : (258430356257960 + 812479653347328 * u) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h20 : iter 20 (382427968358962 + 1202315964973056 * u) = 64607589064490 + 203119913336832 * u := by
    rw [iter_succ, h19]
    have hp : (129215178128980 + 406239826673664 * u) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h21 : iter 21 (382427968358962 + 1202315964973056 * u) = 32303794532245 + 101559956668416 * u := by
    rw [iter_succ, h20]
    have hp : (64607589064490 + 203119913336832 * u) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h22 : iter 22 (382427968358962 + 1202315964973056 * u) = 48455691798368 + 152339935002624 * u := by
    rw [iter_succ, h21]
    have hp : (32303794532245 + 101559956668416 * u) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h23 : iter 23 (382427968358962 + 1202315964973056 * u) = 24227845899184 + 76169967501312 * u := by
    rw [iter_succ, h22]
    have hp : (48455691798368 + 152339935002624 * u) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h24 : iter 24 (382427968358962 + 1202315964973056 * u) = 12113922949592 + 38084983750656 * u := by
    rw [iter_succ, h23]
    have hp : (24227845899184 + 76169967501312 * u) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h25 : iter 25 (382427968358962 + 1202315964973056 * u) = 6056961474796 + 19042491875328 * u := by
    rw [iter_succ, h24]
    have hp : (12113922949592 + 38084983750656 * u) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h26 : iter 26 (382427968358962 + 1202315964973056 * u) = 3028480737398 + 9521245937664 * u := by
    rw [iter_succ, h25]
    have hp : (6056961474796 + 19042491875328 * u) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h27 : iter 27 (382427968358962 + 1202315964973056 * u) = 1514240368699 + 4760622968832 * u := by
    rw [iter_succ, h26]
    have hp : (3028480737398 + 9521245937664 * u) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h28 : iter 28 (382427968358962 + 1202315964973056 * u) = 2271360553049 + 7140934453248 * u := by
    rw [iter_succ, h27]
    have hp : (1514240368699 + 4760622968832 * u) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h29 : iter 29 (382427968358962 + 1202315964973056 * u) = 3407040829574 + 10711401679872 * u := by
    rw [iter_succ, h28]
    have hp : (2271360553049 + 7140934453248 * u) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h30 : iter 30 (382427968358962 + 1202315964973056 * u) = 1703520414787 + 5355700839936 * u := by
    rw [iter_succ, h29]
    have hp : (3407040829574 + 10711401679872 * u) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h31 : iter 31 (382427968358962 + 1202315964973056 * u) = 2555280622181 + 8033551259904 * u := by
    rw [iter_succ, h30]
    have hp : (1703520414787 + 5355700839936 * u) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h32 : iter 32 (382427968358962 + 1202315964973056 * u) = 3832920933272 + 12050326889856 * u := by
    rw [iter_succ, h31]
    have hp : (2555280622181 + 8033551259904 * u) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h33 : iter 33 (382427968358962 + 1202315964973056 * u) = 1916460466636 + 6025163444928 * u := by
    rw [iter_succ, h32]
    have hp : (3832920933272 + 12050326889856 * u) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h34 : iter 34 (382427968358962 + 1202315964973056 * u) = 958230233318 + 3012581722464 * u := by
    rw [iter_succ, h33]
    have hp : (1916460466636 + 6025163444928 * u) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h35 : iter 35 (382427968358962 + 1202315964973056 * u) = 479115116659 + 1506290861232 * u := by
    rw [iter_succ, h34]
    have hp : (958230233318 + 3012581722464 * u) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h36 : iter 36 (382427968358962 + 1202315964973056 * u) = 718672674989 + 2259436291848 * u := by
    rw [iter_succ, h35]
    have hp : (479115116659 + 1506290861232 * u) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h37 : iter 37 (382427968358962 + 1202315964973056 * u) = 1078009012484 + 3389154437772 * u := by
    rw [iter_succ, h36]
    have hp : (718672674989 + 2259436291848 * u) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h38 : iter 38 (382427968358962 + 1202315964973056 * u) = 539004506242 + 1694577218886 * u := by
    rw [iter_succ, h37]
    have hp : (1078009012484 + 3389154437772 * u) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h39 : iter 39 (382427968358962 + 1202315964973056 * u) = 269502253121 + 847288609443 * u := by
    rw [iter_succ, h38]
    have hp : (539004506242 + 1694577218886 * u) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  exact h39

theorem merged_companion (u : Nat) : iter 39 (3441851715230657 + 10820843684757504 * u) = 269502253121 + 847288609443 * u := by
  have h0 : iter 0 (3441851715230657 + 10820843684757504 * u) = 3441851715230657 + 10820843684757504 * u := rfl
  have h1 : iter 1 (3441851715230657 + 10820843684757504 * u) = 5162777572845986 + 16231265527136256 * u := by
    rw [iter_succ, h0]
    have hp : (3441851715230657 + 10820843684757504 * u) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h2 : iter 2 (3441851715230657 + 10820843684757504 * u) = 2581388786422993 + 8115632763568128 * u := by
    rw [iter_succ, h1]
    have hp : (5162777572845986 + 16231265527136256 * u) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h3 : iter 3 (3441851715230657 + 10820843684757504 * u) = 3872083179634490 + 12173449145352192 * u := by
    rw [iter_succ, h2]
    have hp : (2581388786422993 + 8115632763568128 * u) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h4 : iter 4 (3441851715230657 + 10820843684757504 * u) = 1936041589817245 + 6086724572676096 * u := by
    rw [iter_succ, h3]
    have hp : (3872083179634490 + 12173449145352192 * u) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h5 : iter 5 (3441851715230657 + 10820843684757504 * u) = 2904062384725868 + 9130086859014144 * u := by
    rw [iter_succ, h4]
    have hp : (1936041589817245 + 6086724572676096 * u) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h6 : iter 6 (3441851715230657 + 10820843684757504 * u) = 1452031192362934 + 4565043429507072 * u := by
    rw [iter_succ, h5]
    have hp : (2904062384725868 + 9130086859014144 * u) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h7 : iter 7 (3441851715230657 + 10820843684757504 * u) = 726015596181467 + 2282521714753536 * u := by
    rw [iter_succ, h6]
    have hp : (1452031192362934 + 4565043429507072 * u) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h8 : iter 8 (3441851715230657 + 10820843684757504 * u) = 1089023394272201 + 3423782572130304 * u := by
    rw [iter_succ, h7]
    have hp : (726015596181467 + 2282521714753536 * u) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h9 : iter 9 (3441851715230657 + 10820843684757504 * u) = 1633535091408302 + 5135673858195456 * u := by
    rw [iter_succ, h8]
    have hp : (1089023394272201 + 3423782572130304 * u) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h10 : iter 10 (3441851715230657 + 10820843684757504 * u) = 816767545704151 + 2567836929097728 * u := by
    rw [iter_succ, h9]
    have hp : (1633535091408302 + 5135673858195456 * u) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h11 : iter 11 (3441851715230657 + 10820843684757504 * u) = 1225151318556227 + 3851755393646592 * u := by
    rw [iter_succ, h10]
    have hp : (816767545704151 + 2567836929097728 * u) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h12 : iter 12 (3441851715230657 + 10820843684757504 * u) = 1837726977834341 + 5777633090469888 * u := by
    rw [iter_succ, h11]
    have hp : (1225151318556227 + 3851755393646592 * u) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h13 : iter 13 (3441851715230657 + 10820843684757504 * u) = 2756590466751512 + 8666449635704832 * u := by
    rw [iter_succ, h12]
    have hp : (1837726977834341 + 5777633090469888 * u) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h14 : iter 14 (3441851715230657 + 10820843684757504 * u) = 1378295233375756 + 4333224817852416 * u := by
    rw [iter_succ, h13]
    have hp : (2756590466751512 + 8666449635704832 * u) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h15 : iter 15 (3441851715230657 + 10820843684757504 * u) = 689147616687878 + 2166612408926208 * u := by
    rw [iter_succ, h14]
    have hp : (1378295233375756 + 4333224817852416 * u) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h16 : iter 16 (3441851715230657 + 10820843684757504 * u) = 344573808343939 + 1083306204463104 * u := by
    rw [iter_succ, h15]
    have hp : (689147616687878 + 2166612408926208 * u) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h17 : iter 17 (3441851715230657 + 10820843684757504 * u) = 516860712515909 + 1624959306694656 * u := by
    rw [iter_succ, h16]
    have hp : (344573808343939 + 1083306204463104 * u) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h18 : iter 18 (3441851715230657 + 10820843684757504 * u) = 775291068773864 + 2437438960041984 * u := by
    rw [iter_succ, h17]
    have hp : (516860712515909 + 1624959306694656 * u) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h19 : iter 19 (3441851715230657 + 10820843684757504 * u) = 387645534386932 + 1218719480020992 * u := by
    rw [iter_succ, h18]
    have hp : (775291068773864 + 2437438960041984 * u) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h20 : iter 20 (3441851715230657 + 10820843684757504 * u) = 193822767193466 + 609359740010496 * u := by
    rw [iter_succ, h19]
    have hp : (387645534386932 + 1218719480020992 * u) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h21 : iter 21 (3441851715230657 + 10820843684757504 * u) = 96911383596733 + 304679870005248 * u := by
    rw [iter_succ, h20]
    have hp : (193822767193466 + 609359740010496 * u) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h22 : iter 22 (3441851715230657 + 10820843684757504 * u) = 145367075395100 + 457019805007872 * u := by
    rw [iter_succ, h21]
    have hp : (96911383596733 + 304679870005248 * u) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h23 : iter 23 (3441851715230657 + 10820843684757504 * u) = 72683537697550 + 228509902503936 * u := by
    rw [iter_succ, h22]
    have hp : (145367075395100 + 457019805007872 * u) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h24 : iter 24 (3441851715230657 + 10820843684757504 * u) = 36341768848775 + 114254951251968 * u := by
    rw [iter_succ, h23]
    have hp : (72683537697550 + 228509902503936 * u) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h25 : iter 25 (3441851715230657 + 10820843684757504 * u) = 54512653273163 + 171382426877952 * u := by
    rw [iter_succ, h24]
    have hp : (36341768848775 + 114254951251968 * u) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h26 : iter 26 (3441851715230657 + 10820843684757504 * u) = 81768979909745 + 257073640316928 * u := by
    rw [iter_succ, h25]
    have hp : (54512653273163 + 171382426877952 * u) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h27 : iter 27 (3441851715230657 + 10820843684757504 * u) = 122653469864618 + 385610460475392 * u := by
    rw [iter_succ, h26]
    have hp : (81768979909745 + 257073640316928 * u) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h28 : iter 28 (3441851715230657 + 10820843684757504 * u) = 61326734932309 + 192805230237696 * u := by
    rw [iter_succ, h27]
    have hp : (122653469864618 + 385610460475392 * u) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h29 : iter 29 (3441851715230657 + 10820843684757504 * u) = 91990102398464 + 289207845356544 * u := by
    rw [iter_succ, h28]
    have hp : (61326734932309 + 192805230237696 * u) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h30 : iter 30 (3441851715230657 + 10820843684757504 * u) = 45995051199232 + 144603922678272 * u := by
    rw [iter_succ, h29]
    have hp : (91990102398464 + 289207845356544 * u) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h31 : iter 31 (3441851715230657 + 10820843684757504 * u) = 22997525599616 + 72301961339136 * u := by
    rw [iter_succ, h30]
    have hp : (45995051199232 + 144603922678272 * u) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h32 : iter 32 (3441851715230657 + 10820843684757504 * u) = 11498762799808 + 36150980669568 * u := by
    rw [iter_succ, h31]
    have hp : (22997525599616 + 72301961339136 * u) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h33 : iter 33 (3441851715230657 + 10820843684757504 * u) = 5749381399904 + 18075490334784 * u := by
    rw [iter_succ, h32]
    have hp : (11498762799808 + 36150980669568 * u) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h34 : iter 34 (3441851715230657 + 10820843684757504 * u) = 2874690699952 + 9037745167392 * u := by
    rw [iter_succ, h33]
    have hp : (5749381399904 + 18075490334784 * u) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h35 : iter 35 (3441851715230657 + 10820843684757504 * u) = 1437345349976 + 4518872583696 * u := by
    rw [iter_succ, h34]
    have hp : (2874690699952 + 9037745167392 * u) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h36 : iter 36 (3441851715230657 + 10820843684757504 * u) = 718672674988 + 2259436291848 * u := by
    rw [iter_succ, h35]
    have hp : (1437345349976 + 4518872583696 * u) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h37 : iter 37 (3441851715230657 + 10820843684757504 * u) = 359336337494 + 1129718145924 * u := by
    rw [iter_succ, h36]
    have hp : (718672674988 + 2259436291848 * u) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h38 : iter 38 (3441851715230657 + 10820843684757504 * u) = 179668168747 + 564859072962 * u := by
    rw [iter_succ, h37]
    have hp : (359336337494 + 1129718145924 * u) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h39 : iter 39 (3441851715230657 + 10820843684757504 * u) = 269502253121 + 847288609443 * u := by
    rw [iter_succ, h38]
    have hp : (179668168747 + 564859072962 * u) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  exact h39

theorem d48_donor (t : Nat) : iter 48 (5395285228017970 + 7599824371187712 * t) = 7426038599 + 10460353203 * t := by
  have h0 : iter 0 (5395285228017970 + 7599824371187712 * t) = 5395285228017970 + 7599824371187712 * t := rfl
  have h1 : iter 1 (5395285228017970 + 7599824371187712 * t) = 2697642614008985 + 3799912185593856 * t := by
    rw [iter_succ, h0]
    have hp : (5395285228017970 + 7599824371187712 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h2 : iter 2 (5395285228017970 + 7599824371187712 * t) = 4046463921013478 + 5699868278390784 * t := by
    rw [iter_succ, h1]
    have hp : (2697642614008985 + 3799912185593856 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h3 : iter 3 (5395285228017970 + 7599824371187712 * t) = 2023231960506739 + 2849934139195392 * t := by
    rw [iter_succ, h2]
    have hp : (4046463921013478 + 5699868278390784 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h4 : iter 4 (5395285228017970 + 7599824371187712 * t) = 3034847940760109 + 4274901208793088 * t := by
    rw [iter_succ, h3]
    have hp : (2023231960506739 + 2849934139195392 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h5 : iter 5 (5395285228017970 + 7599824371187712 * t) = 4552271911140164 + 6412351813189632 * t := by
    rw [iter_succ, h4]
    have hp : (3034847940760109 + 4274901208793088 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h6 : iter 6 (5395285228017970 + 7599824371187712 * t) = 2276135955570082 + 3206175906594816 * t := by
    rw [iter_succ, h5]
    have hp : (4552271911140164 + 6412351813189632 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h7 : iter 7 (5395285228017970 + 7599824371187712 * t) = 1138067977785041 + 1603087953297408 * t := by
    rw [iter_succ, h6]
    have hp : (2276135955570082 + 3206175906594816 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h8 : iter 8 (5395285228017970 + 7599824371187712 * t) = 1707101966677562 + 2404631929946112 * t := by
    rw [iter_succ, h7]
    have hp : (1138067977785041 + 1603087953297408 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h9 : iter 9 (5395285228017970 + 7599824371187712 * t) = 853550983338781 + 1202315964973056 * t := by
    rw [iter_succ, h8]
    have hp : (1707101966677562 + 2404631929946112 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h10 : iter 10 (5395285228017970 + 7599824371187712 * t) = 1280326475008172 + 1803473947459584 * t := by
    rw [iter_succ, h9]
    have hp : (853550983338781 + 1202315964973056 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h11 : iter 11 (5395285228017970 + 7599824371187712 * t) = 640163237504086 + 901736973729792 * t := by
    rw [iter_succ, h10]
    have hp : (1280326475008172 + 1803473947459584 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h12 : iter 12 (5395285228017970 + 7599824371187712 * t) = 320081618752043 + 450868486864896 * t := by
    rw [iter_succ, h11]
    have hp : (640163237504086 + 901736973729792 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h13 : iter 13 (5395285228017970 + 7599824371187712 * t) = 480122428128065 + 676302730297344 * t := by
    rw [iter_succ, h12]
    have hp : (320081618752043 + 450868486864896 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h14 : iter 14 (5395285228017970 + 7599824371187712 * t) = 720183642192098 + 1014454095446016 * t := by
    rw [iter_succ, h13]
    have hp : (480122428128065 + 676302730297344 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h15 : iter 15 (5395285228017970 + 7599824371187712 * t) = 360091821096049 + 507227047723008 * t := by
    rw [iter_succ, h14]
    have hp : (720183642192098 + 1014454095446016 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h16 : iter 16 (5395285228017970 + 7599824371187712 * t) = 540137731644074 + 760840571584512 * t := by
    rw [iter_succ, h15]
    have hp : (360091821096049 + 507227047723008 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h17 : iter 17 (5395285228017970 + 7599824371187712 * t) = 270068865822037 + 380420285792256 * t := by
    rw [iter_succ, h16]
    have hp : (540137731644074 + 760840571584512 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h18 : iter 18 (5395285228017970 + 7599824371187712 * t) = 405103298733056 + 570630428688384 * t := by
    rw [iter_succ, h17]
    have hp : (270068865822037 + 380420285792256 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h19 : iter 19 (5395285228017970 + 7599824371187712 * t) = 202551649366528 + 285315214344192 * t := by
    rw [iter_succ, h18]
    have hp : (405103298733056 + 570630428688384 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h20 : iter 20 (5395285228017970 + 7599824371187712 * t) = 101275824683264 + 142657607172096 * t := by
    rw [iter_succ, h19]
    have hp : (202551649366528 + 285315214344192 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h21 : iter 21 (5395285228017970 + 7599824371187712 * t) = 50637912341632 + 71328803586048 * t := by
    rw [iter_succ, h20]
    have hp : (101275824683264 + 142657607172096 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h22 : iter 22 (5395285228017970 + 7599824371187712 * t) = 25318956170816 + 35664401793024 * t := by
    rw [iter_succ, h21]
    have hp : (50637912341632 + 71328803586048 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h23 : iter 23 (5395285228017970 + 7599824371187712 * t) = 12659478085408 + 17832200896512 * t := by
    rw [iter_succ, h22]
    have hp : (25318956170816 + 35664401793024 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h24 : iter 24 (5395285228017970 + 7599824371187712 * t) = 6329739042704 + 8916100448256 * t := by
    rw [iter_succ, h23]
    have hp : (12659478085408 + 17832200896512 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h25 : iter 25 (5395285228017970 + 7599824371187712 * t) = 3164869521352 + 4458050224128 * t := by
    rw [iter_succ, h24]
    have hp : (6329739042704 + 8916100448256 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h26 : iter 26 (5395285228017970 + 7599824371187712 * t) = 1582434760676 + 2229025112064 * t := by
    rw [iter_succ, h25]
    have hp : (3164869521352 + 4458050224128 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h27 : iter 27 (5395285228017970 + 7599824371187712 * t) = 791217380338 + 1114512556032 * t := by
    rw [iter_succ, h26]
    have hp : (1582434760676 + 2229025112064 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h28 : iter 28 (5395285228017970 + 7599824371187712 * t) = 395608690169 + 557256278016 * t := by
    rw [iter_succ, h27]
    have hp : (791217380338 + 1114512556032 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h29 : iter 29 (5395285228017970 + 7599824371187712 * t) = 593413035254 + 835884417024 * t := by
    rw [iter_succ, h28]
    have hp : (395608690169 + 557256278016 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h30 : iter 30 (5395285228017970 + 7599824371187712 * t) = 296706517627 + 417942208512 * t := by
    rw [iter_succ, h29]
    have hp : (593413035254 + 835884417024 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h31 : iter 31 (5395285228017970 + 7599824371187712 * t) = 445059776441 + 626913312768 * t := by
    rw [iter_succ, h30]
    have hp : (296706517627 + 417942208512 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h32 : iter 32 (5395285228017970 + 7599824371187712 * t) = 667589664662 + 940369969152 * t := by
    rw [iter_succ, h31]
    have hp : (445059776441 + 626913312768 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h33 : iter 33 (5395285228017970 + 7599824371187712 * t) = 333794832331 + 470184984576 * t := by
    rw [iter_succ, h32]
    have hp : (667589664662 + 940369969152 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h34 : iter 34 (5395285228017970 + 7599824371187712 * t) = 500692248497 + 705277476864 * t := by
    rw [iter_succ, h33]
    have hp : (333794832331 + 470184984576 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h35 : iter 35 (5395285228017970 + 7599824371187712 * t) = 751038372746 + 1057916215296 * t := by
    rw [iter_succ, h34]
    have hp : (500692248497 + 705277476864 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h36 : iter 36 (5395285228017970 + 7599824371187712 * t) = 375519186373 + 528958107648 * t := by
    rw [iter_succ, h35]
    have hp : (751038372746 + 1057916215296 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h37 : iter 37 (5395285228017970 + 7599824371187712 * t) = 563278779560 + 793437161472 * t := by
    rw [iter_succ, h36]
    have hp : (375519186373 + 528958107648 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h38 : iter 38 (5395285228017970 + 7599824371187712 * t) = 281639389780 + 396718580736 * t := by
    rw [iter_succ, h37]
    have hp : (563278779560 + 793437161472 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h39 : iter 39 (5395285228017970 + 7599824371187712 * t) = 140819694890 + 198359290368 * t := by
    rw [iter_succ, h38]
    have hp : (281639389780 + 396718580736 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h40 : iter 40 (5395285228017970 + 7599824371187712 * t) = 70409847445 + 99179645184 * t := by
    rw [iter_succ, h39]
    have hp : (140819694890 + 198359290368 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h41 : iter 41 (5395285228017970 + 7599824371187712 * t) = 105614771168 + 148769467776 * t := by
    rw [iter_succ, h40]
    have hp : (70409847445 + 99179645184 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h42 : iter 42 (5395285228017970 + 7599824371187712 * t) = 52807385584 + 74384733888 * t := by
    rw [iter_succ, h41]
    have hp : (105614771168 + 148769467776 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h43 : iter 43 (5395285228017970 + 7599824371187712 * t) = 26403692792 + 37192366944 * t := by
    rw [iter_succ, h42]
    have hp : (52807385584 + 74384733888 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h44 : iter 44 (5395285228017970 + 7599824371187712 * t) = 13201846396 + 18596183472 * t := by
    rw [iter_succ, h43]
    have hp : (26403692792 + 37192366944 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h45 : iter 45 (5395285228017970 + 7599824371187712 * t) = 6600923198 + 9298091736 * t := by
    rw [iter_succ, h44]
    have hp : (13201846396 + 18596183472 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h46 : iter 46 (5395285228017970 + 7599824371187712 * t) = 3300461599 + 4649045868 * t := by
    rw [iter_succ, h45]
    have hp : (6600923198 + 9298091736 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h47 : iter 47 (5395285228017970 + 7599824371187712 * t) = 4950692399 + 6973568802 * t := by
    rw [iter_succ, h46]
    have hp : (3300461599 + 4649045868 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h48 : iter 48 (5395285228017970 + 7599824371187712 * t) = 7426038599 + 10460353203 * t := by
    rw [iter_succ, h47]
    have hp : (4950692399 + 6973568802 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  exact h48

theorem d48_owner (t : Nat) : iter 29 (833545882162 + 1174136684544 * t) = 7426038599 + 10460353203 * t := by
  have h0 : iter 0 (833545882162 + 1174136684544 * t) = 833545882162 + 1174136684544 * t := rfl
  have h1 : iter 1 (833545882162 + 1174136684544 * t) = 416772941081 + 587068342272 * t := by
    rw [iter_succ, h0]
    have hp : (833545882162 + 1174136684544 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h2 : iter 2 (833545882162 + 1174136684544 * t) = 625159411622 + 880602513408 * t := by
    rw [iter_succ, h1]
    have hp : (416772941081 + 587068342272 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h3 : iter 3 (833545882162 + 1174136684544 * t) = 312579705811 + 440301256704 * t := by
    rw [iter_succ, h2]
    have hp : (625159411622 + 880602513408 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h4 : iter 4 (833545882162 + 1174136684544 * t) = 468869558717 + 660451885056 * t := by
    rw [iter_succ, h3]
    have hp : (312579705811 + 440301256704 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h5 : iter 5 (833545882162 + 1174136684544 * t) = 703304338076 + 990677827584 * t := by
    rw [iter_succ, h4]
    have hp : (468869558717 + 660451885056 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h6 : iter 6 (833545882162 + 1174136684544 * t) = 351652169038 + 495338913792 * t := by
    rw [iter_succ, h5]
    have hp : (703304338076 + 990677827584 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h7 : iter 7 (833545882162 + 1174136684544 * t) = 175826084519 + 247669456896 * t := by
    rw [iter_succ, h6]
    have hp : (351652169038 + 495338913792 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h8 : iter 8 (833545882162 + 1174136684544 * t) = 263739126779 + 371504185344 * t := by
    rw [iter_succ, h7]
    have hp : (175826084519 + 247669456896 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h9 : iter 9 (833545882162 + 1174136684544 * t) = 395608690169 + 557256278016 * t := by
    rw [iter_succ, h8]
    have hp : (263739126779 + 371504185344 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h10 : iter 10 (833545882162 + 1174136684544 * t) = 593413035254 + 835884417024 * t := by
    rw [iter_succ, h9]
    have hp : (395608690169 + 557256278016 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h11 : iter 11 (833545882162 + 1174136684544 * t) = 296706517627 + 417942208512 * t := by
    rw [iter_succ, h10]
    have hp : (593413035254 + 835884417024 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h12 : iter 12 (833545882162 + 1174136684544 * t) = 445059776441 + 626913312768 * t := by
    rw [iter_succ, h11]
    have hp : (296706517627 + 417942208512 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h13 : iter 13 (833545882162 + 1174136684544 * t) = 667589664662 + 940369969152 * t := by
    rw [iter_succ, h12]
    have hp : (445059776441 + 626913312768 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h14 : iter 14 (833545882162 + 1174136684544 * t) = 333794832331 + 470184984576 * t := by
    rw [iter_succ, h13]
    have hp : (667589664662 + 940369969152 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h15 : iter 15 (833545882162 + 1174136684544 * t) = 500692248497 + 705277476864 * t := by
    rw [iter_succ, h14]
    have hp : (333794832331 + 470184984576 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h16 : iter 16 (833545882162 + 1174136684544 * t) = 751038372746 + 1057916215296 * t := by
    rw [iter_succ, h15]
    have hp : (500692248497 + 705277476864 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h17 : iter 17 (833545882162 + 1174136684544 * t) = 375519186373 + 528958107648 * t := by
    rw [iter_succ, h16]
    have hp : (751038372746 + 1057916215296 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h18 : iter 18 (833545882162 + 1174136684544 * t) = 563278779560 + 793437161472 * t := by
    rw [iter_succ, h17]
    have hp : (375519186373 + 528958107648 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h19 : iter 19 (833545882162 + 1174136684544 * t) = 281639389780 + 396718580736 * t := by
    rw [iter_succ, h18]
    have hp : (563278779560 + 793437161472 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h20 : iter 20 (833545882162 + 1174136684544 * t) = 140819694890 + 198359290368 * t := by
    rw [iter_succ, h19]
    have hp : (281639389780 + 396718580736 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h21 : iter 21 (833545882162 + 1174136684544 * t) = 70409847445 + 99179645184 * t := by
    rw [iter_succ, h20]
    have hp : (140819694890 + 198359290368 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h22 : iter 22 (833545882162 + 1174136684544 * t) = 105614771168 + 148769467776 * t := by
    rw [iter_succ, h21]
    have hp : (70409847445 + 99179645184 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h23 : iter 23 (833545882162 + 1174136684544 * t) = 52807385584 + 74384733888 * t := by
    rw [iter_succ, h22]
    have hp : (105614771168 + 148769467776 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h24 : iter 24 (833545882162 + 1174136684544 * t) = 26403692792 + 37192366944 * t := by
    rw [iter_succ, h23]
    have hp : (52807385584 + 74384733888 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h25 : iter 25 (833545882162 + 1174136684544 * t) = 13201846396 + 18596183472 * t := by
    rw [iter_succ, h24]
    have hp : (26403692792 + 37192366944 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h26 : iter 26 (833545882162 + 1174136684544 * t) = 6600923198 + 9298091736 * t := by
    rw [iter_succ, h25]
    have hp : (13201846396 + 18596183472 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h27 : iter 27 (833545882162 + 1174136684544 * t) = 3300461599 + 4649045868 * t := by
    rw [iter_succ, h26]
    have hp : (6600923198 + 9298091736 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h28 : iter 28 (833545882162 + 1174136684544 * t) = 4950692399 + 6973568802 * t := by
    rw [iter_succ, h27]
    have hp : (3300461599 + 4649045868 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h29 : iter 29 (833545882162 + 1174136684544 * t) = 7426038599 + 10460353203 * t := by
    rw [iter_succ, h28]
    have hp : (4950692399 + 6973568802 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  exact h29

theorem d48_donor_companion (t : Nat) : iter 48 (48557567052161729 + 68398419340689408 * t) = 200503042139 + 282429536481 * t := by
  have h0 : iter 0 (48557567052161729 + 68398419340689408 * t) = 48557567052161729 + 68398419340689408 * t := rfl
  have h1 : iter 1 (48557567052161729 + 68398419340689408 * t) = 72836350578242594 + 102597629011034112 * t := by
    rw [iter_succ, h0]
    have hp : (48557567052161729 + 68398419340689408 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h2 : iter 2 (48557567052161729 + 68398419340689408 * t) = 36418175289121297 + 51298814505517056 * t := by
    rw [iter_succ, h1]
    have hp : (72836350578242594 + 102597629011034112 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h3 : iter 3 (48557567052161729 + 68398419340689408 * t) = 54627262933681946 + 76948221758275584 * t := by
    rw [iter_succ, h2]
    have hp : (36418175289121297 + 51298814505517056 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h4 : iter 4 (48557567052161729 + 68398419340689408 * t) = 27313631466840973 + 38474110879137792 * t := by
    rw [iter_succ, h3]
    have hp : (54627262933681946 + 76948221758275584 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h5 : iter 5 (48557567052161729 + 68398419340689408 * t) = 40970447200261460 + 57711166318706688 * t := by
    rw [iter_succ, h4]
    have hp : (27313631466840973 + 38474110879137792 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h6 : iter 6 (48557567052161729 + 68398419340689408 * t) = 20485223600130730 + 28855583159353344 * t := by
    rw [iter_succ, h5]
    have hp : (40970447200261460 + 57711166318706688 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h7 : iter 7 (48557567052161729 + 68398419340689408 * t) = 10242611800065365 + 14427791579676672 * t := by
    rw [iter_succ, h6]
    have hp : (20485223600130730 + 28855583159353344 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h8 : iter 8 (48557567052161729 + 68398419340689408 * t) = 15363917700098048 + 21641687369515008 * t := by
    rw [iter_succ, h7]
    have hp : (10242611800065365 + 14427791579676672 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h9 : iter 9 (48557567052161729 + 68398419340689408 * t) = 7681958850049024 + 10820843684757504 * t := by
    rw [iter_succ, h8]
    have hp : (15363917700098048 + 21641687369515008 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h10 : iter 10 (48557567052161729 + 68398419340689408 * t) = 3840979425024512 + 5410421842378752 * t := by
    rw [iter_succ, h9]
    have hp : (7681958850049024 + 10820843684757504 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h11 : iter 11 (48557567052161729 + 68398419340689408 * t) = 1920489712512256 + 2705210921189376 * t := by
    rw [iter_succ, h10]
    have hp : (3840979425024512 + 5410421842378752 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h12 : iter 12 (48557567052161729 + 68398419340689408 * t) = 960244856256128 + 1352605460594688 * t := by
    rw [iter_succ, h11]
    have hp : (1920489712512256 + 2705210921189376 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h13 : iter 13 (48557567052161729 + 68398419340689408 * t) = 480122428128064 + 676302730297344 * t := by
    rw [iter_succ, h12]
    have hp : (960244856256128 + 1352605460594688 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h14 : iter 14 (48557567052161729 + 68398419340689408 * t) = 240061214064032 + 338151365148672 * t := by
    rw [iter_succ, h13]
    have hp : (480122428128064 + 676302730297344 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h15 : iter 15 (48557567052161729 + 68398419340689408 * t) = 120030607032016 + 169075682574336 * t := by
    rw [iter_succ, h14]
    have hp : (240061214064032 + 338151365148672 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h16 : iter 16 (48557567052161729 + 68398419340689408 * t) = 60015303516008 + 84537841287168 * t := by
    rw [iter_succ, h15]
    have hp : (120030607032016 + 169075682574336 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h17 : iter 17 (48557567052161729 + 68398419340689408 * t) = 30007651758004 + 42268920643584 * t := by
    rw [iter_succ, h16]
    have hp : (60015303516008 + 84537841287168 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h18 : iter 18 (48557567052161729 + 68398419340689408 * t) = 15003825879002 + 21134460321792 * t := by
    rw [iter_succ, h17]
    have hp : (30007651758004 + 42268920643584 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h19 : iter 19 (48557567052161729 + 68398419340689408 * t) = 7501912939501 + 10567230160896 * t := by
    rw [iter_succ, h18]
    have hp : (15003825879002 + 21134460321792 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h20 : iter 20 (48557567052161729 + 68398419340689408 * t) = 11252869409252 + 15850845241344 * t := by
    rw [iter_succ, h19]
    have hp : (7501912939501 + 10567230160896 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h21 : iter 21 (48557567052161729 + 68398419340689408 * t) = 5626434704626 + 7925422620672 * t := by
    rw [iter_succ, h20]
    have hp : (11252869409252 + 15850845241344 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h22 : iter 22 (48557567052161729 + 68398419340689408 * t) = 2813217352313 + 3962711310336 * t := by
    rw [iter_succ, h21]
    have hp : (5626434704626 + 7925422620672 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h23 : iter 23 (48557567052161729 + 68398419340689408 * t) = 4219826028470 + 5944066965504 * t := by
    rw [iter_succ, h22]
    have hp : (2813217352313 + 3962711310336 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h24 : iter 24 (48557567052161729 + 68398419340689408 * t) = 2109913014235 + 2972033482752 * t := by
    rw [iter_succ, h23]
    have hp : (4219826028470 + 5944066965504 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h25 : iter 25 (48557567052161729 + 68398419340689408 * t) = 3164869521353 + 4458050224128 * t := by
    rw [iter_succ, h24]
    have hp : (2109913014235 + 2972033482752 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h26 : iter 26 (48557567052161729 + 68398419340689408 * t) = 4747304282030 + 6687075336192 * t := by
    rw [iter_succ, h25]
    have hp : (3164869521353 + 4458050224128 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h27 : iter 27 (48557567052161729 + 68398419340689408 * t) = 2373652141015 + 3343537668096 * t := by
    rw [iter_succ, h26]
    have hp : (4747304282030 + 6687075336192 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h28 : iter 28 (48557567052161729 + 68398419340689408 * t) = 3560478211523 + 5015306502144 * t := by
    rw [iter_succ, h27]
    have hp : (2373652141015 + 3343537668096 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h29 : iter 29 (48557567052161729 + 68398419340689408 * t) = 5340717317285 + 7522959753216 * t := by
    rw [iter_succ, h28]
    have hp : (3560478211523 + 5015306502144 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h30 : iter 30 (48557567052161729 + 68398419340689408 * t) = 8011075975928 + 11284439629824 * t := by
    rw [iter_succ, h29]
    have hp : (5340717317285 + 7522959753216 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h31 : iter 31 (48557567052161729 + 68398419340689408 * t) = 4005537987964 + 5642219814912 * t := by
    rw [iter_succ, h30]
    have hp : (8011075975928 + 11284439629824 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h32 : iter 32 (48557567052161729 + 68398419340689408 * t) = 2002768993982 + 2821109907456 * t := by
    rw [iter_succ, h31]
    have hp : (4005537987964 + 5642219814912 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h33 : iter 33 (48557567052161729 + 68398419340689408 * t) = 1001384496991 + 1410554953728 * t := by
    rw [iter_succ, h32]
    have hp : (2002768993982 + 2821109907456 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h34 : iter 34 (48557567052161729 + 68398419340689408 * t) = 1502076745487 + 2115832430592 * t := by
    rw [iter_succ, h33]
    have hp : (1001384496991 + 1410554953728 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h35 : iter 35 (48557567052161729 + 68398419340689408 * t) = 2253115118231 + 3173748645888 * t := by
    rw [iter_succ, h34]
    have hp : (1502076745487 + 2115832430592 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h36 : iter 36 (48557567052161729 + 68398419340689408 * t) = 3379672677347 + 4760622968832 * t := by
    rw [iter_succ, h35]
    have hp : (2253115118231 + 3173748645888 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h37 : iter 37 (48557567052161729 + 68398419340689408 * t) = 5069509016021 + 7140934453248 * t := by
    rw [iter_succ, h36]
    have hp : (3379672677347 + 4760622968832 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h38 : iter 38 (48557567052161729 + 68398419340689408 * t) = 7604263524032 + 10711401679872 * t := by
    rw [iter_succ, h37]
    have hp : (5069509016021 + 7140934453248 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h39 : iter 39 (48557567052161729 + 68398419340689408 * t) = 3802131762016 + 5355700839936 * t := by
    rw [iter_succ, h38]
    have hp : (7604263524032 + 10711401679872 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h40 : iter 40 (48557567052161729 + 68398419340689408 * t) = 1901065881008 + 2677850419968 * t := by
    rw [iter_succ, h39]
    have hp : (3802131762016 + 5355700839936 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h41 : iter 41 (48557567052161729 + 68398419340689408 * t) = 950532940504 + 1338925209984 * t := by
    rw [iter_succ, h40]
    have hp : (1901065881008 + 2677850419968 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h42 : iter 42 (48557567052161729 + 68398419340689408 * t) = 475266470252 + 669462604992 * t := by
    rw [iter_succ, h41]
    have hp : (950532940504 + 1338925209984 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h43 : iter 43 (48557567052161729 + 68398419340689408 * t) = 237633235126 + 334731302496 * t := by
    rw [iter_succ, h42]
    have hp : (475266470252 + 669462604992 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h44 : iter 44 (48557567052161729 + 68398419340689408 * t) = 118816617563 + 167365651248 * t := by
    rw [iter_succ, h43]
    have hp : (237633235126 + 334731302496 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h45 : iter 45 (48557567052161729 + 68398419340689408 * t) = 178224926345 + 251048476872 * t := by
    rw [iter_succ, h44]
    have hp : (118816617563 + 167365651248 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h46 : iter 46 (48557567052161729 + 68398419340689408 * t) = 267337389518 + 376572715308 * t := by
    rw [iter_succ, h45]
    have hp : (178224926345 + 251048476872 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h47 : iter 47 (48557567052161729 + 68398419340689408 * t) = 133668694759 + 188286357654 * t := by
    rw [iter_succ, h46]
    have hp : (267337389518 + 376572715308 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h48 : iter 48 (48557567052161729 + 68398419340689408 * t) = 200503042139 + 282429536481 * t := by
    rw [iter_succ, h47]
    have hp : (133668694759 + 188286357654 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  exact h48

theorem d48_owner_companion (t : Nat) : iter 29 (7501912939457 + 10567230160896 * t) = 200503042139 + 282429536481 * t := by
  have h0 : iter 0 (7501912939457 + 10567230160896 * t) = 7501912939457 + 10567230160896 * t := rfl
  have h1 : iter 1 (7501912939457 + 10567230160896 * t) = 11252869409186 + 15850845241344 * t := by
    rw [iter_succ, h0]
    have hp : (7501912939457 + 10567230160896 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h2 : iter 2 (7501912939457 + 10567230160896 * t) = 5626434704593 + 7925422620672 * t := by
    rw [iter_succ, h1]
    have hp : (11252869409186 + 15850845241344 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h3 : iter 3 (7501912939457 + 10567230160896 * t) = 8439652056890 + 11888133931008 * t := by
    rw [iter_succ, h2]
    have hp : (5626434704593 + 7925422620672 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h4 : iter 4 (7501912939457 + 10567230160896 * t) = 4219826028445 + 5944066965504 * t := by
    rw [iter_succ, h3]
    have hp : (8439652056890 + 11888133931008 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h5 : iter 5 (7501912939457 + 10567230160896 * t) = 6329739042668 + 8916100448256 * t := by
    rw [iter_succ, h4]
    have hp : (4219826028445 + 5944066965504 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h6 : iter 6 (7501912939457 + 10567230160896 * t) = 3164869521334 + 4458050224128 * t := by
    rw [iter_succ, h5]
    have hp : (6329739042668 + 8916100448256 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h7 : iter 7 (7501912939457 + 10567230160896 * t) = 1582434760667 + 2229025112064 * t := by
    rw [iter_succ, h6]
    have hp : (3164869521334 + 4458050224128 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h8 : iter 8 (7501912939457 + 10567230160896 * t) = 2373652141001 + 3343537668096 * t := by
    rw [iter_succ, h7]
    have hp : (1582434760667 + 2229025112064 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h9 : iter 9 (7501912939457 + 10567230160896 * t) = 3560478211502 + 5015306502144 * t := by
    rw [iter_succ, h8]
    have hp : (2373652141001 + 3343537668096 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h10 : iter 10 (7501912939457 + 10567230160896 * t) = 1780239105751 + 2507653251072 * t := by
    rw [iter_succ, h9]
    have hp : (3560478211502 + 5015306502144 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h11 : iter 11 (7501912939457 + 10567230160896 * t) = 2670358658627 + 3761479876608 * t := by
    rw [iter_succ, h10]
    have hp : (1780239105751 + 2507653251072 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h12 : iter 12 (7501912939457 + 10567230160896 * t) = 4005537987941 + 5642219814912 * t := by
    rw [iter_succ, h11]
    have hp : (2670358658627 + 3761479876608 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h13 : iter 13 (7501912939457 + 10567230160896 * t) = 6008306981912 + 8463329722368 * t := by
    rw [iter_succ, h12]
    have hp : (4005537987941 + 5642219814912 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h14 : iter 14 (7501912939457 + 10567230160896 * t) = 3004153490956 + 4231664861184 * t := by
    rw [iter_succ, h13]
    have hp : (6008306981912 + 8463329722368 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h15 : iter 15 (7501912939457 + 10567230160896 * t) = 1502076745478 + 2115832430592 * t := by
    rw [iter_succ, h14]
    have hp : (3004153490956 + 4231664861184 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h16 : iter 16 (7501912939457 + 10567230160896 * t) = 751038372739 + 1057916215296 * t := by
    rw [iter_succ, h15]
    have hp : (1502076745478 + 2115832430592 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h17 : iter 17 (7501912939457 + 10567230160896 * t) = 1126557559109 + 1586874322944 * t := by
    rw [iter_succ, h16]
    have hp : (751038372739 + 1057916215296 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h18 : iter 18 (7501912939457 + 10567230160896 * t) = 1689836338664 + 2380311484416 * t := by
    rw [iter_succ, h17]
    have hp : (1126557559109 + 1586874322944 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h19 : iter 19 (7501912939457 + 10567230160896 * t) = 844918169332 + 1190155742208 * t := by
    rw [iter_succ, h18]
    have hp : (1689836338664 + 2380311484416 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h20 : iter 20 (7501912939457 + 10567230160896 * t) = 422459084666 + 595077871104 * t := by
    rw [iter_succ, h19]
    have hp : (844918169332 + 1190155742208 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h21 : iter 21 (7501912939457 + 10567230160896 * t) = 211229542333 + 297538935552 * t := by
    rw [iter_succ, h20]
    have hp : (422459084666 + 595077871104 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h22 : iter 22 (7501912939457 + 10567230160896 * t) = 316844313500 + 446308403328 * t := by
    rw [iter_succ, h21]
    have hp : (211229542333 + 297538935552 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h23 : iter 23 (7501912939457 + 10567230160896 * t) = 158422156750 + 223154201664 * t := by
    rw [iter_succ, h22]
    have hp : (316844313500 + 446308403328 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h24 : iter 24 (7501912939457 + 10567230160896 * t) = 79211078375 + 111577100832 * t := by
    rw [iter_succ, h23]
    have hp : (158422156750 + 223154201664 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h25 : iter 25 (7501912939457 + 10567230160896 * t) = 118816617563 + 167365651248 * t := by
    rw [iter_succ, h24]
    have hp : (79211078375 + 111577100832 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h26 : iter 26 (7501912939457 + 10567230160896 * t) = 178224926345 + 251048476872 * t := by
    rw [iter_succ, h25]
    have hp : (118816617563 + 167365651248 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h27 : iter 27 (7501912939457 + 10567230160896 * t) = 267337389518 + 376572715308 * t := by
    rw [iter_succ, h26]
    have hp : (178224926345 + 251048476872 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h28 : iter 28 (7501912939457 + 10567230160896 * t) = 133668694759 + 188286357654 * t := by
    rw [iter_succ, h27]
    have hp : (267337389518 + 376572715308 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h29 : iter 29 (7501912939457 + 10567230160896 * t) = 200503042139 + 282429536481 * t := by
    rw [iter_succ, h28]
    have hp : (133668694759 + 188286357654 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  exact h29


theorem merged_cylinder (u : Nat) :
    iter 39 (ownerS (325 + 1024 * u)) = iter 39 (9 * ownerS (325 + 1024 * u) - 1) := by
  have h1 : ownerS (325 + 1024 * u) = 382427968358962 + 1202315964973056 * u := by unfold ownerS; omega
  have h2 : 9 * ownerS (325 + 1024 * u) - 1 = 3441851715230657 + 10820843684757504 * u := by unfold ownerS; omega
  rw [h2, h1, merged_owner, merged_companion]

theorem d48_whole_line (t : Nat) :
    iter 48 (donorD48 t) = iter 29 (ownerS t) ∧
    iter 48 (9 * donorD48 t - 1) = iter 29 (9 * ownerS t - 1) := by
  have h1 : donorD48 t = 5395285228017970 + 7599824371187712 * t := rfl
  have h2 : ownerS t = 833545882162 + 1174136684544 * t := rfl
  have h3 : 9 * donorD48 t - 1 = 48557567052161729 + 68398419340689408 * t := by unfold donorD48; omega
  have h4 : 9 * ownerS t - 1 = 7501912939457 + 10567230160896 * t := by unfold ownerS; omega
  constructor
  · rw [h1, h2, d48_donor, d48_owner]
  · rw [h3, h4, d48_donor_companion, d48_owner_companion]

end B14Issuer4244Board
#print axioms B14Issuer4244Board.merged_cylinder
#print axioms B14Issuer4244Board.d48_whole_line
