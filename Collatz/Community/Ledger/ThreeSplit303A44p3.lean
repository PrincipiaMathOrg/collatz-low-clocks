import Collatz.Community.Ledger.ThreeOriginalPrices

/-! # Row 303 height 44 by a cofactor split: part 3 of 3 (classes 63 to 93)

The 93 classes of `ThreeSplit303A44` are split across 3 files only for the server's file size
limit. Each part is self contained and proves `cls<j>`, the label link on one class;
the assembly file `ThreeSplit303A44` proves the row callback from them and contains the Lean proof
that the classes partition the odd cofactors. See `ThreeSplit303A44` for the construction. -/

namespace CollatzConjecture.ThreeSplit303A44p3
open CollatzConjecture.TriplingNineStackedThree CollatzConjecture.ThreeGradeLadder
  CollatzConjecture.ThreeSourceNormalForms CollatzConjecture.ThreeOriginalPrices

set_option maxRecDepth 8000

/-! ## The forced words, checked by `decide`: `368` runs -/

/-- One forced run, checked by `decide`: `k` shortcut steps from `c` reach `v` with `o` odd
letters. Written as an `abbrev` so each run below costs one short line. -/
abbrev Rn (k c v o : ℕ) : Prop := shortcutStep^[k] c = v ∧ oddc k c = o

theorem d754 : Rn 39 335803091779828 78881686949 17 := by decide
theorem d755 : Rn 39 3022227826018451 6389416642700 19 := by decide
theorem d756 : Rn 39 335803091780116 78881686949 17 := by decide
theorem d757 : Rn 39 3022227826021043 19168249928120 20 := by decide
theorem d758 : Rn 46 530651799355483 19168249928086 26 := by decide
theorem d759 : Rn 46 4775866194199346 19168249928120 24 := by decide
theorem d760 : Rn 32 637501182050395 4657884732524746 22 := by decide
theorem d761 : Rn 32 5737510638453554 19168249928086 15 := by decide
theorem d762 : Rn 43 596983274274898 4657884732524746 29 := by decide
theorem d763 : Rn 43 5372849468474081 57504749784257 23 := by decide
theorem d764 : Rn 16 574398915083227 517542748058315 10 := by decide
theorem d765 : Rn 16 5169590235749042 57504749784257 6 := by decide
theorem d766 : Rn 35 566667717378139 517542748058315 22 := by decide
theorem d767 : Rn 35 5100009456403250 19168249928087 17 := by decide
theorem d768 : Rn 9 4487491524089 6389416642700 6 := by decide
theorem d769 : Rn 9 13462474572263 19168249928087 6 := by decide
theorem d770 : Rn 10 8347361855995 5942604290060 6 := by decide
theorem d771 : Rn 10 75126256703954 53483438610532 6 := by decide
theorem d772 : Rn 36 1054081208549467 1444052842484278 23 := by decide
theorem d773 : Rn 36 9486730876945202 53483438610532 18 := by decide
theorem d774 : Rn 47 987086563835986 1444052842484278 30 := by decide
theorem d775 : Rn 47 8883779074523873 1444052842484276 28 := by decide
theorem d776 : Rn 25 1125622853075035 160450315831586 14 := by decide
theorem d777 : Rn 25 10130605677675314 1444052842484276 14 := by decide
theorem d778 : Rn 9 12521042783993 5942604290060 5 := by decide
theorem d779 : Rn 9 37563128351975 160450315831586 7 := by decide
theorem d780 : Rn 20 62681535756370 392201953981 8 := by decide
theorem d781 : Rn 20 564133821807329 95305074817376 11 := by decide
theorem d782 : Rn 37 417405591355915 95305074817376 22 := by decide
theorem d783 : Rn 37 3756650322203234 3529817585837 17 := by decide
theorem d784 : Rn 46 293157287755867 31768358272427 27 := by decide
theorem d785 : Rn 46 2638415589802802 3529817585837 23 := by decide
theorem d786 : Rn 27 297156910252123 31768358272427 15 := by decide
theorem d787 : Rn 27 2674412192269106 10589452757477 12 := by decide
theorem d788 : Rn 9 2479103709113 392201953981 4 := by decide
theorem d789 : Rn 9 7437311127335 10589452757477 6 := by decide
theorem d790 : Rn 27 1260095758664212 4989404604439 12 := by decide
theorem d791 : Rn 27 11340861827977907 4989404604437 10 := by decide
theorem d792 : Rn 46 1243135334154331 404141772959255 28 := by decide
theorem d793 : Rn 46 11188218007388978 4989404604439 22 := by decide
theorem d794 : Rn 19 1196106520919131 404141772959255 11 := by decide
theorem d795 : Rn 19 10764958688272178 14968213813306 6 := by decide
theorem d796 : Rn 9 10512654969017 4989404604437 5 := by decide
theorem d797 : Rn 9 31537964907047 14968213813306 5 := by decide
theorem d798 : Rn 10 2322198411067 551068568252 5 := by decide
theorem d799 : Rn 10 20899785699602 44636554028357 7 := by decide
theorem d800 : Rn 31 247421787439195 4959617114261 16 := by decide
theorem d801 : Rn 31 2226796086952754 44636554028357 16 := by decide
theorem d802 : Rn 9 3483297616601 551068568252 4 := by decide
theorem d803 : Rn 9 10449892849799 4959617114261 5 := by decide
theorem d804 : Rn 27 460154371571803 442746360227060 17 := by decide
theorem d805 : Rn 27 4141389344146226 607333827472 9 := by decide
theorem d806 : Rn 22 1164765753041131 16398013341743 10 := by decide
theorem d807 : Rn 22 10482891777370178 442746360227060 11 := by decide
theorem d808 : Rn 21 582382876520395 16398013341743 10 := by decide
theorem d809 : Rn 21 5241445888683554 49194040025215 9 := by decide
theorem d810 : Rn 48 1815843453271867 49194040025215 27 := by decide
theorem d811 : Rn 48 16342591079446802 5466004447247 23 := by decide
theorem d812 : Rn 9 11516848876505 607333827472 3 := by decide
theorem d813 : Rn 9 34550546629511 5466004447247 4 := by decide
theorem d814 : Rn 46 154000347365755 68676713461 22 := by decide
theorem d815 : Rn 46 1386003126291794 618090421148 22 := by decide
theorem d816 : Rn 32 185009084301403 16688441370962 18 := by decide
theorem d817 : Rn 32 1665081758712626 68676713461 11 := by decide
theorem d818 : Rn 10 2604627947549 618090421148 5 := by decide
theorem d819 : Rn 10 7813883842643 16688441370962 7 := by decide
theorem d820 : Rn 41 2794445309214811 119634007418282 23 := by decide
theorem d821 : Rn 41 25150007782933298 1476963054547 17 := by decide
theorem d822 : Rn 41 2794445309214802 358902022254844 24 := by decide
theorem d823 : Rn 41 25150007782933217 119634007418282 21 := by decide
theorem d824 : Rn 30 2984107368775771 358902022254844 17 := by decide
theorem d825 : Rn 30 26856966318981938 39878002472762 13 := by decide
theorem d826 : Rn 10 18671730467357 1476963054547 4 := by decide
theorem d827 : Rn 10 56015191402067 39878002472762 6 := by decide
theorem d828 : Rn 46 1886968111693915 1840353058654703 29 := by decide
theorem d829 : Rn 46 16982713005245234 7573469377184 22 := by decide
theorem d830 : Rn 30 1700188904226898 1840353058654706 19 := by decide
theorem d831 : Rn 30 15301700138042081 1840353058654703 17 := by decide
theorem d832 : Rn 49 1677304988172370 49689532583677109 34 := by decide
theorem d833 : Rn 49 15095744893551329 1840353058654706 29 := by decide
theorem d834 : Rn 38 1791145512271963 49689532583677109 27 := by decide
theorem d835 : Rn 38 16120309610447666 68161224394624 19 := by decide
theorem d836 : Rn 10 10638179207453 7573469377184 6 := by decide
theorem d837 : Rn 10 31914537622355 68161224394624 7 := by decide
theorem d838 : Rn 41 731095775576308 42934438001 17 := by decide
theorem d839 : Rn 41 6579861980186771 31299205302161 21 := by decide
theorem d840 : Rn 46 2599451646492916 42934438001 19 := by decide
theorem d841 : Rn 46 23395064818436243 22817120665268717 29 := by decide
theorem d842 : Rn 46 866483882164306 2535235629474311 30 := by decide
theorem d843 : Rn 46 7798354939478753 22817120665268717 30 := by decide
theorem d844 : Rn 30 2342148136501483 31299205302152 15 := by decide
theorem d845 : Rn 30 21079333228513346 2535235629474311 17 := by decide
theorem d846 : Rn 10 14654954837405 31299205302161 7 := by decide
theorem d847 : Rn 10 43964864512211 31299205302152 6 := by decide
theorem d848 : Rn 39 1433620891828891 3030877125382 19 := by decide
theorem d849 : Rn 39 12902588026460018 336764125043 15 := by decide
theorem d850 : Rn 49 2013755546271835 736503141467515 30 := by decide
theorem d851 : Rn 49 18123799916446514 336764125043 21 := by decide
theorem d852 : Rn 30 2041229746372699 736503141467515 18 := by decide
theorem d853 : Rn 30 18371067717354290 736503141467522 16 := by decide
theorem d854 : Rn 20 1453180161236050 736503141467524 12 := by decide
theorem d855 : Rn 20 13078621451124449 736503141467522 10 := by decide
theorem d856 : Rn 39 1433620891828306 6628528273207724 26 := by decide
theorem d857 : Rn 39 12902588026454753 736503141467524 22 := by decide
theorem d858 : Rn 28 1530922309779547 6628528273207724 19 := by decide
theorem d859 : Rn 28 13778300788015922 81833682385282 13 := by decide
theorem d860 : Rn 10 12772091260865 3030877125382 5 := by decide
theorem d861 : Rn 10 38316273782591 81833682385282 7 := by decide
theorem d862 : Rn 11 13200965742187 14096929725668 7 := by decide
theorem d863 : Rn 11 118808691679682 380617102592981 8 := by decide
theorem d864 : Rn 37 1666980557881435 10276661770009957 25 := by decide
theorem d865 : Rn 37 15002825020932914 380617102592981 20 := by decide
theorem d866 : Rn 48 1561031633535058 10276661770009957 32 := by decide
theorem d867 : Rn 48 14049284701815521 1141851307778885 28 := by decide
theorem d868 : Rn 18 1689723614999899 1141851307778885 11 := by decide
theorem d869 : Rn 18 15207512534999090 126872367530987 7 := by decide
theorem d870 : Rn 10 19801448613281 14096929725668 6 := by decide
theorem d871 : Rn 10 59404345839839 126872367530987 7 := by decide
theorem d872 : Rn 13 42092461288882 3745776889601 6 := by decide
theorem d873 : Rn 13 378832151599937 1248592296533 3 := by decide
theorem d874 : Rn 47 1866558427103323 101135976019154 27 := by decide
theorem d875 : Rn 47 16799025843929906 3745776889601 22 := by decide
theorem d876 : Rn 20 1795945014991954 910223784172385 12 := by decide
theorem d877 : Rn 20 16163505134927585 101135976019154 8 := by decide
theorem d878 : Rn 39 1771772256976978 8192014057551464 26 := by decide
theorem d879 : Rn 39 15945950312792801 910223784172385 22 := by decide
theorem d880 : Rn 28 1892024377933915 8192014057551464 19 := by decide
theorem d881 : Rn 28 17028219401405234 11237330668795 11 := by decide
theorem d882 : Rn 10 15784672983329 1248592296533 4 := by decide
theorem d883 : Rn 10 47354018949983 11237330668795 5 := by decide
theorem d884 : Rn 13 84938068008370 2519525210698 5 := by decide
theorem d885 : Rn 13 764442612075329 7558575632093 4 := by decide
theorem d886 : Rn 47 3766514519900251 612244626199436 28 := by decide
theorem d887 : Rn 47 33898630679102258 2519525210698 21 := by decide
theorem d888 : Rn 20 3624024235023451 612244626199436 11 := by decide
theorem d889 : Rn 20 32616218115211058 68027180688827 7 := by decide
theorem d890 : Rn 10 31851775503137 7558575632093 5 := by decide
theorem d891 : Rn 10 95555326509407 68027180688827 6 := by decide
theorem d892 : Rn 42 3996761274187867 85553395220972 23 := by decide
theorem d893 : Rn 42 35970851467690802 3168644267444 18 := by decide
theorem d894 : Rn 39 4496356433461330 769980556988744 23 := by decide
theorem d895 : Rn 39 40467207901151969 85553395220972 19 := by decide
theorem d896 : Rn 31 4268025833324626 20789475038696105 21 := by decide
theorem d897 : Rn 31 38412232499921633 769980556988744 16 := by decide
theorem d898 : Rn 50 4210579778568274 561315826044795014 36 := by decide
theorem d899 : Rn 50 37895218007114465 20789475038696105 31 := by decide
theorem d900 : Rn 39 4496356433461339 561315826044795014 29 := by decide
theorem d901 : Rn 39 40467207901152050 256660185662923 20 := by decide
theorem d902 : Rn 11 26705281727261 3168644267444 5 := by decide
theorem d903 : Rn 11 80115845181779 256660185662923 8 := by decide
theorem d904 : Rn 26 2644790538240235 20944329029813 12 := by decide
theorem d905 : Rn 26 23803114844162114 188498961268312 12 := by decide
theorem d906 : Rn 32 6269133127680523 188498961268312 17 := by decide
theorem d907 : Rn 32 56422198149124706 2327147669981 11 := by decide
theorem d908 : Rn 42 2935341711358219 2327147669981 20 := by decide
theorem d909 : Rn 42 26418075402223970 20944329029801 20 := by decide
theorem d910 : Rn 39 40768634879956 62832987089432 25 := by decide
theorem d911 : Rn 39 366917713919603 20944329029801 22 := by decide
theorem d912 : Rn 39 9906778275840082 5089471954243994 24 := by decide
theorem d913 : Rn 39 89161004482560737 62832987089432 18 := by decide
theorem d914 : Rn 31 9403699691520082 15268415862731986 20 := by decide
theorem d915 : Rn 31 84633297223680737 5089471954243994 17 := by decide
theorem d916 : Rn 50 9277129359360082 412247228293763686 35 := by decide
theorem d917 : Rn 50 83494164234240737 15268415862731986 30 := by decide
theorem d918 : Rn 39 9906778275840091 412247228293763686 28 := by decide
theorem d919 : Rn 39 89161004482560818 1696490651414690 21 := by decide
theorem d920 : Rn 11 58839486766877 20944329029813 6 := by decide
theorem d921 : Rn 11 176518460300627 1696490651414690 9 := by decide
theorem d922 : Rn 42 1532639752225012 15001004569 16 := by decide
theorem d923 : Rn 42 13793757770025107 10935732330767 20 := by decide
theorem d924 : Rn 50 4843898476167412 15001004569 20 := by decide
theorem d925 : Rn 50 43595086285506707 2657382956376050 29 := by decide
theorem d926 : Rn 31 1636661688533074 2657382956376050 20 := by decide
theorem d927 : Rn 31 14729955196797665 32807196992297 14 := by decide
theorem d928 : Rn 11 30722057357213 10935732330767 6 := by decide
theorem d929 : Rn 11 92166172071635 32807196992297 6 := by decide
theorem d930 : Rn 12 2489564062315 1329266749094 7 := by decide
theorem d931 : Rn 12 22406076560834 35890202225504 8 := by decide
theorem d932 : Rn 34 176835992223826 3987800247278 18 := by decide
theorem d933 : Rn 34 1591523930014433 35890202225504 18 := by decide
theorem d934 : Rn 23 566514133291099 323011820029403 14 := by decide
theorem d935 : Rn 23 5098627199619890 3987800247278 8 := by decide
theorem d936 : Rn 26 503568118480978 11963400741830 13 := by decide
theorem d937 : Rn 26 4532113066328801 323011820029403 14 := by decide
theorem d938 : Rn 45 496790277193810 969035460088220 29 := by decide
theorem d939 : Rn 45 4471112494744289 11963400741830 23 := by decide
theorem d940 : Rn 34 530507976671323 969035460088220 22 := by decide
theorem d941 : Rn 34 4774571790041906 3987800247277 15 := by decide
theorem d942 : Rn 11 3734346093473 1329266749094 6 := by decide
theorem d943 : Rn 11 11203038280415 3987800247277 6 := by decide
theorem d944 : Rn 43 9407183116566619 100683578512106 23 := by decide
theorem d945 : Rn 43 84664648049099570 100683578512115 21 := by decide
theorem d946 : Rn 16 9051301785143179 8155369859480588 10 := by decide
theorem d947 : Rn 16 81461716066288610 100683578512106 4 := by decide
theorem d948 : Rn 46 8361940548059218 2718456619826863 28 := by decide
theorem d949 : Rn 46 75257464932532961 8155369859480588 27 := by decide
theorem d950 : Rn 35 8929474598928475 2718456619826863 21 := by decide
theorem d951 : Rn 35 80365271390356274 906152206608958 18 := by decide
theorem d952 : Rn 22 7151645854927963 8155369859480612 14 := by decide
theorem d953 : Rn 22 64364812694351666 906152206608958 10 := by decide
theorem d954 : Rn 33 6697105949196370 8155369859480612 21 := by decide
theorem d955 : Rn 33 60273953542767329 8155369859480606 19 := by decide
theorem d956 : Rn 12 5091357254143051 302050735536320 5 := by decide
theorem d957 : Rn 12 45822215287287458 8155369859480606 6 := by decide
theorem d958 : Rn 43 9407183116566610 2718456619826861 26 := by decide
theorem d959 : Rn 43 84664648049099489 302050735536320 22 := by decide
theorem d960 : Rn 32 10045658923794523 2718456619826861 19 := by decide
theorem d961 : Rn 32 90410930314150706 11187064279123 12 := by decide
theorem d962 : Rn 12 62856262396829 100683578512115 8 := by decide
theorem d963 : Rn 12 188568787190483 11187064279123 5 := by decide
theorem d964 : Rn 43 6341903612117236 93108890974 17 := by decide
theorem d965 : Rn 43 57077132509055123 67876381519813 21 := by decide
theorem d966 : Rn 49 15032660413907188 93108890974 20 := by decide
theorem d967 : Rn 49 135293943725164691 67876381519811 24 := by decide
theorem d968 : Rn 12 127124672476061 67876381519813 7 := by decide
theorem d969 : Rn 12 381374017428179 67876381519811 6 := by decide
theorem d970 : Rn 38 7699548075981355 10851955014646 18 := by decide
theorem d971 : Rn 38 69295932683832194 10851955014647 16 := by decide
theorem d972 : Rn 14 6585127072591060 10851955014646 3 := by decide
theorem d973 : Rn 14 59266143653319539 879008356186319 5 := by decide
theorem d974 : Rn 32 9744740533665874 7911075205676864 20 := by decide
theorem d975 : Rn 32 87702664802992865 879008356186319 16 := by decide
theorem d976 : Rn 51 9613579917459538 1922391274979478185 37 := by decide
theorem d977 : Rn 51 86522219257135841 7911075205676864 30 := by decide
theorem d978 : Rn 40 10266064101310555 1922391274979478185 30 := by decide
theorem d979 : Rn 40 92394576911794994 2637025068558977 22 := by decide
theorem d980 : Rn 12 60973398820289 10851955014647 6 := by decide
theorem d981 : Rn 12 182920196460863 2637025068558977 10 := by decide
theorem d982 : Rn 13 23912367422059 2127943829429 6 := by decide
theorem d983 : Rn 13 215211306798530 172363450183739 8 := by decide
theorem d984 : Rn 26 2418396468166747 172363450183735 14 := by decide
theorem d985 : Rn 26 21765568213500722 172363450183739 12 := by decide
theorem d986 : Rn 37 2264689513857106 172363450183735 21 := by decide
theorem d987 : Rn 37 20382205624713953 517090350551206 20 := by decide
theorem d988 : Rn 36 3397034270785627 1551271051653599 22 := by decide
theorem d989 : Rn 36 30573308437070642 517090350551206 19 := by decide
theorem d990 : Rn 38 4529379027714139 172363450183732 21 := by decide
theorem d991 : Rn 38 40764411249427250 1551271051653599 21 := by decide
theorem d992 : Rn 46 4771691485986898 1551271051653584 28 := by decide
theorem d993 : Rn 46 42945223373882081 172363450183732 24 := by decide
theorem d994 : Rn 35 5095551406178395 1551271051653584 21 := by decide
theorem d995 : Rn 35 45859962655605554 57454483394578 16 := by decide
theorem d996 : Rn 12 35868551133089 2127943829429 5 := by decide
theorem d997 : Rn 12 107605653399263 57454483394578 7 := by decide
theorem d998 : Rn 15 267031896566194 5940742571923 6 := by decide
theorem d999 : Rn 15 2403287069095745 17822227715768 5 := by decide
theorem d1000 : Rn 35 14225638265190955 5940742571927 15 := by decide
theorem d1001 : Rn 35 128030744386718594 5940742571923 13 := by decide
theorem d1002 : Rn 43 14986680641519707 4330801334931344 26 := by decide
theorem d1003 : Rn 43 134880125773677362 5940742571927 18 := by decide
theorem d1004 : Rn 27 13503242572038226 1443600444977117 15 := by decide
theorem d1005 : Rn 27 121529183148344033 4330801334931344 14 := by decide
theorem d1006 : Rn 46 13321493903573074 12992404004794037 29 := by decide
theorem d1007 : Rn 46 119893445132157665 1443600444977117 25 := by decide
theorem d1008 : Rn 35 14225638265192539 12992404004794037 22 := by decide
theorem d1009 : Rn 35 128030744386732850 481200148325708 17 := by decide
theorem d1010 : Rn 12 100136961212321 17822227715768 6 := by decide
theorem d1011 : Rn 12 300410883636959 481200148325708 8 := by decide
theorem d1012 : Rn 42 3237094839288475 23097406054081 22 := by decide
theorem d1013 : Rn 42 29133853553596274 95051053721 15 := by decide
theorem d1014 : Rn 52 4547030336667739 5612669671140346 33 := by decide
theorem d1015 : Rn 52 40923273030009650 95051053721 21 := by decide
theorem d1016 : Rn 33 4609066675470427 5612669671140346 21 := by decide
theorem d1017 : Rn 33 41481600079233842 623629963460042 17 := by decide
theorem d1018 : Rn 31 3456800006602843 623629963460042 18 := by decide
theorem d1019 : Rn 31 31111200059425586 207876654486683 15 := by decide
theorem d1020 : Rn 13 28839193780673 23097406054081 8 := by decide
theorem d1021 : Rn 13 86517581342015 207876654486683 9 := by decide
theorem d1022 : Rn 42 17664886418965147 378128916304217 23 := by decide
theorem d1023 : Rn 42 158983977770686322 172898452814 14 := by decide
theorem d1024 : Rn 50 18609921494876251 1134386748912602 29 := by decide
theorem d1025 : Rn 50 167489293453886258 172898452814 19 := by decide
theorem d1026 : Rn 34 16767841405501531 1134386748912602 19 := by decide
theorem d1027 : Rn 34 150910572649513778 10209480740213426 19 := by decide
theorem d1028 : Rn 39 19872997221335131 30628442220640226 25 := by decide
theorem d1029 : Rn 39 178856974992016178 10209480740213426 22 := by decide
theorem d1030 : Rn 50 18609921494876242 30628442220640226 32 := by decide
theorem d1031 : Rn 50 167489293453886177 10209480740213408 29 := by decide
theorem d1032 : Rn 23 17905893141519442 10209480740213410 14 := by decide
theorem d1033 : Rn 23 161153038273674977 10209480740213408 12 := by decide
theorem d1034 : Rn 42 17664886418964562 10209480740213411 26 := by decide
theorem d1035 : Rn 42 158983977770681057 10209480740213410 24 := by decide
theorem d1036 : Rn 31 18863821581189211 10209480740213411 19 := by decide
theorem d1037 : Rn 31 169774394230702898 378128916304201 14 := by decide
theorem d1038 : Rn 13 157376013939137 378128916304217 9 := by decide
theorem d1039 : Rn 13 472128041817407 378128916304201 8 := by decide
theorem d1040 : Rn 52 14680129498249483 223710567233213 29 := by decide
theorem d1041 : Rn 52 132121165484245346 24856729692581 25 := by decide
theorem d1042 : Rn 15 10055621216869579 2013395105098919 8 := by decide
theorem d1043 : Rn 15 90500590951826210 223710567233213 4 := by decide
theorem d1044 : Rn 33 14880414391861330 54361667837670779 22 := by decide
theorem d1045 : Rn 33 133923729526751969 2013395105098919 17 := by decide
theorem d1046 : Rn 52 14680129498251346 489255010539037042 36 := by decide
theorem d1047 : Rn 52 132121165484262113 54361667837670779 32 := by decide
theorem d1048 : Rn 41 15676485943689307 489255010539037042 29 := by decide
theorem d1049 : Rn 41 141088373493203762 671131701699643 21 := by decide
theorem d1050 : Rn 13 93107603859905 24856729692581 7 := by decide
theorem d1051 : Rn 13 279322811579711 671131701699643 9 := by decide
theorem d1052 : Rn 14 83494539266347 100306580589575 9 := by decide
theorem d1053 : Rn 14 751450853397122 11145175621064 5 := by decide
theorem d1054 : Rn 52 19746679079040715 100306580589569 28 := by decide
theorem d1055 : Rn 52 177720111711366434 11145175621064 24 := by decide
theorem d1056 : Rn 30 22518099281313883 902759225306120 16 := by decide
theorem d1057 : Rn 30 202662893531824946 100306580589569 12 := by decide
theorem d1058 : Rn 33 20016088250056786 24374499083265223 21 := by decide
theorem d1059 : Rn 33 180144794250511073 902759225306120 16 := by decide
theorem d1060 : Rn 52 19746679079043154 658111475248161053 36 := by decide
theorem d1061 : Rn 52 177720111711388385 24374499083265223 31 := by decide
theorem d1062 : Rn 41 21086907786068059 658111475248161053 29 := by decide
theorem d1063 : Rn 41 189782170074612530 902759225306123 21 := by decide
theorem d1064 : Rn 13 125241808899521 100306580589575 8 := by decide
theorem d1065 : Rn 13 375725426698559 902759225306123 9 := by decide
theorem d1066 : Rn 14 169185752705323 67750715545633 8 := by decide
theorem d1067 : Rn 14 1522671774347906 7527857282848 4 := by decide
theorem d1068 : Rn 49 45014487077484235 203252146636895 26 := by decide
theorem d1069 : Rn 49 405130383697358114 7527857282848 21 := by decide
theorem d1070 : Rn 14 41112137907393364 203252146636895 4 := by decide
theorem d1071 : Rn 14 370009241166540275 16463423877588371 6 := by decide
theorem d1072 : Rn 23 28874368461708370 49390271632765120 15 := by decide
theorem d1073 : Rn 23 259869316155375329 16463423877588371 12 := by decide
theorem d1074 : Rn 42 28485730103722066 16463423877588374 26 := by decide
theorem d1075 : Rn 42 256371570933498593 49390271632765120 25 := by decide
theorem d1076 : Rn 31 30419087762128987 16463423877588374 19 := by decide
theorem d1077 : Rn 31 273771789859160882 5487807959196131 16 := by decide
theorem d1078 : Rn 13 253778629057985 67750715545633 7 := by decide
theorem d1079 : Rn 13 761335887173951 5487807959196131 10 := by decide
theorem d1080 : Rn 15 319145376223531 575110330829576 10 := by decide
theorem d1081 : Rn 15 2872308386011778 63901147869953 6 := by decide
theorem d1082 : Rn 50 84913565026219579 63901147869953 25 := by decide
theorem d1083 : Rn 50 764222085235976210 63901147869962 23 := by decide
theorem d1084 : Rn 45 71645820490874971 5175992977466102 26 := by decide
theorem d1085 : Rn 45 644812384417874738 63901147869962 20 := by decide
theorem d1086 : Rn 34 76508500690206802 46583936797194910 21 := by decide
theorem d1087 : Rn 34 688576506211861217 5175992977466102 17 := by decide
theorem d1088 : Rn 53 75478724467753042 11319896641718363291 38 := by decide
theorem d1089 : Rn 53 679308520209777377 46583936797194910 31 := by decide
theorem d1090 : Rn 42 80601548052234331 11319896641718363291 31 := by decide
theorem d1091 : Rn 42 725413932470108978 5175992977466107 22 := by decide
theorem d1092 : Rn 14 478718064335297 575110330829576 9 := by decide
theorem d1093 : Rn 14 1436154193005887 5175992977466107 10 := by decide
theorem d1094 : Rn 16 147762949345579 44378938781267 9 := by decide
theorem d1095 : Rn 16 1329866544110210 14792979593756 6 := by decide
theorem d1096 : Rn 54 34946327821416139 133136816343797 29 := by decide
theorem d1097 : Rn 54 314516950392745250 14792979593756 25 := by decide
theorem d1098 : Rn 32 39850998552723547 399410449031390 16 := by decide
theorem d1099 : Rn 32 358658986974511922 133136816343797 13 := by decide
theorem d1100 : Rn 35 35423109824643154 32352246371542585 22 := by decide
theorem d1101 : Rn 35 318807988421788385 399410449031390 16 := by decide
theorem d1102 : Rn 54 34946327821418578 873510652031649815 37 := by decide
theorem d1103 : Rn 54 314516950392767201 32352246371542585 32 := by decide
theorem d1104 : Rn 43 37318173313204315 873510652031649815 30 := by decide
theorem d1105 : Rn 43 335863559818838834 10784082123847556 24 := by decide
theorem d1106 : Rn 15 221644424018369 44378938781267 8 := by decide
theorem d1107 : Rn 15 664933272055103 10784082123847556 12 := by decide
theorem d1108 : Rn 20 23545334548871380 1818821047267 4 := by decide
theorem d1109 : Rn 20 211908010939842419 441973514485775 7 := by decide
theorem d1110 : Rn 52 87008340835565659 1325920543457311 29 := by decide
theorem d1111 : Rn 52 783075067520090930 1818821047267 21 := by decide
theorem d1112 : Rn 19 105954005469920203 1325920543457311 8 := by decide
theorem d1113 : Rn 19 953586049229281826 3977761630371932 7 := by decide
theorem d1114 : Rn 35 117593891555770450 322198692060126437 23 := by decide
theorem d1115 : Rn 35 1058345024001934049 3977761630371932 17 := by decide
theorem d1116 : Rn 54 116011121114087506 8699364685623413846 38 := by decide
theorem d1117 : Rn 54 1044100090026787553 322198692060126437 33 := by decide
theorem d1118 : Rn 43 123884922791264347 8699364685623413846 31 := by decide
theorem d1119 : Rn 43 1114964305121379122 11933284891115803 23 := by decide
theorem d1120 : Rn 15 735791704652225 441973514485775 9 := by decide
theorem d1121 : Rn 15 2207375113956671 11933284891115803 11 := by decide

/-! ## Arithmetic -/

/-- Residues of a parent `c + 2^S 3^E m` with `S ≥ 5`, `E ≥ 2`: it sits in the same row as its
centre and keeps `c % 9`. -/
theorem facts (c S E n : ℕ) (hS : 5 ≤ S) (hE : 2 ≤ E) :
    (c + 2^S*3^E*n) % 288 = c % 288 ∧ (c + 2^S*3^E*n) % 144 = c % 144
      ∧ (c + 2^S*3^E*n) % 9 = c % 9 := by
  obtain ⟨u, rfl⟩ : ∃ u, S = u + 5 := ⟨S - 5, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, E = v + 2 := ⟨E - 2, by omega⟩
  have e1 : 2^(u+5)*3^(v+2)*n = 288*(2^u*3^v*n) := by ring
  rw [e1]
  exact ⟨by omega, by omega, by omega⟩

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

/-! ## Arms: one `affine_run` each, no parity assumption on the class variable `m` -/

/-- `k` forced steps on `c + 2^k 3^E m` reach `T^k(c) + 3^(E+o) m`. -/
theorem arm {c k o v E D m : ℕ} (hr : shortcutStep^[k] c = v) (ho : oddc k c = o)
    (hD : E + o = D) : P (c + 2^k*3^E*m) ↔ P (v + 3^D*m) := by
  have h1 : c + 2^k*3^E*m = c + 2^k*(3^E*m) := by ring
  rw [h1, affine_run hp k, hr, ho, show (3:ℕ)^o*(3^E*m) = 3^(E+o)*m by ring, hD]

/-- The same for the upper arm `9b - 1` of `b = c + 2^k 3^E m`. -/
theorem up {c u k o v E D m : ℕ} (hc : 1 ≤ c) (hu : 9*c - 1 = u)
    (hr : shortcutStep^[k] u = v) (ho : oddc k u = o) (hD : E + 2 + o = D) :
    P (9*(c + 2^k*3^E*m) - 1) ↔ P (v + 3^D*m) := by
  rw [ninefold c _ hc, hu, show 9*(2^k*3^E*m) = 2^k*3^(E+2)*m by ring,
    arm hp hr ho (rfl : E + 2 + o = E + 2 + o), hD]

/-! ## Labels, as orbit values (no parity assumption) -/

/-- Even grade: `X_(2g)(n) ↔ P(1 + 3^g n)`, which is `T^(2g)` of the label. -/
theorem lab_even (g n : ℕ) : P (1 + 2^(2*g)*n) ↔ P (1 + 3^g*n) := by
  have h1 := grade_transport hp g 0 n
  rw [show (0:ℕ) + 2*g = 2*g by ring, show (2:ℕ)^0*3^g*n = 3^g*n by ring] at h1
  exact h1.symm

/-- Odd grade: `X_(2g+1)(n) ↔ P(2 + 3^(g+1) n)`, which is `T^(2g+1)` of the label. -/
theorem lab_odd (g n : ℕ) : P (1 + 2^(2*g+1)*n) ↔ P (2 + 3^(g+1)*n) := by
  have t1 : P (1 + 2^1*3^g*n) ↔ P (1 + 2^(2*g+1)*n) := by
    have h1 := grade_transport hp g 1 n
    rw [show (1:ℕ) + 2*g = 2*g+1 by ring] at h1
    exact h1
  have t2 : P (1 + 2^1*3^g*n) ↔ P (2 + 3^(g+1)*n) := by
    rw [show (1:ℕ) + 2^1*3^g*n = 1 + 2*(3^g*n) by ring, hp (1 + 2*(3^g*n)), step_one_two,
      show (2:ℕ) + 3*(3^g*n) = 2 + 3^(g+1)*n by ring]
  exact t1.symm.trans t2

/-! ## Buying one parent on the class -/

/-- A bottom parent `1 mod 9`, below the source at this height on the whole class: the callback
`below` pays for it. The price splits into the constant term `hQ` and the slope `hR`. -/
theorem buyC {i m c S E Q R : ℕ} (hsrc : 272 + 432*i = Q + R*m)
    (hbot : Bottom (c + 2^S*3^E*m)) (h9 : (c + 2^S*3^E*m) % 9 = 1) (hc0 : 0 < c)
    (hQ : 3*c ≤ Q) (hR : 3*(2^S*3^E) ≤ R)
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (c + 2^S*3^E*m) ↔ P (9*(c + 2^S*3^E*m) - 1) := by
  apply below _ (Nat.lt_of_lt_of_le hc0 (Nat.le_add_right _ _)) h9
  rw [rank_bottom _ hbot, rank_bottom (91 + 144*i) (Or.inr (Or.inl (by omega)))]
  have h1 : 3*(2^S*3^E*m) ≤ R*m := by
    calc 3*(2^S*3^E*m) = (3*(2^S*3^E))*m := by ring
      _ ≤ R*m := Nat.mul_le_mul_right m hR
  obtain ⟨X, hX⟩ : ∃ X, 2^S*3^E*m = X := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, R*m = Z := ⟨_, rfl⟩
  rw [hX] at h1 ⊢
  rw [hZ] at h1 hsrc
  omega

/-- **The folded helper step.** One parent `c + 2^S 3^E m` of the class, bought by `below` and
run on both arms in a single lemma: the whole `q` / `lo` / `up` block of one helper, with the
numeral side conditions bundled into `hn` so a call site is one line. `hlo` and `hup` are the
two `decide` facts of the helper's centre and of `9c - 1`. -/
theorem link {i m : ℕ} (c S E : ℕ) {u Q R vl vu ol ou Dl Du : ℕ}
    (hsrc : 272 + 432*i = Q + R*m) (hb : Bottom c)
    (hlo : shortcutStep^[S] c = vl ∧ oddc S c = ol)
    (hup : shortcutStep^[S] u = vu ∧ oddc S u = ou)
    (hn : 5 ≤ S ∧ 2 ≤ E ∧ c % 9 = 1 ∧ 0 < c ∧ 3*c ≤ Q ∧ 3*(2^S*3^E) ≤ R ∧ 9*c - 1 = u
      ∧ E + ol = Dl ∧ E + 2 + ou = Du)
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (vl + 3^Dl*m) ↔ P (vu + 3^Du*m) := by
  obtain ⟨hS, hE, hc9, hc0, hQ, hR, hu, hDl, hDu⟩ := hn
  obtain ⟨m288, m144, m9⟩ := facts c S E m hS hE
  have hbot : Bottom (c + 2^S*3^E*m) := by
    rcases hb with h1 | h1 | h1
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
  have q := buyC hp hsrc hbot (by omega) hc0 hQ hR below
  have hl2 : P (c + 2^S*3^E*m) ↔ P (vl + 3^Dl*m) := arm hp hlo.1 hlo.2 hDl
  have hu2 : P (9*(c + 2^S*3^E*m) - 1) ↔ P (vu + 3^Du*m) :=
    up hp (by omega) hu hup.1 hup.2 hDu
  exact hl2.symm.trans (q.trans hu2)

/-! ## The classes -/

/-- The class `n = 143 mod 512` of height 44: 7 parents link the two labels. -/
theorem cls63 (i m : ℕ) (h : 272 + 432*i = 2^44*(143 + 512*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(143 + 512*m)) ↔ P (1 + 2^45*(143 + 512*m)) := by
  have hsrc : 272 + 432*i = 2^44*143 + 2^53*m := by rw [h]; ring
  have e1 : P (78881686949 + 3^24*m) ↔ P (6389416642700 + 3^28*m) :=
    link hp 335803091779828 39 7 hsrc (Or.inl (by norm_num)) d754 d755 (by norm_num) below
  have e2 : P (78881686949 + 3^24*m) ↔ P (19168249928120 + 3^29*m) :=
    link hp 335803091780116 39 7 hsrc (Or.inl (by norm_num)) d756 d757 (by norm_num) below
  have e3 : P (19168249928086 + 3^29*m) ↔ P (19168249928120 + 3^29*m) :=
    link hp 530651799355483 46 3 hsrc (Or.inr (Or.inl (by norm_num))) d758 d759 (by norm_num) below
  have e4 : P (4657884732524746 + 3^34*m) ↔ P (19168249928086 + 3^29*m) :=
    link hp 637501182050395 32 12 hsrc (Or.inr (Or.inl (by norm_num))) d760 d761 (by norm_num) below
  have e5 : P (4657884732524746 + 3^34*m) ↔ P (57504749784257 + 3^30*m) :=
    link hp 596983274274898 43 5 hsrc (Or.inr (Or.inr (by norm_num))) d762 d763 (by norm_num) below
  have e6 : P (517542748058315 + 3^32*m) ↔ P (57504749784257 + 3^30*m) :=
    link hp 574398915083227 16 22 hsrc (Or.inr (Or.inl (by norm_num))) d764 d765 (by norm_num) below
  have e7 : P (517542748058315 + 3^32*m) ↔ P (19168249928087 + 3^29*m) :=
    link hp 566667717378139 35 10 hsrc (Or.inr (Or.inl (by norm_num))) d766 d767 (by norm_num) below
  have L10 := lab_odd hp 21 (143 + 512*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(143 + 512*m)) ↔ P (6389416642700 + 3^28*m) := by
    rw [L10, show 2 + 3^22*(143 + 512*m) = 4487491524089 + 2^9*3^22*m by ring]
    exact arm hp d768.1 d768.2 (by norm_num)
  have L20 := lab_odd hp 22 (143 + 512*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(143 + 512*m)) ↔ P (19168249928087 + 3^29*m) := by
    rw [L20, show 2 + 3^23*(143 + 512*m) = 13462474572263 + 2^9*3^23*m by ring]
    exact arm hp d769.1 d769.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.trans
    (e3.symm.trans
    (e4.symm.trans
    (e5.trans
    (e6.symm.trans
    (e7))))))).trans L2.symm)

/-- The class `n = 399 mod 512` of height 44: 4 parents link the two labels. -/
theorem cls64 (i m : ℕ) (h : 272 + 432*i = 2^44*(399 + 512*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(399 + 512*m)) ↔ P (1 + 2^45*(399 + 512*m)) := by
  have hsrc : 272 + 432*i = 2^44*399 + 2^53*m := by rw [h]; ring
  have e1 : P (5942604290060 + 3^27*m) ↔ P (53483438610532 + 3^29*m) :=
    link hp 8347361855995 10 21 hsrc (Or.inr (Or.inl (by norm_num))) d770 d771 (by norm_num) below
  have e2 : P (1444052842484278 + 3^32*m) ↔ P (53483438610532 + 3^29*m) :=
    link hp 1054081208549467 36 9 hsrc (Or.inr (Or.inl (by norm_num))) d772 d773 (by norm_num) below
  have e3 : P (1444052842484278 + 3^32*m) ↔ P (1444052842484276 + 3^32*m) :=
    link hp 987086563835986 47 2 hsrc (Or.inr (Or.inr (by norm_num))) d774 d775 (by norm_num) below
  have e4 : P (160450315831586 + 3^30*m) ↔ P (1444052842484276 + 3^32*m) :=
    link hp 1125622853075035 25 16 hsrc (Or.inr (Or.inl (by norm_num))) d776 d777 (by norm_num) below
  have L10 := lab_odd hp 21 (399 + 512*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(399 + 512*m)) ↔ P (5942604290060 + 3^27*m) := by
    rw [L10, show 2 + 3^22*(399 + 512*m) = 12521042783993 + 2^9*3^22*m by ring]
    exact arm hp d778.1 d778.2 (by norm_num)
  have L20 := lab_odd hp 22 (399 + 512*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(399 + 512*m)) ↔ P (160450315831586 + 3^30*m) := by
    rw [L20, show 2 + 3^23*(399 + 512*m) = 37563128351975 + 2^9*3^23*m by ring]
    exact arm hp d779.1 d779.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm.trans
    (e3.trans
    (e4.symm)))).trans L2.symm)

/-- The class `n = 79 mod 512` of height 44: 4 parents link the two labels. -/
theorem cls65 (i m : ℕ) (h : 272 + 432*i = 2^44*(79 + 512*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(79 + 512*m)) ↔ P (1 + 2^45*(79 + 512*m)) := by
  have hsrc : 272 + 432*i = 2^44*79 + 2^53*m := by rw [h]; ring
  have e1 : P (392201953981 + 3^26*m) ↔ P (95305074817376 + 3^31*m) :=
    link hp 62681535756370 20 18 hsrc (Or.inr (Or.inr (by norm_num))) d780 d781 (by norm_num) below
  have e2 : P (95305074817376 + 3^31*m) ↔ P (3529817585837 + 3^28*m) :=
    link hp 417405591355915 37 9 hsrc (Or.inr (Or.inl (by norm_num))) d782 d783 (by norm_num) below
  have e3 : P (31768358272427 + 3^30*m) ↔ P (3529817585837 + 3^28*m) :=
    link hp 293157287755867 46 3 hsrc (Or.inr (Or.inl (by norm_num))) d784 d785 (by norm_num) below
  have e4 : P (31768358272427 + 3^30*m) ↔ P (10589452757477 + 3^29*m) :=
    link hp 297156910252123 27 15 hsrc (Or.inr (Or.inl (by norm_num))) d786 d787 (by norm_num) below
  have L10 := lab_odd hp 21 (79 + 512*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(79 + 512*m)) ↔ P (392201953981 + 3^26*m) := by
    rw [L10, show 2 + 3^22*(79 + 512*m) = 2479103709113 + 2^9*3^22*m by ring]
    exact arm hp d788.1 d788.2 (by norm_num)
  have L20 := lab_odd hp 22 (79 + 512*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(79 + 512*m)) ↔ P (10589452757477 + 3^29*m) := by
    rw [L20, show 2 + 3^23*(79 + 512*m) = 7437311127335 + 2^9*3^23*m by ring]
    exact arm hp d789.1 d789.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.trans
    (e3.symm.trans
    (e4)))).trans L2.symm)

/-- The class `n = 335 mod 512` of height 44: 3 parents link the two labels. -/
theorem cls66 (i m : ℕ) (h : 272 + 432*i = 2^44*(335 + 512*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(335 + 512*m)) ↔ P (1 + 2^45*(335 + 512*m)) := by
  have hsrc : 272 + 432*i = 2^44*335 + 2^53*m := by rw [h]; ring
  have e1 : P (4989404604439 + 3^27*m) ↔ P (4989404604437 + 3^27*m) :=
    link hp 1260095758664212 27 15 hsrc (Or.inl (by norm_num)) d790 d791 (by norm_num) below
  have e2 : P (404141772959255 + 3^31*m) ↔ P (4989404604439 + 3^27*m) :=
    link hp 1243135334154331 46 3 hsrc (Or.inr (Or.inl (by norm_num))) d792 d793 (by norm_num) below
  have e3 : P (404141772959255 + 3^31*m) ↔ P (14968213813306 + 3^28*m) :=
    link hp 1196106520919131 19 20 hsrc (Or.inr (Or.inl (by norm_num))) d794 d795 (by norm_num) below
  have L10 := lab_odd hp 21 (335 + 512*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(335 + 512*m)) ↔ P (4989404604437 + 3^27*m) := by
    rw [L10, show 2 + 3^22*(335 + 512*m) = 10512654969017 + 2^9*3^22*m by ring]
    exact arm hp d796.1 d796.2 (by norm_num)
  have L20 := lab_odd hp 22 (335 + 512*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(335 + 512*m)) ↔ P (14968213813306 + 3^28*m) := by
    rw [L20, show 2 + 3^23*(335 + 512*m) = 31537964907047 + 2^9*3^23*m by ring]
    exact arm hp d797.1 d797.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3))).trans L2.symm)

/-- The class `n = 111 mod 512` of height 44: 2 parents link the two labels. -/
theorem cls67 (i m : ℕ) (h : 272 + 432*i = 2^44*(111 + 512*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(111 + 512*m)) ↔ P (1 + 2^45*(111 + 512*m)) := by
  have hsrc : 272 + 432*i = 2^44*111 + 2^53*m := by rw [h]; ring
  have e1 : P (551068568252 + 3^26*m) ↔ P (44636554028357 + 3^30*m) :=
    link hp 2322198411067 10 21 hsrc (Or.inr (Or.inl (by norm_num))) d798 d799 (by norm_num) below
  have e2 : P (4959617114261 + 3^28*m) ↔ P (44636554028357 + 3^30*m) :=
    link hp 247421787439195 31 12 hsrc (Or.inr (Or.inl (by norm_num))) d800 d801 (by norm_num) below
  have L10 := lab_odd hp 21 (111 + 512*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(111 + 512*m)) ↔ P (551068568252 + 3^26*m) := by
    rw [L10, show 2 + 3^22*(111 + 512*m) = 3483297616601 + 2^9*3^22*m by ring]
    exact arm hp d802.1 d802.2 (by norm_num)
  have L20 := lab_odd hp 22 (111 + 512*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(111 + 512*m)) ↔ P (4959617114261 + 3^28*m) := by
    rw [L20, show 2 + 3^23*(111 + 512*m) = 10449892849799 + 2^9*3^23*m by ring]
    exact arm hp d803.1 d803.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm)).trans L2.symm)

/-- The class `n = 367 mod 512` of height 44: 4 parents link the two labels. -/
theorem cls68 (i m : ℕ) (h : 272 + 432*i = 2^44*(367 + 512*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(367 + 512*m)) ↔ P (1 + 2^45*(367 + 512*m)) := by
  have hsrc : 272 + 432*i = 2^44*367 + 2^53*m := by rw [h]; ring
  have e1 : P (442746360227060 + 3^31*m) ↔ P (607333827472 + 3^25*m) :=
    link hp 460154371571803 27 14 hsrc (Or.inr (Or.inl (by norm_num))) d804 d805 (by norm_num) below
  have e2 : P (16398013341743 + 3^28*m) ↔ P (442746360227060 + 3^31*m) :=
    link hp 1164765753041131 22 18 hsrc (Or.inr (Or.inl (by norm_num))) d806 d807 (by norm_num) below
  have e3 : P (16398013341743 + 3^28*m) ↔ P (49194040025215 + 3^29*m) :=
    link hp 582382876520395 21 18 hsrc (Or.inr (Or.inl (by norm_num))) d808 d809 (by norm_num) below
  have e4 : P (49194040025215 + 3^29*m) ↔ P (5466004447247 + 3^27*m) :=
    link hp 1815843453271867 48 2 hsrc (Or.inr (Or.inl (by norm_num))) d810 d811 (by norm_num) below
  have L10 := lab_odd hp 21 (367 + 512*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(367 + 512*m)) ↔ P (607333827472 + 3^25*m) := by
    rw [L10, show 2 + 3^22*(367 + 512*m) = 11516848876505 + 2^9*3^22*m by ring]
    exact arm hp d812.1 d812.2 (by norm_num)
  have L20 := lab_odd hp 22 (367 + 512*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(367 + 512*m)) ↔ P (5466004447247 + 3^27*m) := by
    rw [L20, show 2 + 3^23*(367 + 512*m) = 34550546629511 + 2^9*3^23*m by ring]
    exact arm hp d813.1 d813.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.trans
    (e4)))).trans L2.symm)

/-- The class `n = 83 mod 1024` of height 44: 2 parents link the two labels. -/
theorem cls69 (i m : ℕ) (h : 272 + 432*i = 2^44*(83 + 1024*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(83 + 1024*m)) ↔ P (1 + 2^45*(83 + 1024*m)) := by
  have hsrc : 272 + 432*i = 2^44*83 + 2^54*m := by rw [h]; ring
  have e1 : P (68676713461 + 3^25*m) ↔ P (618090421148 + 3^27*m) :=
    link hp 154000347365755 46 3 hsrc (Or.inr (Or.inl (by norm_num))) d814 d815 (by norm_num) below
  have e2 : P (16688441370962 + 3^30*m) ↔ P (68676713461 + 3^25*m) :=
    link hp 185009084301403 32 12 hsrc (Or.inr (Or.inl (by norm_num))) d816 d817 (by norm_num) below
  have L10 := lab_odd hp 21 (83 + 1024*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(83 + 1024*m)) ↔ P (618090421148 + 3^27*m) := by
    rw [L10, show 2 + 3^22*(83 + 1024*m) = 2604627947549 + 2^10*3^22*m by ring]
    exact arm hp d818.1 d818.2 (by norm_num)
  have L20 := lab_odd hp 22 (83 + 1024*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(83 + 1024*m)) ↔ P (16688441370962 + 3^30*m) := by
    rw [L20, show 2 + 3^23*(83 + 1024*m) = 7813883842643 + 2^10*3^23*m by ring]
    exact arm hp d819.1 d819.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm)).trans L2.symm)

/-- The class `n = 595 mod 1024` of height 44: 3 parents link the two labels. -/
theorem cls70 (i m : ℕ) (h : 272 + 432*i = 2^44*(595 + 1024*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(595 + 1024*m)) ↔ P (1 + 2^45*(595 + 1024*m)) := by
  have hsrc : 272 + 432*i = 2^44*595 + 2^54*m := by rw [h]; ring
  have e1 : P (119634007418282 + 3^30*m) ↔ P (1476963054547 + 3^26*m) :=
    link hp 2794445309214811 41 7 hsrc (Or.inr (Or.inl (by norm_num))) d820 d821 (by norm_num) below
  have e2 : P (358902022254844 + 3^31*m) ↔ P (119634007418282 + 3^30*m) :=
    link hp 2794445309214802 41 7 hsrc (Or.inr (Or.inr (by norm_num))) d822 d823 (by norm_num) below
  have e3 : P (358902022254844 + 3^31*m) ↔ P (39878002472762 + 3^29*m) :=
    link hp 2984107368775771 30 14 hsrc (Or.inr (Or.inl (by norm_num))) d824 d825 (by norm_num) below
  have L10 := lab_odd hp 21 (595 + 1024*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(595 + 1024*m)) ↔ P (1476963054547 + 3^26*m) := by
    rw [L10, show 2 + 3^22*(595 + 1024*m) = 18671730467357 + 2^10*3^22*m by ring]
    exact arm hp d826.1 d826.2 (by norm_num)
  have L20 := lab_odd hp 22 (595 + 1024*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(595 + 1024*m)) ↔ P (39878002472762 + 3^29*m) := by
    rw [L20, show 2 + 3^23*(595 + 1024*m) = 56015191402067 + 2^10*3^23*m by ring]
    exact arm hp d827.1 d827.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3))).trans L2.symm)

/-- The class `n = 339 mod 1024` of height 44: 4 parents link the two labels. -/
theorem cls71 (i m : ℕ) (h : 272 + 432*i = 2^44*(339 + 1024*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(339 + 1024*m)) ↔ P (1 + 2^45*(339 + 1024*m)) := by
  have hsrc : 272 + 432*i = 2^44*339 + 2^54*m := by rw [h]; ring
  have e1 : P (1840353058654703 + 3^33*m) ↔ P (7573469377184 + 3^28*m) :=
    link hp 1886968111693915 46 4 hsrc (Or.inr (Or.inl (by norm_num))) d828 d829 (by norm_num) below
  have e2 : P (1840353058654706 + 3^33*m) ↔ P (1840353058654703 + 3^33*m) :=
    link hp 1700188904226898 30 14 hsrc (Or.inr (Or.inr (by norm_num))) d830 d831 (by norm_num) below
  have e3 : P (49689532583677109 + 3^36*m) ↔ P (1840353058654706 + 3^33*m) :=
    link hp 1677304988172370 49 2 hsrc (Or.inr (Or.inr (by norm_num))) d832 d833 (by norm_num) below
  have e4 : P (49689532583677109 + 3^36*m) ↔ P (68161224394624 + 3^30*m) :=
    link hp 1791145512271963 38 9 hsrc (Or.inr (Or.inl (by norm_num))) d834 d835 (by norm_num) below
  have L10 := lab_odd hp 21 (339 + 1024*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(339 + 1024*m)) ↔ P (7573469377184 + 3^28*m) := by
    rw [L10, show 2 + 3^22*(339 + 1024*m) = 10638179207453 + 2^10*3^22*m by ring]
    exact arm hp d836.1 d836.2 (by norm_num)
  have L20 := lab_odd hp 22 (339 + 1024*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(339 + 1024*m)) ↔ P (68161224394624 + 3^30*m) := by
    rw [L20, show 2 + 3^23*(339 + 1024*m) = 31914537622355 + 2^10*3^23*m by ring]
    exact arm hp d837.1 d837.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.symm.trans
    (e4)))).trans L2.symm)

/-- The class `n = 467 mod 1024` of height 44: 4 parents link the two labels. -/
theorem cls72 (i m : ℕ) (h : 272 + 432*i = 2^44*(467 + 1024*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(467 + 1024*m)) ↔ P (1 + 2^45*(467 + 1024*m)) := by
  have hsrc : 272 + 432*i = 2^44*467 + 2^54*m := by rw [h]; ring
  have e1 : P (42934438001 + 3^23*m) ↔ P (31299205302161 + 3^29*m) :=
    link hp 731095775576308 41 6 hsrc (Or.inl (by norm_num)) d838 d839 (by norm_num) below
  have e2 : P (42934438001 + 3^23*m) ↔ P (22817120665268717 + 3^35*m) :=
    link hp 2599451646492916 46 4 hsrc (Or.inl (by norm_num)) d840 d841 (by norm_num) below
  have e3 : P (2535235629474311 + 3^33*m) ↔ P (22817120665268717 + 3^35*m) :=
    link hp 866483882164306 46 3 hsrc (Or.inr (Or.inr (by norm_num))) d842 d843 (by norm_num) below
  have e4 : P (31299205302152 + 3^29*m) ↔ P (2535235629474311 + 3^33*m) :=
    link hp 2342148136501483 30 14 hsrc (Or.inr (Or.inl (by norm_num))) d844 d845 (by norm_num) below
  have L10 := lab_odd hp 21 (467 + 1024*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(467 + 1024*m)) ↔ P (31299205302161 + 3^29*m) := by
    rw [L10, show 2 + 3^22*(467 + 1024*m) = 14654954837405 + 2^10*3^22*m by ring]
    exact arm hp d846.1 d846.2 (by norm_num)
  have L20 := lab_odd hp 22 (467 + 1024*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(467 + 1024*m)) ↔ P (31299205302152 + 3^29*m) := by
    rw [L20, show 2 + 3^23*(467 + 1024*m) = 43964864512211 + 2^10*3^23*m by ring]
    exact arm hp d847.1 d847.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.trans
    (e3.symm.trans
    (e4.symm)))).trans L2.symm)

/-- The class `n = 407 mod 1024` of height 44: 6 parents link the two labels. -/
theorem cls73 (i m : ℕ) (h : 272 + 432*i = 2^44*(407 + 1024*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(407 + 1024*m)) ↔ P (1 + 2^45*(407 + 1024*m)) := by
  have hsrc : 272 + 432*i = 2^44*407 + 2^54*m := by rw [h]; ring
  have e1 : P (3030877125382 + 3^27*m) ↔ P (336764125043 + 3^25*m) :=
    link hp 1433620891828891 39 8 hsrc (Or.inr (Or.inl (by norm_num))) d848 d849 (by norm_num) below
  have e2 : P (736503141467515 + 3^32*m) ↔ P (336764125043 + 3^25*m) :=
    link hp 2013755546271835 49 2 hsrc (Or.inr (Or.inl (by norm_num))) d850 d851 (by norm_num) below
  have e3 : P (736503141467515 + 3^32*m) ↔ P (736503141467522 + 3^32*m) :=
    link hp 2041229746372699 30 14 hsrc (Or.inr (Or.inl (by norm_num))) d852 d853 (by norm_num) below
  have e4 : P (736503141467524 + 3^32*m) ↔ P (736503141467522 + 3^32*m) :=
    link hp 1453180161236050 20 20 hsrc (Or.inr (Or.inr (by norm_num))) d854 d855 (by norm_num) below
  have e5 : P (6628528273207724 + 3^34*m) ↔ P (736503141467524 + 3^32*m) :=
    link hp 1433620891828306 39 8 hsrc (Or.inr (Or.inr (by norm_num))) d856 d857 (by norm_num) below
  have e6 : P (6628528273207724 + 3^34*m) ↔ P (81833682385282 + 3^30*m) :=
    link hp 1530922309779547 28 15 hsrc (Or.inr (Or.inl (by norm_num))) d858 d859 (by norm_num) below
  have L10 := lab_odd hp 21 (407 + 1024*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(407 + 1024*m)) ↔ P (3030877125382 + 3^27*m) := by
    rw [L10, show 2 + 3^22*(407 + 1024*m) = 12772091260865 + 2^10*3^22*m by ring]
    exact arm hp d860.1 d860.2 (by norm_num)
  have L20 := lab_odd hp 22 (407 + 1024*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(407 + 1024*m)) ↔ P (81833682385282 + 3^30*m) := by
    rw [L20, show 2 + 3^23*(407 + 1024*m) = 38316273782591 + 2^10*3^23*m by ring]
    exact arm hp d861.1 d861.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm.trans
    (e3.trans
    (e4.symm.trans
    (e5.symm.trans
    (e6)))))).trans L2.symm)

/-- The class `n = 631 mod 1024` of height 44: 4 parents link the two labels. -/
theorem cls74 (i m : ℕ) (h : 272 + 432*i = 2^44*(631 + 1024*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(631 + 1024*m)) ↔ P (1 + 2^45*(631 + 1024*m)) := by
  have hsrc : 272 + 432*i = 2^44*631 + 2^54*m := by rw [h]; ring
  have e1 : P (14096929725668 + 3^28*m) ↔ P (380617102592981 + 3^31*m) :=
    link hp 13200965742187 11 21 hsrc (Or.inr (Or.inl (by norm_num))) d862 d863 (by norm_num) below
  have e2 : P (10276661770009957 + 3^34*m) ↔ P (380617102592981 + 3^31*m) :=
    link hp 1666980557881435 37 9 hsrc (Or.inr (Or.inl (by norm_num))) d864 d865 (by norm_num) below
  have e3 : P (10276661770009957 + 3^34*m) ↔ P (1141851307778885 + 3^32*m) :=
    link hp 1561031633535058 48 2 hsrc (Or.inr (Or.inr (by norm_num))) d866 d867 (by norm_num) below
  have e4 : P (1141851307778885 + 3^32*m) ↔ P (126872367530987 + 3^30*m) :=
    link hp 1689723614999899 18 21 hsrc (Or.inr (Or.inl (by norm_num))) d868 d869 (by norm_num) below
  have L10 := lab_odd hp 21 (631 + 1024*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(631 + 1024*m)) ↔ P (14096929725668 + 3^28*m) := by
    rw [L10, show 2 + 3^22*(631 + 1024*m) = 19801448613281 + 2^10*3^22*m by ring]
    exact arm hp d870.1 d870.2 (by norm_num)
  have L20 := lab_odd hp 22 (631 + 1024*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(631 + 1024*m)) ↔ P (126872367530987 + 3^30*m) := by
    rw [L20, show 2 + 3^23*(631 + 1024*m) = 59404345839839 + 2^10*3^23*m by ring]
    exact arm hp d871.1 d871.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm.trans
    (e3.trans
    (e4)))).trans L2.symm)

/-- The class `n = 503 mod 1024` of height 44: 5 parents link the two labels. -/
theorem cls75 (i m : ℕ) (h : 272 + 432*i = 2^44*(503 + 1024*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(503 + 1024*m)) ↔ P (1 + 2^45*(503 + 1024*m)) := by
  have hsrc : 272 + 432*i = 2^44*503 + 2^54*m := by rw [h]; ring
  have e1 : P (3745776889601 + 3^27*m) ↔ P (1248592296533 + 3^26*m) :=
    link hp 42092461288882 13 21 hsrc (Or.inr (Or.inr (by norm_num))) d872 d873 (by norm_num) below
  have e2 : P (101135976019154 + 3^30*m) ↔ P (3745776889601 + 3^27*m) :=
    link hp 1866558427103323 47 3 hsrc (Or.inr (Or.inl (by norm_num))) d874 d875 (by norm_num) below
  have e3 : P (910223784172385 + 3^32*m) ↔ P (101135976019154 + 3^30*m) :=
    link hp 1795945014991954 20 20 hsrc (Or.inr (Or.inr (by norm_num))) d876 d877 (by norm_num) below
  have e4 : P (8192014057551464 + 3^34*m) ↔ P (910223784172385 + 3^32*m) :=
    link hp 1771772256976978 39 8 hsrc (Or.inr (Or.inr (by norm_num))) d878 d879 (by norm_num) below
  have e5 : P (8192014057551464 + 3^34*m) ↔ P (11237330668795 + 3^28*m) :=
    link hp 1892024377933915 28 15 hsrc (Or.inr (Or.inl (by norm_num))) d880 d881 (by norm_num) below
  have L10 := lab_odd hp 21 (503 + 1024*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(503 + 1024*m)) ↔ P (1248592296533 + 3^26*m) := by
    rw [L10, show 2 + 3^22*(503 + 1024*m) = 15784672983329 + 2^10*3^22*m by ring]
    exact arm hp d882.1 d882.2 (by norm_num)
  have L20 := lab_odd hp 22 (503 + 1024*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(503 + 1024*m)) ↔ P (11237330668795 + 3^28*m) := by
    rw [L20, show 2 + 3^23*(503 + 1024*m) = 47354018949983 + 2^10*3^23*m by ring]
    exact arm hp d883.1 d883.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.symm.trans
    (e4.symm.trans
    (e5))))).trans L2.symm)

/-- The class `n = 1015 mod 1024` of height 44: 3 parents link the two labels. -/
theorem cls76 (i m : ℕ) (h : 272 + 432*i = 2^44*(1015 + 1024*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(1015 + 1024*m)) ↔ P (1 + 2^45*(1015 + 1024*m)) := by
  have hsrc : 272 + 432*i = 2^44*1015 + 2^54*m := by rw [h]; ring
  have e1 : P (2519525210698 + 3^26*m) ↔ P (7558575632093 + 3^27*m) :=
    link hp 84938068008370 13 21 hsrc (Or.inr (Or.inr (by norm_num))) d884 d885 (by norm_num) below
  have e2 : P (612244626199436 + 3^31*m) ↔ P (2519525210698 + 3^26*m) :=
    link hp 3766514519900251 47 3 hsrc (Or.inr (Or.inl (by norm_num))) d886 d887 (by norm_num) below
  have e3 : P (612244626199436 + 3^31*m) ↔ P (68027180688827 + 3^29*m) :=
    link hp 3624024235023451 20 20 hsrc (Or.inr (Or.inl (by norm_num))) d888 d889 (by norm_num) below
  have L10 := lab_odd hp 21 (1015 + 1024*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(1015 + 1024*m)) ↔ P (7558575632093 + 3^27*m) := by
    rw [L10, show 2 + 3^22*(1015 + 1024*m) = 31851775503137 + 2^10*3^22*m by ring]
    exact arm hp d890.1 d890.2 (by norm_num)
  have L20 := lab_odd hp 22 (1015 + 1024*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(1015 + 1024*m)) ↔ P (68027180688827 + 3^29*m) := by
    rw [L20, show 2 + 3^23*(1015 + 1024*m) = 95555326509407 + 2^10*3^23*m by ring]
    exact arm hp d891.1 d891.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3))).trans L2.symm)

/-- The class `n = 851 mod 2048` of height 44: 5 parents link the two labels. -/
theorem cls77 (i m : ℕ) (h : 272 + 432*i = 2^44*(851 + 2048*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(851 + 2048*m)) ↔ P (1 + 2^45*(851 + 2048*m)) := by
  have hsrc : 272 + 432*i = 2^44*851 + 2^55*m := by rw [h]; ring
  have e1 : P (85553395220972 + 3^30*m) ↔ P (3168644267444 + 3^27*m) :=
    link hp 3996761274187867 42 7 hsrc (Or.inr (Or.inl (by norm_num))) d892 d893 (by norm_num) below
  have e2 : P (769980556988744 + 3^32*m) ↔ P (85553395220972 + 3^30*m) :=
    link hp 4496356433461330 39 9 hsrc (Or.inr (Or.inr (by norm_num))) d894 d895 (by norm_num) below
  have e3 : P (20789475038696105 + 3^35*m) ↔ P (769980556988744 + 3^32*m) :=
    link hp 4268025833324626 31 14 hsrc (Or.inr (Or.inr (by norm_num))) d896 d897 (by norm_num) below
  have e4 : P (561315826044795014 + 3^38*m) ↔ P (20789475038696105 + 3^35*m) :=
    link hp 4210579778568274 50 2 hsrc (Or.inr (Or.inr (by norm_num))) d898 d899 (by norm_num) below
  have e5 : P (561315826044795014 + 3^38*m) ↔ P (256660185662923 + 3^31*m) :=
    link hp 4496356433461339 39 9 hsrc (Or.inr (Or.inl (by norm_num))) d900 d901 (by norm_num) below
  have L10 := lab_odd hp 21 (851 + 2048*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(851 + 2048*m)) ↔ P (3168644267444 + 3^27*m) := by
    rw [L10, show 2 + 3^22*(851 + 2048*m) = 26705281727261 + 2^11*3^22*m by ring]
    exact arm hp d902.1 d902.2 (by norm_num)
  have L20 := lab_odd hp 22 (851 + 2048*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(851 + 2048*m)) ↔ P (256660185662923 + 3^31*m) := by
    rw [L20, show 2 + 3^23*(851 + 2048*m) = 80115845181779 + 2^11*3^23*m by ring]
    exact arm hp d903.1 d903.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.symm.trans
    (e4.symm.trans
    (e5))))).trans L2.symm)

/-- The class `n = 1875 mod 2048` of height 44: 8 parents link the two labels. -/
theorem cls78 (i m : ℕ) (h : 272 + 432*i = 2^44*(1875 + 2048*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(1875 + 2048*m)) ↔ P (1 + 2^45*(1875 + 2048*m)) := by
  have hsrc : 272 + 432*i = 2^44*1875 + 2^55*m := by rw [h]; ring
  have e1 : P (20944329029813 + 3^28*m) ↔ P (188498961268312 + 3^30*m) :=
    link hp 2644790538240235 26 16 hsrc (Or.inr (Or.inl (by norm_num))) d904 d905 (by norm_num) below
  have e2 : P (188498961268312 + 3^30*m) ↔ P (2327147669981 + 3^26*m) :=
    link hp 6269133127680523 32 13 hsrc (Or.inr (Or.inl (by norm_num))) d906 d907 (by norm_num) below
  have e3 : P (2327147669981 + 3^26*m) ↔ P (20944329029801 + 3^28*m) :=
    link hp 2935341711358219 42 6 hsrc (Or.inr (Or.inl (by norm_num))) d908 d909 (by norm_num) below
  have e4 : P (62832987089432 + 3^29*m) ↔ P (20944329029801 + 3^28*m) :=
    link hp 40768634879956 39 4 hsrc (Or.inl (by norm_num)) d910 d911 (by norm_num) below
  have e5 : P (5089471954243994 + 3^33*m) ↔ P (62832987089432 + 3^29*m) :=
    link hp 9906778275840082 39 9 hsrc (Or.inr (Or.inr (by norm_num))) d912 d913 (by norm_num) below
  have e6 : P (15268415862731986 + 3^34*m) ↔ P (5089471954243994 + 3^33*m) :=
    link hp 9403699691520082 31 14 hsrc (Or.inr (Or.inr (by norm_num))) d914 d915 (by norm_num) below
  have e7 : P (412247228293763686 + 3^37*m) ↔ P (15268415862731986 + 3^34*m) :=
    link hp 9277129359360082 50 2 hsrc (Or.inr (Or.inr (by norm_num))) d916 d917 (by norm_num) below
  have e8 : P (412247228293763686 + 3^37*m) ↔ P (1696490651414690 + 3^32*m) :=
    link hp 9906778275840091 39 9 hsrc (Or.inr (Or.inl (by norm_num))) d918 d919 (by norm_num) below
  have L10 := lab_odd hp 21 (1875 + 2048*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(1875 + 2048*m)) ↔ P (20944329029813 + 3^28*m) := by
    rw [L10, show 2 + 3^22*(1875 + 2048*m) = 58839486766877 + 2^11*3^22*m by ring]
    exact arm hp d920.1 d920.2 (by norm_num)
  have L20 := lab_odd hp 22 (1875 + 2048*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(1875 + 2048*m)) ↔ P (1696490651414690 + 3^32*m) := by
    rw [L20, show 2 + 3^23*(1875 + 2048*m) = 176518460300627 + 2^11*3^23*m by ring]
    exact arm hp d921.1 d921.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.trans
    (e3.trans
    (e4.symm.trans
    (e5.symm.trans
    (e6.symm.trans
    (e7.symm.trans
    (e8)))))))).trans L2.symm)

/-- The class `n = 979 mod 2048` of height 44: 3 parents link the two labels. -/
theorem cls79 (i m : ℕ) (h : 272 + 432*i = 2^44*(979 + 2048*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(979 + 2048*m)) ↔ P (1 + 2^45*(979 + 2048*m)) := by
  have hsrc : 272 + 432*i = 2^44*979 + 2^55*m := by rw [h]; ring
  have e1 : P (15001004569 + 3^22*m) ↔ P (10935732330767 + 3^28*m) :=
    link hp 1532639752225012 42 6 hsrc (Or.inl (by norm_num)) d922 d923 (by norm_num) below
  have e2 : P (15001004569 + 3^22*m) ↔ P (2657382956376050 + 3^33*m) :=
    link hp 4843898476167412 50 2 hsrc (Or.inl (by norm_num)) d924 d925 (by norm_num) below
  have e3 : P (2657382956376050 + 3^33*m) ↔ P (32807196992297 + 3^29*m) :=
    link hp 1636661688533074 31 13 hsrc (Or.inr (Or.inr (by norm_num))) d926 d927 (by norm_num) below
  have L10 := lab_odd hp 21 (979 + 2048*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(979 + 2048*m)) ↔ P (10935732330767 + 3^28*m) := by
    rw [L10, show 2 + 3^22*(979 + 2048*m) = 30722057357213 + 2^11*3^22*m by ring]
    exact arm hp d928.1 d928.2 (by norm_num)
  have L20 := lab_odd hp 22 (979 + 2048*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(979 + 2048*m)) ↔ P (32807196992297 + 3^29*m) := by
    rw [L20, show 2 + 3^23*(979 + 2048*m) = 92166172071635 + 2^11*3^23*m by ring]
    exact arm hp d929.1 d929.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.trans
    (e3))).trans L2.symm)

/-- The class `n = 119 mod 2048` of height 44: 6 parents link the two labels. -/
theorem cls80 (i m : ℕ) (h : 272 + 432*i = 2^44*(119 + 2048*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(119 + 2048*m)) ↔ P (1 + 2^45*(119 + 2048*m)) := by
  have hsrc : 272 + 432*i = 2^44*119 + 2^55*m := by rw [h]; ring
  have e1 : P (1329266749094 + 3^28*m) ↔ P (35890202225504 + 3^31*m) :=
    link hp 2489564062315 12 21 hsrc (Or.inr (Or.inl (by norm_num))) d930 d931 (by norm_num) below
  have e2 : P (3987800247278 + 3^29*m) ↔ P (35890202225504 + 3^31*m) :=
    link hp 176835992223826 34 11 hsrc (Or.inr (Or.inr (by norm_num))) d932 d933 (by norm_num) below
  have e3 : P (323011820029403 + 3^33*m) ↔ P (3987800247278 + 3^29*m) :=
    link hp 566514133291099 23 19 hsrc (Or.inr (Or.inl (by norm_num))) d934 d935 (by norm_num) below
  have e4 : P (11963400741830 + 3^30*m) ↔ P (323011820029403 + 3^33*m) :=
    link hp 503568118480978 26 17 hsrc (Or.inr (Or.inr (by norm_num))) d936 d937 (by norm_num) below
  have e5 : P (969035460088220 + 3^34*m) ↔ P (11963400741830 + 3^30*m) :=
    link hp 496790277193810 45 5 hsrc (Or.inr (Or.inr (by norm_num))) d938 d939 (by norm_num) below
  have e6 : P (969035460088220 + 3^34*m) ↔ P (3987800247277 + 3^29*m) :=
    link hp 530507976671323 34 12 hsrc (Or.inr (Or.inl (by norm_num))) d940 d941 (by norm_num) below
  have L10 := lab_odd hp 21 (119 + 2048*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(119 + 2048*m)) ↔ P (1329266749094 + 3^28*m) := by
    rw [L10, show 2 + 3^22*(119 + 2048*m) = 3734346093473 + 2^11*3^22*m by ring]
    exact arm hp d942.1 d942.2 (by norm_num)
  have L20 := lab_odd hp 22 (119 + 2048*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(119 + 2048*m)) ↔ P (3987800247277 + 3^29*m) := by
    rw [L20, show 2 + 3^23*(119 + 2048*m) = 11203038280415 + 2^11*3^23*m by ring]
    exact arm hp d943.1 d943.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm.trans
    (e3.symm.trans
    (e4.symm.trans
    (e5.symm.trans
    (e6)))))).trans L2.symm)

/-- The class `n = 2003 mod 4096` of height 44: 9 parents link the two labels. -/
theorem cls81 (i m : ℕ) (h : 272 + 432*i = 2^44*(2003 + 4096*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(2003 + 4096*m)) ↔ P (1 + 2^45*(2003 + 4096*m)) := by
  have hsrc : 272 + 432*i = 2^44*2003 + 2^56*m := by rw [h]; ring
  have e1 : P (100683578512106 + 3^30*m) ↔ P (100683578512115 + 3^30*m) :=
    link hp 9407183116566619 43 7 hsrc (Or.inr (Or.inl (by norm_num))) d944 d945 (by norm_num) below
  have e2 : P (8155369859480588 + 3^34*m) ↔ P (100683578512106 + 3^30*m) :=
    link hp 9051301785143179 16 24 hsrc (Or.inr (Or.inl (by norm_num))) d946 d947 (by norm_num) below
  have e3 : P (2718456619826863 + 3^33*m) ↔ P (8155369859480588 + 3^34*m) :=
    link hp 8361940548059218 46 5 hsrc (Or.inr (Or.inr (by norm_num))) d948 d949 (by norm_num) below
  have e4 : P (2718456619826863 + 3^33*m) ↔ P (906152206608958 + 3^32*m) :=
    link hp 8929474598928475 35 12 hsrc (Or.inr (Or.inl (by norm_num))) d950 d951 (by norm_num) below
  have e5 : P (8155369859480612 + 3^34*m) ↔ P (906152206608958 + 3^32*m) :=
    link hp 7151645854927963 22 20 hsrc (Or.inr (Or.inl (by norm_num))) d952 d953 (by norm_num) below
  have e6 : P (8155369859480612 + 3^34*m) ↔ P (8155369859480606 + 3^34*m) :=
    link hp 6697105949196370 33 13 hsrc (Or.inr (Or.inr (by norm_num))) d954 d955 (by norm_num) below
  have e7 : P (302050735536320 + 3^31*m) ↔ P (8155369859480606 + 3^34*m) :=
    link hp 5091357254143051 12 26 hsrc (Or.inr (Or.inl (by norm_num))) d956 d957 (by norm_num) below
  have e8 : P (2718456619826861 + 3^33*m) ↔ P (302050735536320 + 3^31*m) :=
    link hp 9407183116566610 43 7 hsrc (Or.inr (Or.inr (by norm_num))) d958 d959 (by norm_num) below
  have e9 : P (2718456619826861 + 3^33*m) ↔ P (11187064279123 + 3^28*m) :=
    link hp 10045658923794523 32 14 hsrc (Or.inr (Or.inl (by norm_num))) d960 d961 (by norm_num) below
  have L10 := lab_odd hp 21 (2003 + 4096*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(2003 + 4096*m)) ↔ P (100683578512115 + 3^30*m) := by
    rw [L10, show 2 + 3^22*(2003 + 4096*m) = 62856262396829 + 2^12*3^22*m by ring]
    exact arm hp d962.1 d962.2 (by norm_num)
  have L20 := lab_odd hp 22 (2003 + 4096*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(2003 + 4096*m)) ↔ P (11187064279123 + 3^28*m) := by
    rw [L20, show 2 + 3^23*(2003 + 4096*m) = 188568787190483 + 2^12*3^23*m by ring]
    exact arm hp d963.1 d963.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.symm.trans
    (e4.trans
    (e5.symm.trans
    (e6.trans
    (e7.symm.trans
    (e8.symm.trans
    (e9))))))))).trans L2.symm)

/-- The class `n = 4051 mod 4096` of height 44: 2 parents link the two labels. -/
theorem cls82 (i m : ℕ) (h : 272 + 432*i = 2^44*(4051 + 4096*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(4051 + 4096*m)) ↔ P (1 + 2^45*(4051 + 4096*m)) := by
  have hsrc : 272 + 432*i = 2^44*4051 + 2^56*m := by rw [h]; ring
  have e1 : P (93108890974 + 3^23*m) ↔ P (67876381519813 + 3^29*m) :=
    link hp 6341903612117236 43 6 hsrc (Or.inl (by norm_num)) d964 d965 (by norm_num) below
  have e2 : P (93108890974 + 3^23*m) ↔ P (67876381519811 + 3^29*m) :=
    link hp 15032660413907188 49 3 hsrc (Or.inl (by norm_num)) d966 d967 (by norm_num) below
  have L10 := lab_odd hp 21 (4051 + 4096*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(4051 + 4096*m)) ↔ P (67876381519813 + 3^29*m) := by
    rw [L10, show 2 + 3^22*(4051 + 4096*m) = 127124672476061 + 2^12*3^22*m by ring]
    exact arm hp d968.1 d968.2 (by norm_num)
  have L20 := lab_odd hp 22 (4051 + 4096*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(4051 + 4096*m)) ↔ P (67876381519811 + 3^29*m) := by
    rw [L20, show 2 + 3^23*(4051 + 4096*m) = 381374017428179 + 2^12*3^23*m by ring]
    exact arm hp d969.1 d969.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2)).trans L2.symm)

/-- The class `n = 1943 mod 4096` of height 44: 5 parents link the two labels. -/
theorem cls83 (i m : ℕ) (h : 272 + 432*i = 2^44*(1943 + 4096*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(1943 + 4096*m)) ↔ P (1 + 2^45*(1943 + 4096*m)) := by
  have hsrc : 272 + 432*i = 2^44*1943 + 2^56*m := by rw [h]; ring
  have e1 : P (10851955014646 + 3^28*m) ↔ P (10851955014647 + 3^28*m) :=
    link hp 7699548075981355 38 10 hsrc (Or.inr (Or.inl (by norm_num))) d970 d971 (by norm_num) below
  have e2 : P (10851955014646 + 3^28*m) ↔ P (879008356186319 + 3^32*m) :=
    link hp 6585127072591060 14 25 hsrc (Or.inl (by norm_num)) d972 d973 (by norm_num) below
  have e3 : P (7911075205676864 + 3^34*m) ↔ P (879008356186319 + 3^32*m) :=
    link hp 9744740533665874 32 14 hsrc (Or.inr (Or.inr (by norm_num))) d974 d975 (by norm_num) below
  have e4 : P (1922391274979478185 + 3^39*m) ↔ P (7911075205676864 + 3^34*m) :=
    link hp 9613579917459538 51 2 hsrc (Or.inr (Or.inr (by norm_num))) d976 d977 (by norm_num) below
  have e5 : P (1922391274979478185 + 3^39*m) ↔ P (2637025068558977 + 3^33*m) :=
    link hp 10266064101310555 40 9 hsrc (Or.inr (Or.inl (by norm_num))) d978 d979 (by norm_num) below
  have L10 := lab_odd hp 21 (1943 + 4096*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(1943 + 4096*m)) ↔ P (10851955014647 + 3^28*m) := by
    rw [L10, show 2 + 3^22*(1943 + 4096*m) = 60973398820289 + 2^12*3^22*m by ring]
    exact arm hp d980.1 d980.2 (by norm_num)
  have L20 := lab_odd hp 22 (1943 + 4096*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(1943 + 4096*m)) ↔ P (2637025068558977 + 3^33*m) := by
    rw [L20, show 2 + 3^23*(1943 + 4096*m) = 182920196460863 + 2^12*3^23*m by ring]
    exact arm hp d981.1 d981.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.trans
    (e3.symm.trans
    (e4.symm.trans
    (e5))))).trans L2.symm)

/-- The class `n = 1143 mod 4096` of height 44: 7 parents link the two labels. -/
theorem cls84 (i m : ℕ) (h : 272 + 432*i = 2^44*(1143 + 4096*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(1143 + 4096*m)) ↔ P (1 + 2^45*(1143 + 4096*m)) := by
  have hsrc : 272 + 432*i = 2^44*1143 + 2^56*m := by rw [h]; ring
  have e1 : P (2127943829429 + 3^27*m) ↔ P (172363450183739 + 3^31*m) :=
    link hp 23912367422059 13 21 hsrc (Or.inr (Or.inl (by norm_num))) d982 d983 (by norm_num) below
  have e2 : P (172363450183735 + 3^31*m) ↔ P (172363450183739 + 3^31*m) :=
    link hp 2418396468166747 26 17 hsrc (Or.inr (Or.inl (by norm_num))) d984 d985 (by norm_num) below
  have e3 : P (172363450183735 + 3^31*m) ↔ P (517090350551206 + 3^32*m) :=
    link hp 2264689513857106 37 10 hsrc (Or.inr (Or.inr (by norm_num))) d986 d987 (by norm_num) below
  have e4 : P (1551271051653599 + 3^33*m) ↔ P (517090350551206 + 3^32*m) :=
    link hp 3397034270785627 36 11 hsrc (Or.inr (Or.inl (by norm_num))) d988 d989 (by norm_num) below
  have e5 : P (172363450183732 + 3^31*m) ↔ P (1551271051653599 + 3^33*m) :=
    link hp 4529379027714139 38 10 hsrc (Or.inr (Or.inl (by norm_num))) d990 d991 (by norm_num) below
  have e6 : P (1551271051653584 + 3^33*m) ↔ P (172363450183732 + 3^31*m) :=
    link hp 4771691485986898 46 5 hsrc (Or.inr (Or.inr (by norm_num))) d992 d993 (by norm_num) below
  have e7 : P (1551271051653584 + 3^33*m) ↔ P (57454483394578 + 3^30*m) :=
    link hp 5095551406178395 35 12 hsrc (Or.inr (Or.inl (by norm_num))) d994 d995 (by norm_num) below
  have L10 := lab_odd hp 21 (1143 + 4096*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(1143 + 4096*m)) ↔ P (2127943829429 + 3^27*m) := by
    rw [L10, show 2 + 3^22*(1143 + 4096*m) = 35868551133089 + 2^12*3^22*m by ring]
    exact arm hp d996.1 d996.2 (by norm_num)
  have L20 := lab_odd hp 22 (1143 + 4096*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(1143 + 4096*m)) ↔ P (57454483394578 + 3^30*m) := by
    rw [L20, show 2 + 3^23*(1143 + 4096*m) = 107605653399263 + 2^12*3^23*m by ring]
    exact arm hp d997.1 d997.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm.trans
    (e3.trans
    (e4.symm.trans
    (e5.symm.trans
    (e6.symm.trans
    (e7))))))).trans L2.symm)

/-- The class `n = 3191 mod 4096` of height 44: 6 parents link the two labels. -/
theorem cls85 (i m : ℕ) (h : 272 + 432*i = 2^44*(3191 + 4096*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(3191 + 4096*m)) ↔ P (1 + 2^45*(3191 + 4096*m)) := by
  have hsrc : 272 + 432*i = 2^44*3191 + 2^56*m := by rw [h]; ring
  have e1 : P (5940742571923 + 3^27*m) ↔ P (17822227715768 + 3^28*m) :=
    link hp 267031896566194 15 21 hsrc (Or.inr (Or.inr (by norm_num))) d998 d999 (by norm_num) below
  have e2 : P (5940742571927 + 3^27*m) ↔ P (5940742571923 + 3^27*m) :=
    link hp 14225638265190955 35 12 hsrc (Or.inr (Or.inl (by norm_num))) d1000 d1001 (by norm_num) below
  have e3 : P (4330801334931344 + 3^33*m) ↔ P (5940742571927 + 3^27*m) :=
    link hp 14986680641519707 43 7 hsrc (Or.inr (Or.inl (by norm_num))) d1002 d1003 (by norm_num) below
  have e4 : P (1443600444977117 + 3^32*m) ↔ P (4330801334931344 + 3^33*m) :=
    link hp 13503242572038226 27 17 hsrc (Or.inr (Or.inr (by norm_num))) d1004 d1005 (by norm_num) below
  have e5 : P (12992404004794037 + 3^34*m) ↔ P (1443600444977117 + 3^32*m) :=
    link hp 13321493903573074 46 5 hsrc (Or.inr (Or.inr (by norm_num))) d1006 d1007 (by norm_num) below
  have e6 : P (12992404004794037 + 3^34*m) ↔ P (481200148325708 + 3^31*m) :=
    link hp 14225638265192539 35 12 hsrc (Or.inr (Or.inl (by norm_num))) d1008 d1009 (by norm_num) below
  have L10 := lab_odd hp 21 (3191 + 4096*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(3191 + 4096*m)) ↔ P (17822227715768 + 3^28*m) := by
    rw [L10, show 2 + 3^22*(3191 + 4096*m) = 100136961212321 + 2^12*3^22*m by ring]
    exact arm hp d1010.1 d1010.2 (by norm_num)
  have L20 := lab_odd hp 22 (3191 + 4096*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(3191 + 4096*m)) ↔ P (481200148325708 + 3^31*m) := by
    rw [L20, show 2 + 3^23*(3191 + 4096*m) = 300410883636959 + 2^12*3^23*m by ring]
    exact arm hp d1011.1 d1011.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.symm.trans
    (e4.symm.trans
    (e5.symm.trans
    (e6)))))).trans L2.symm)

/-- The class `n = 919 mod 8192` of height 44: 4 parents link the two labels. -/
theorem cls86 (i m : ℕ) (h : 272 + 432*i = 2^44*(919 + 8192*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(919 + 8192*m)) ↔ P (1 + 2^45*(919 + 8192*m)) := by
  have hsrc : 272 + 432*i = 2^44*919 + 2^57*m := by rw [h]; ring
  have e1 : P (23097406054081 + 3^30*m) ↔ P (95051053721 + 3^25*m) :=
    link hp 3237094839288475 42 8 hsrc (Or.inr (Or.inl (by norm_num))) d1012 d1013 (by norm_num) below
  have e2 : P (5612669671140346 + 3^35*m) ↔ P (95051053721 + 3^25*m) :=
    link hp 4547030336667739 52 2 hsrc (Or.inr (Or.inl (by norm_num))) d1014 d1015 (by norm_num) below
  have e3 : P (5612669671140346 + 3^35*m) ↔ P (623629963460042 + 3^33*m) :=
    link hp 4609066675470427 33 14 hsrc (Or.inr (Or.inl (by norm_num))) d1016 d1017 (by norm_num) below
  have e4 : P (623629963460042 + 3^33*m) ↔ P (207876654486683 + 3^32*m) :=
    link hp 3456800006602843 31 15 hsrc (Or.inr (Or.inl (by norm_num))) d1018 d1019 (by norm_num) below
  have L10 := lab_odd hp 21 (919 + 8192*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(919 + 8192*m)) ↔ P (23097406054081 + 3^30*m) := by
    rw [L10, show 2 + 3^22*(919 + 8192*m) = 28839193780673 + 2^13*3^22*m by ring]
    exact arm hp d1020.1 d1020.2 (by norm_num)
  have L20 := lab_odd hp 22 (919 + 8192*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(919 + 8192*m)) ↔ P (207876654486683 + 3^32*m) := by
    rw [L20, show 2 + 3^23*(919 + 8192*m) = 86517581342015 + 2^13*3^23*m by ring]
    exact arm hp d1021.1 d1021.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm.trans
    (e3.trans
    (e4)))).trans L2.symm)

/-- The class `n = 5015 mod 8192` of height 44: 8 parents link the two labels. -/
theorem cls87 (i m : ℕ) (h : 272 + 432*i = 2^44*(5015 + 8192*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(5015 + 8192*m)) ↔ P (1 + 2^45*(5015 + 8192*m)) := by
  have hsrc : 272 + 432*i = 2^44*5015 + 2^57*m := by rw [h]; ring
  have e1 : P (378128916304217 + 3^31*m) ↔ P (172898452814 + 3^24*m) :=
    link hp 17664886418965147 42 8 hsrc (Or.inr (Or.inl (by norm_num))) d1022 d1023 (by norm_num) below
  have e2 : P (1134386748912602 + 3^32*m) ↔ P (172898452814 + 3^24*m) :=
    link hp 18609921494876251 50 3 hsrc (Or.inr (Or.inl (by norm_num))) d1024 d1025 (by norm_num) below
  have e3 : P (1134386748912602 + 3^32*m) ↔ P (10209480740213426 + 3^34*m) :=
    link hp 16767841405501531 34 13 hsrc (Or.inr (Or.inl (by norm_num))) d1026 d1027 (by norm_num) below
  have e4 : P (30628442220640226 + 3^35*m) ↔ P (10209480740213426 + 3^34*m) :=
    link hp 19872997221335131 39 10 hsrc (Or.inr (Or.inl (by norm_num))) d1028 d1029 (by norm_num) below
  have e5 : P (30628442220640226 + 3^35*m) ↔ P (10209480740213408 + 3^34*m) :=
    link hp 18609921494876242 50 3 hsrc (Or.inr (Or.inr (by norm_num))) d1030 d1031 (by norm_num) below
  have e6 : P (10209480740213410 + 3^34*m) ↔ P (10209480740213408 + 3^34*m) :=
    link hp 17905893141519442 23 20 hsrc (Or.inr (Or.inr (by norm_num))) d1032 d1033 (by norm_num) below
  have e7 : P (10209480740213411 + 3^34*m) ↔ P (10209480740213410 + 3^34*m) :=
    link hp 17664886418964562 42 8 hsrc (Or.inr (Or.inr (by norm_num))) d1034 d1035 (by norm_num) below
  have e8 : P (10209480740213411 + 3^34*m) ↔ P (378128916304201 + 3^31*m) :=
    link hp 18863821581189211 31 15 hsrc (Or.inr (Or.inl (by norm_num))) d1036 d1037 (by norm_num) below
  have L10 := lab_odd hp 21 (5015 + 8192*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(5015 + 8192*m)) ↔ P (378128916304217 + 3^31*m) := by
    rw [L10, show 2 + 3^22*(5015 + 8192*m) = 157376013939137 + 2^13*3^22*m by ring]
    exact arm hp d1038.1 d1038.2 (by norm_num)
  have L20 := lab_odd hp 22 (5015 + 8192*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(5015 + 8192*m)) ↔ P (378128916304201 + 3^31*m) := by
    rw [L20, show 2 + 3^23*(5015 + 8192*m) = 472128041817407 + 2^13*3^23*m by ring]
    exact arm hp d1039.1 d1039.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm.trans
    (e3.trans
    (e4.symm.trans
    (e5.trans
    (e6.symm.trans
    (e7.symm.trans
    (e8)))))))).trans L2.symm)

/-- The class `n = 2967 mod 8192` of height 44: 5 parents link the two labels. -/
theorem cls88 (i m : ℕ) (h : 272 + 432*i = 2^44*(2967 + 8192*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(2967 + 8192*m)) ↔ P (1 + 2^45*(2967 + 8192*m)) := by
  have hsrc : 272 + 432*i = 2^44*2967 + 2^57*m := by rw [h]; ring
  have e1 : P (223710567233213 + 3^31*m) ↔ P (24856729692581 + 3^29*m) :=
    link hp 14680129498249483 52 2 hsrc (Or.inr (Or.inl (by norm_num))) d1040 d1041 (by norm_num) below
  have e2 : P (2013395105098919 + 3^33*m) ↔ P (223710567233213 + 3^31*m) :=
    link hp 10055621216869579 15 25 hsrc (Or.inr (Or.inl (by norm_num))) d1042 d1043 (by norm_num) below
  have e3 : P (54361667837670779 + 3^36*m) ↔ P (2013395105098919 + 3^33*m) :=
    link hp 14880414391861330 33 14 hsrc (Or.inr (Or.inr (by norm_num))) d1044 d1045 (by norm_num) below
  have e4 : P (489255010539037042 + 3^38*m) ↔ P (54361667837670779 + 3^36*m) :=
    link hp 14680129498251346 52 2 hsrc (Or.inr (Or.inr (by norm_num))) d1046 d1047 (by norm_num) below
  have e5 : P (489255010539037042 + 3^38*m) ↔ P (671131701699643 + 3^32*m) :=
    link hp 15676485943689307 41 9 hsrc (Or.inr (Or.inl (by norm_num))) d1048 d1049 (by norm_num) below
  have L10 := lab_odd hp 21 (2967 + 8192*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(2967 + 8192*m)) ↔ P (24856729692581 + 3^29*m) := by
    rw [L10, show 2 + 3^22*(2967 + 8192*m) = 93107603859905 + 2^13*3^22*m by ring]
    exact arm hp d1050.1 d1050.2 (by norm_num)
  have L20 := lab_odd hp 22 (2967 + 8192*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(2967 + 8192*m)) ↔ P (671131701699643 + 3^32*m) := by
    rw [L20, show 2 + 3^23*(2967 + 8192*m) = 279322811579711 + 2^13*3^23*m by ring]
    exact arm hp d1051.1 d1051.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.symm.trans
    (e4.symm.trans
    (e5))))).trans L2.symm)

/-- The class `n = 3991 mod 8192` of height 44: 6 parents link the two labels. -/
theorem cls89 (i m : ℕ) (h : 272 + 432*i = 2^44*(3991 + 8192*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(3991 + 8192*m)) ↔ P (1 + 2^45*(3991 + 8192*m)) := by
  have hsrc : 272 + 432*i = 2^44*3991 + 2^57*m := by rw [h]; ring
  have e1 : P (100306580589575 + 3^30*m) ↔ P (11145175621064 + 3^28*m) :=
    link hp 83494539266347 14 21 hsrc (Or.inr (Or.inl (by norm_num))) d1052 d1053 (by norm_num) below
  have e2 : P (100306580589569 + 3^30*m) ↔ P (11145175621064 + 3^28*m) :=
    link hp 19746679079040715 52 2 hsrc (Or.inr (Or.inl (by norm_num))) d1054 d1055 (by norm_num) below
  have e3 : P (902759225306120 + 3^32*m) ↔ P (100306580589569 + 3^30*m) :=
    link hp 22518099281313883 30 16 hsrc (Or.inr (Or.inl (by norm_num))) d1056 d1057 (by norm_num) below
  have e4 : P (24374499083265223 + 3^35*m) ↔ P (902759225306120 + 3^32*m) :=
    link hp 20016088250056786 33 14 hsrc (Or.inr (Or.inr (by norm_num))) d1058 d1059 (by norm_num) below
  have e5 : P (658111475248161053 + 3^38*m) ↔ P (24374499083265223 + 3^35*m) :=
    link hp 19746679079043154 52 2 hsrc (Or.inr (Or.inr (by norm_num))) d1060 d1061 (by norm_num) below
  have e6 : P (658111475248161053 + 3^38*m) ↔ P (902759225306123 + 3^32*m) :=
    link hp 21086907786068059 41 9 hsrc (Or.inr (Or.inl (by norm_num))) d1062 d1063 (by norm_num) below
  have L10 := lab_odd hp 21 (3991 + 8192*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(3991 + 8192*m)) ↔ P (100306580589575 + 3^30*m) := by
    rw [L10, show 2 + 3^22*(3991 + 8192*m) = 125241808899521 + 2^13*3^22*m by ring]
    exact arm hp d1064.1 d1064.2 (by norm_num)
  have L20 := lab_odd hp 22 (3991 + 8192*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(3991 + 8192*m)) ↔ P (902759225306123 + 3^32*m) := by
    rw [L20, show 2 + 3^23*(3991 + 8192*m) = 375725426698559 + 2^13*3^23*m by ring]
    exact arm hp d1065.1 d1065.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm.trans
    (e3.symm.trans
    (e4.symm.trans
    (e5.symm.trans
    (e6)))))).trans L2.symm)

/-- The class `n = 8087 mod 8192` of height 44: 6 parents link the two labels. -/
theorem cls90 (i m : ℕ) (h : 272 + 432*i = 2^44*(8087 + 8192*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(8087 + 8192*m)) ↔ P (1 + 2^45*(8087 + 8192*m)) := by
  have hsrc : 272 + 432*i = 2^44*8087 + 2^57*m := by rw [h]; ring
  have e1 : P (67750715545633 + 3^29*m) ↔ P (7527857282848 + 3^27*m) :=
    link hp 169185752705323 14 21 hsrc (Or.inr (Or.inl (by norm_num))) d1066 d1067 (by norm_num) below
  have e2 : P (203252146636895 + 3^30*m) ↔ P (7527857282848 + 3^27*m) :=
    link hp 45014487077484235 49 4 hsrc (Or.inr (Or.inl (by norm_num))) d1068 d1069 (by norm_num) below
  have e3 : P (203252146636895 + 3^30*m) ↔ P (16463423877588371 + 3^34*m) :=
    link hp 41112137907393364 14 26 hsrc (Or.inl (by norm_num)) d1070 d1071 (by norm_num) below
  have e4 : P (49390271632765120 + 3^35*m) ↔ P (16463423877588371 + 3^34*m) :=
    link hp 28874368461708370 23 20 hsrc (Or.inr (Or.inr (by norm_num))) d1072 d1073 (by norm_num) below
  have e5 : P (16463423877588374 + 3^34*m) ↔ P (49390271632765120 + 3^35*m) :=
    link hp 28485730103722066 42 8 hsrc (Or.inr (Or.inr (by norm_num))) d1074 d1075 (by norm_num) below
  have e6 : P (16463423877588374 + 3^34*m) ↔ P (5487807959196131 + 3^33*m) :=
    link hp 30419087762128987 31 15 hsrc (Or.inr (Or.inl (by norm_num))) d1076 d1077 (by norm_num) below
  have L10 := lab_odd hp 21 (8087 + 8192*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(8087 + 8192*m)) ↔ P (67750715545633 + 3^29*m) := by
    rw [L10, show 2 + 3^22*(8087 + 8192*m) = 253778629057985 + 2^13*3^22*m by ring]
    exact arm hp d1078.1 d1078.2 (by norm_num)
  have L20 := lab_odd hp 22 (8087 + 8192*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(8087 + 8192*m)) ↔ P (5487807959196131 + 3^33*m) := by
    rw [L20, show 2 + 3^23*(8087 + 8192*m) = 761335887173951 + 2^13*3^23*m by ring]
    exact arm hp d1079.1 d1079.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm.trans
    (e3.trans
    (e4.symm.trans
    (e5.symm.trans
    (e6)))))).trans L2.symm)

/-- The class `n = 15255 mod 16384` of height 44: 6 parents link the two labels. -/
theorem cls91 (i m : ℕ) (h : 272 + 432*i = 2^44*(15255 + 16384*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(15255 + 16384*m)) ↔ P (1 + 2^45*(15255 + 16384*m)) := by
  have hsrc : 272 + 432*i = 2^44*15255 + 2^58*m := by rw [h]; ring
  have e1 : P (575110330829576 + 3^31*m) ↔ P (63901147869953 + 3^29*m) :=
    link hp 319145376223531 15 21 hsrc (Or.inr (Or.inl (by norm_num))) d1080 d1081 (by norm_num) below
  have e2 : P (63901147869953 + 3^29*m) ↔ P (63901147869962 + 3^29*m) :=
    link hp 84913565026219579 50 4 hsrc (Or.inr (Or.inl (by norm_num))) d1082 d1083 (by norm_num) below
  have e3 : P (5175992977466102 + 3^33*m) ↔ P (63901147869962 + 3^29*m) :=
    link hp 71645820490874971 45 7 hsrc (Or.inr (Or.inl (by norm_num))) d1084 d1085 (by norm_num) below
  have e4 : P (46583936797194910 + 3^35*m) ↔ P (5175992977466102 + 3^33*m) :=
    link hp 76508500690206802 34 14 hsrc (Or.inr (Or.inr (by norm_num))) d1086 d1087 (by norm_num) below
  have e5 : P (11319896641718363291 + 3^40*m) ↔ P (46583936797194910 + 3^35*m) :=
    link hp 75478724467753042 53 2 hsrc (Or.inr (Or.inr (by norm_num))) d1088 d1089 (by norm_num) below
  have e6 : P (11319896641718363291 + 3^40*m) ↔ P (5175992977466107 + 3^33*m) :=
    link hp 80601548052234331 42 9 hsrc (Or.inr (Or.inl (by norm_num))) d1090 d1091 (by norm_num) below
  have L10 := lab_odd hp 21 (15255 + 16384*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(15255 + 16384*m)) ↔ P (575110330829576 + 3^31*m) := by
    rw [L10, show 2 + 3^22*(15255 + 16384*m) = 478718064335297 + 2^14*3^22*m by ring]
    exact arm hp d1092.1 d1092.2 (by norm_num)
  have L20 := lab_odd hp 22 (15255 + 16384*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(15255 + 16384*m)) ↔ P (5175992977466107 + 3^33*m) := by
    rw [L20, show 2 + 3^23*(15255 + 16384*m) = 1436154193005887 + 2^14*3^23*m by ring]
    exact arm hp d1093.1 d1093.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.trans
    (e3.symm.trans
    (e4.symm.trans
    (e5.symm.trans
    (e6)))))).trans L2.symm)

/-- The class `n = 7063 mod 32768` of height 44: 6 parents link the two labels. -/
theorem cls92 (i m : ℕ) (h : 272 + 432*i = 2^44*(7063 + 32768*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(7063 + 32768*m)) ↔ P (1 + 2^45*(7063 + 32768*m)) := by
  have hsrc : 272 + 432*i = 2^44*7063 + 2^59*m := by rw [h]; ring
  have e1 : P (44378938781267 + 3^30*m) ↔ P (14792979593756 + 3^29*m) :=
    link hp 147762949345579 16 21 hsrc (Or.inr (Or.inl (by norm_num))) d1094 d1095 (by norm_num) below
  have e2 : P (133136816343797 + 3^31*m) ↔ P (14792979593756 + 3^29*m) :=
    link hp 34946327821416139 54 2 hsrc (Or.inr (Or.inl (by norm_num))) d1096 d1097 (by norm_num) below
  have e3 : P (399410449031390 + 3^32*m) ↔ P (133136816343797 + 3^31*m) :=
    link hp 39850998552723547 32 16 hsrc (Or.inr (Or.inl (by norm_num))) d1098 d1099 (by norm_num) below
  have e4 : P (32352246371542585 + 3^36*m) ↔ P (399410449031390 + 3^32*m) :=
    link hp 35423109824643154 35 14 hsrc (Or.inr (Or.inr (by norm_num))) d1100 d1101 (by norm_num) below
  have e5 : P (873510652031649815 + 3^39*m) ↔ P (32352246371542585 + 3^36*m) :=
    link hp 34946327821418578 54 2 hsrc (Or.inr (Or.inr (by norm_num))) d1102 d1103 (by norm_num) below
  have e6 : P (873510652031649815 + 3^39*m) ↔ P (10784082123847556 + 3^35*m) :=
    link hp 37318173313204315 43 9 hsrc (Or.inr (Or.inl (by norm_num))) d1104 d1105 (by norm_num) below
  have L10 := lab_odd hp 21 (7063 + 32768*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(7063 + 32768*m)) ↔ P (44378938781267 + 3^30*m) := by
    rw [L10, show 2 + 3^22*(7063 + 32768*m) = 221644424018369 + 2^15*3^22*m by ring]
    exact arm hp d1106.1 d1106.2 (by norm_num)
  have L20 := lab_odd hp 22 (7063 + 32768*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(7063 + 32768*m)) ↔ P (10784082123847556 + 3^35*m) := by
    rw [L20, show 2 + 3^23*(7063 + 32768*m) = 664933272055103 + 2^15*3^23*m by ring]
    exact arm hp d1107.1 d1107.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm.trans
    (e3.symm.trans
    (e4.symm.trans
    (e5.symm.trans
    (e6)))))).trans L2.symm)

/-- The class `n = 23447 mod 32768` of height 44: 6 parents link the two labels. -/
theorem cls93 (i m : ℕ) (h : 272 + 432*i = 2^44*(23447 + 32768*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(23447 + 32768*m)) ↔ P (1 + 2^45*(23447 + 32768*m)) := by
  have hsrc : 272 + 432*i = 2^44*23447 + 2^59*m := by rw [h]; ring
  have e1 : P (1818821047267 + 3^26*m) ↔ P (441973514485775 + 3^31*m) :=
    link hp 23545334548871380 20 22 hsrc (Or.inl (by norm_num)) d1108 d1109 (by norm_num) below
  have e2 : P (1325920543457311 + 3^32*m) ↔ P (1818821047267 + 3^26*m) :=
    link hp 87008340835565659 52 3 hsrc (Or.inr (Or.inl (by norm_num))) d1110 d1111 (by norm_num) below
  have e3 : P (1325920543457311 + 3^32*m) ↔ P (3977761630371932 + 3^33*m) :=
    link hp 105954005469920203 19 24 hsrc (Or.inr (Or.inl (by norm_num))) d1112 d1113 (by norm_num) below
  have e4 : P (322198692060126437 + 3^37*m) ↔ P (3977761630371932 + 3^33*m) :=
    link hp 117593891555770450 35 14 hsrc (Or.inr (Or.inr (by norm_num))) d1114 d1115 (by norm_num) below
  have e5 : P (8699364685623413846 + 3^40*m) ↔ P (322198692060126437 + 3^37*m) :=
    link hp 116011121114087506 54 2 hsrc (Or.inr (Or.inr (by norm_num))) d1116 d1117 (by norm_num) below
  have e6 : P (8699364685623413846 + 3^40*m) ↔ P (11933284891115803 + 3^34*m) :=
    link hp 123884922791264347 43 9 hsrc (Or.inr (Or.inl (by norm_num))) d1118 d1119 (by norm_num) below
  have L10 := lab_odd hp 21 (23447 + 32768*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(23447 + 32768*m)) ↔ P (441973514485775 + 3^31*m) := by
    rw [L10, show 2 + 3^22*(23447 + 32768*m) = 735791704652225 + 2^15*3^22*m by ring]
    exact arm hp d1120.1 d1120.2 (by norm_num)
  have L20 := lab_odd hp 22 (23447 + 32768*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(23447 + 32768*m)) ↔ P (11933284891115803 + 3^34*m) := by
    rw [L20, show 2 + 3^23*(23447 + 32768*m) = 2207375113956671 + 2^15*3^23*m by ring]
    exact arm hp d1121.1 d1121.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.trans
    (e4.symm.trans
    (e5.symm.trans
    (e6)))))).trans L2.symm)

end CollatzConjecture.ThreeSplit303A44p3
