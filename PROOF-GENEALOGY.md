# TASA — metodika důkazové geneze

## Zásada
Certifikát W nebo K je ověřitelný výrok o konstrukci, nikoli automaticky nový nezávislý matematický výsledek. Každý certifikát musí mít dohledatelný nosič, hypotézy, operace a cestu od dříve dokázaných vztahů. Nepřidáváme deklarace pouze kvůli počtu.

## Závazná samostatnost svědků a meta-vrstva

Každý svědek W0–W16 musí být ověřitelný sám o sobě: jeho tvrzení, konkrétní nosič, hypotézy, konstrukce a falsifikátor musí být úplné. Žádný závěr jiného svědka nesmí fungovat jako nutná externí hypotéza jeho vlastního certifikátu. Sdílené definice, obecné matematické zákony a knihovní lemma jsou přípustné. Samostatnost zde znamená samostatnou důkazovou cestu, nikoli automaticky logickou nezávislost výroků v axiomatickém smyslu.

Rozlišujeme tři vrstvy:
1. Samostatné certifikáty W a K.
2. Propojovací věty `Meta_Wi_Wj_...`, které výslovně porovnávají, transportují nebo odvozují vztahy mezi již samostatně ověřitelnými konstrukcemi.
3. Budoucí meta-věta TASA: přesně formulované globální tvrzení s doloženým rozsahem a důkazem, nikoli pouze součet úspěšných testů.

Meta-vrstva je jednosměrně závislá na samostatných certifikátech; certifikáty nesmějí záviset na meta-vrstvě. Přímá a propojovací důkazová cesta mohou sdílet obecný kořen, ale nepočítají se jako dva nezávislé objevy. Kategorie M označuje propojovací certifikát. Před optimalizací existujících W0–W9 se provede audit jejich důkazových závislostí; dosud nebyla potvrzena samostatná kompilace všech bloků po fyzickém oddělení.

První realizace: `W10_Pell_certificate` kontroluje konkrétní nilpotenci lokálně; `Meta_W4_W10_nilpotence` využívá `W4_nilpotent_cube` a obecný `W10_ad_fifth`. Úspěšná kompilace tohoto rozšíření zatím není potvrzena. Sdílený generátor W4_N není novým předpokladem, nýbrž explicitní definicí.

## Kategorie evidence
- **R — kořen:** definice nebo obecná strukturální věta, která zavádí skutečně potřebnou vazbu.
- **D — dedukce:** důsledek dřívější věty, specializace, transport, ekvivalence.
- **C — certifikát:** přesná instance nebo konečný rozhodnutelný svědek.
- **H — pomocný krok:** lokální identita, přeindexování, technická lemma.
- **O — otevřeno:** výrok knihy, jehož formální spojení zatím chybí.

Kategorie se týkají role v tomto projektu, nikoli historické priority ve světové matematice. Počet deklarací není počet objevů. Samostatně evidujeme počet ověřených kořenových vztahů až po auditu jejich závislostí, pokrytí certifikátů, pomocné deklarace a stav CI. Nevydáváme odhad za dokončený audit.

## Pravidla implementace
1. Nejprve vyhledat existující deklaraci TASA a její hypotézy, následně relevantní knihovní věty.
2. Pokud stačí specializace, použít existující důkaz (`exact`, `rw`, `simpa`, `calc`). Lokální následky lze ověřit pomocí `have` nebo anonymního `example`.
3. Pojmenovat obecný důsledek pouze pokud tvoří stabilní rozhraní pro další důkazy nebo samostatně auditovaný požadavek knihy. Zachovat stávající veřejná jména, dokud není ověřeno, že odstranění neporuší návaznosti.
4. Výpočet konečného svědka je legitimní certifikát, nikoli náhrada obecné věty. Výslovně odlišovat model od vnější interpretace (např. W8 lokální celočíselný model binary64).
5. Pro každou změnu požadovat úspěšný přísný CI, kontrolu závislostí a žádné nedokončené důkazy ani nové nepodložené předpoklady. Standardní knihovní axiomy vykazovat podle skutečného výstupu Lean.
6. Při neúspěchu uvést poslední zelený commit, neprohlašovat celý aktuální soubor za ověřený.
7. Nové větve nepřidávat jen kvůli rozšiřování počtu položek; nejprve uzavřít aktuální chyby.

## První mapa závislostí (výběr, nikoliv úplná klasifikace všech deklarací)
| Blok | Kořen / existující konstrukce | Dedukce a certifikát | Stav doplnění |
|---|---|---|---|
| W0 | Cyklický posun, centrální diference | Jádro, parita, dimenze gcd(2,m) | Kontrola dalších fázových vazeb knihy |
| W1 | Nodal polynomial, hodnotový a derivační registr | Jádra, interpolace, Hermite | Audit pokrytí celé kapitoly |
| W2 | Projekce součinu, plný Laurentův nosič | Asociátor, konečný svědek, cyklický kvocient | Audit pokrytí |
| W3 | Prefixy a Gramova forma | Historie, inkrementy, teleskopování | Audit přesného vlákna |
| W4 | W4_commutator, W4_nilpotent_cube, W4_square_nonzero, W4_jordan_conjugacy | W4_trace_value z W4_trace; W4_det z W4_charpoly; W4_family_add a W4_family_injective dávají věrnou aditivní parametrizaci | Rank a minpoly dosud explicitně nepřipojeny k formálnímu důkazu |
| W5 | W5_coordinates_mul | W5_commutator_coordinates → W5_double_commutator; skalární CCR samostatně ze stopy | Audit rozsahu generované algebry |
| W6 | W6_energy, W6_residual | W6_energy_zero_iff → W6_kernel_constant; W6_distinct → W6_no_incidence_reconstruction | Opačná inkluze jádra, dimenze, rank, charpoly a obecný řez otevřeny |
| W7 | W7_leibniz_residual, periodický posun, lokální kubická identita | W7_advection_identity, W7_conservative_identity → W7_drift_identity → W7_neutral; W7_test_S → W7_neutral_unique | Globální identita a svědek ověřeny v CI 51 |
| W8 | W8_roundLocal, W8_round, W8_add | W8_left a W8_right → W8_associator → neasociativita (přímý protipříklad) | Lokální model, nikoli celý IEEE standard |
| W9 | Gramův operátor W3 | W9_exact_levels → W9_level_count; histogram, meze | Orbity D3 a stavový polynom otevřeny |

Šipky v mapě označují matematickou návaznost; u každé další úpravy rozlišit skutečnou závislost důkazového termu od zamýšlené dedukce. Mapa je počáteční, ne úplný strojově extrahovaný graf.

## Ověřené meta-vazby — CI 59

- M01 W0–W7: `Meta_W0_W7_operator`, `Meta_W0_W7_kernel` — normalizace centrální diference a přenos jádra.
- M02 W3–W9: `Meta_W3_W9_history_max` — různé historie a společná maximální energie.
- M03 W4–W10: `Meta_W4_W10_nilpotence` — přenos indexu nilpotence na vnitřní derivaci.
- M04 W5–W10: `Meta_W5_W10_inner` — nenulový komutátor jako instance vnitřní derivace.

Tyto čtyři vazby (pět deklarací) prošly společným CI 59. Ranková filtrace W10 a další konjugační vazba dosud čekají na CI 60; nejsou počítány mezi ověřené. Úplná samostatnost všech certifikátů nebyla dosud auditována.

## Referenční verifikace
CI 59, commit 7243b207fbb87ad9bfcd74c55fd92891215f1b77: success, 279 deklarací theorem, včetně pěti meta-deklarací.

CI 54, commit 1685778c9491198042b1ac95a1c985b42b726064: success, 269 deklarací theorem. Poslední stabilní základ před W10.

CI 51, commit 08fdc9060cc1fb3ecbba66e6fc41e0d06d772d51: success, 267 deklarací theorem. Tento počet zahrnuje kořeny, dedukce, certifikáty a pomocné věty. Pokrytí všech tvrzení knihy není automatickým důsledkem zeleného CI. Následující změny vyžadují nový zelený běh.

## Kritérium ukončení
Pro každé tvrzení knihy existuje přesná formální formulace či kontrolovaná specializace, cesta od kořenů a úspěšná verifikace; otevřené interpretační vazby se nezaměňují za matematické důkazy.
