# UDG–Hodge 1.0 — auditní přenos
**Autor nativní konstrukce: Marek Ligocký.** Samostatná srovnávací a auditní vrstva. Původní UDG Kernel 7.4 je v adresáři beze změny. Datum 21. 12. 2026.

## Čtyři uzavřené etapy
1. [x] Reprodukce existujícího kernelu 7.4, V7.0 a dnešního předchozího Hodgeova testu.
2. [x] Nezávislé určení racionální Hodgeovy struktury a výpočet skutečných tříd algebraických cyklů pro níže uvedenou rodinu.
3. [x] Přesné průsečíkové matice, jejich inverze, kompenzace hladkých forem a test záměrného porušení přenosu. Obecný matematický důkaz pro celou rodinu, nikoliv jen testované rozměry.
4. [ ] Překlad nové formální srovnávací vrstvy v Lean 4.19.0 na této oddělené větvi. Nové deklarace zahrnují obecný lineární přenos i rekonstrukci jádra pro kompatibilní dvojici period. Geometrická identifikace a důkaz oddílu 3 jsou samostatnou srovnávací vrstvou.

## 1. Reprodukce a rozsah
- Původní UDG 7.4: 30 jednotkových testů OK.
- UDG V7.0 z dnešního archivu: 9 testů V6 OK, obousměrná rekonstrukce a 256 konfigurací 2×2×2 bez chyb. V7.0 pracuje s buňkami; jeho vratnost neztotožňujeme s kohomologií.
- Dnešní předchozí Geneze_Hodge_testy.zip: 1001 stavů, 998 recurenčních ověření, 48 matic Lefschetzovy inverze, 22916 položek. Zachováno jako regresní základ.
- Nový výpočet používá pouze standardní Python a volá původní Kernel.PHASE. Nezaměňuje numerické vykreslení či rastr za algebraickou varietu. Všechny matice používají přesné zlomky.

## 2. Vstupy nové vrstvy
Nechť X = E_1 × ... × E_m, kde E_j = C/(Z + tau_j Z) a tau_j je buď i*r_j*sqrt(d_j), d_j kladné čtvercově prosté celé, nebo i*r_j*pi; r_j kladné racionální. Symbol pi v kódu znamená společné transcendentní číslo pi, nikoli aproximaci. Přípustné jsou různé škály a různé imaginárně kvadratické rodiny. E_j jsou projektivní eliptické křivky.

Při zápisu a_j = dx_j, b_j = dy_j jsou tyto jednoformy bází racionální kohomologie toru. Kohomologie součinu je jejich vnější algebra; integrace vrcholu a_1 b_1 ... a_m b_m je 1. Hodgeův typ je určen komplexní strukturou, nikoliv seznamem dodaných cyklů. Standardní srovnávací fakta: [komplexní tory a eliptické křivky, MIT 18.783](https://math.mit.edu/classes/18.783/2022/LectureNotes16.pdf), [Deligne, formulace Hodgeovy domněnky](https://www.claymath.org/wp-content/uploads/2022/06/hodge.pdf). Pro kohomologii reálného toru lze použít Künnethovu větu; konstantní formy dávají všechny harmonické reprezentanty u ploché metriky.

### Nezávislý odečet
Pro tau=i*t působí J* na a,b jako a→−t b, b→a/t. Prodloužením na vnější algebru jako derivace má na typu (p,q) vlastní hodnotu i(p−q). Hodgeovy třídy v sudém stupni jsou přesně racionální jádro této derivace. Pro d různé čtvercově prosté jsou sqrt(d) lineárně nezávislé nad Q (charaktery multikvadratického rozšíření). Čísla pi a 1/pi jsou spolu s těmito odmocninami nad Q lineárně nezávislá: vynásobení pi by jinak dalo netriviální algebraickou rovnici pro pi nad algebraickými čísly, nebo vztah mezi odmocninami. Kód proto počítá jedno racionální jádro soustavy všech těchto nezávislých kanálů, nikoli odhad podle počtu cyklů.

### Algebraické generátory odvozené z registru
Z původního kernelu voláme PHASE pro v_0=(1,0), v_1=(1,1), v_2=(3,2). Pro každý faktor máme třídu bodu a_j b_j. Pro dvojici ve stejné periodové rodině volíme skutečný holomorfní homomorfismus lambda:E_i→E_j násobením komplexním číslem, nikoli libovolnou matici GL(2,Z).
- Reálná větev lambda=m: zvol m kladné celé tak, že n=m*r_i/r_j je celé. Matice obrazu period je diag(m,n).
- Imaginární větev pro stejné d: lambda=c*tau_j, c kladné celé s c*r_i*r_j*d celým. Matice je [[0,−c*r_i*r_j*d],[c,0]]. Toto je geometricky přizpůsobené J, nikoli slepá aplikace pevného pravotočivého operátoru na každou mřížku.
- Mezi různými rodinami párové homomorfismy nepotřebujeme.
Pro nativní (p,q) tvoříme algebraický cyklus jako celé nulové vlákno [q]lambda(z_i)−[p]z_j. Jeho třída je zpětný obraz třídy bodu, tedy vnější součin dvou jednoforem odvozených z konkrétní celočíselné periodové matice. Vlákno nemusí být souvislé, ale obsahuje všechny složky. Interpretace jako algebraický cyklus plyne z holomorfnosti homomorfismu projektivních eliptických křivek. Vyšší stupně dostáváme součiny dělitelových tříd, které jsou třídami algebraických cyklů s racionálními koeficienty. Nejsou tvrzením o efektivních jednotlivých cyklech.

## 3. Obecná věta pro tuto rodinu (bez omezení m)
**Věta.** Pro libovolný konečný součin výše popsaných eliptických křivek generují třídy bodů a vláken z bodu 2 celý racionální Hodgeův okruh. Stačí první nativní netriviální stav (1,1); další stav (3,2) poskytuje nezávislou regresní kontrolu. Není zapotřebí zvyšovat počet ticích do nekonečna.

**Důkaz.** Pište A_i=a_i, B_i=r_i b_i. Derivace v těchto bázích působí ve stejné rodině jednotně: A_i→−t B_i, B_i→A_i/t, kde t=sqrt(d) nebo pi. Podle nezávislosti koeficientů z bodu 2 se racionální invarianty rozloží na tensorový součin invariantů jednotlivých rodin. Přesněji každý operátor působí na jednom tensorovém faktoru a identicky na ostatních; jeho jádro je tensorovým součinem vlastního jádra s ostatními faktory. To platí i po zohlednění stupně a průniku jader.

**Kvadratická rodina s m_d faktory.** Nad tělesem rozkladu se komplexní struktura na H^1 rozpadá na dva vlastní prostory stejné dimenze m_d, s opačnými nenulovými vlastními hodnotami. Vnější monom je invariantní právě tehdy, když bere stejný počet prvků z obou prostorů. Každý takový monom je součinem dvojic z opačných prostorů. Proto invarianty generuje jejich stupeň dva a dimenze ve stupni 2k je binom(m_d,k)^2. V racionálních souřadnicích dává každý faktor jeden osový směr; pro každou dvojici reálné vlákno po odečtu os dává nenulový člen v rozpětí A_i B_j, B_i A_j, a imaginární vlákno dává nenulový člen v rozpětí A_i A_j, B_i B_j. Tyto dva smíšené členy jsou nezávislé a mají navzájem různé podpory, stejně jako členy jiných dvojic. Celkem m_d+2*binom(m_d,2)=m_d^2 nezávislých algebraických tříd ve stupni dva. To je nezávisle zjištěná dimenze; rovnost po rozšíření skalárů implikuje rovnost již nad Q ve všech stupních.

**Transcendentní rodina s m_0 faktory.** Racionální invariant musí být současně v jádrech operátorů R a L, kde R nahrazuje B→A, L nahrazuje A→B na každém faktoru (celkové znaménko kanálu nehraje roli). Na H^* komutátor [R,L]=H počítá počet A minus počet B. Rozložme monomy podle faktorů obsazených nulou, jednou nebo dvěma jednoformami. Dvojitě obsazené faktory jsou invariantní osy; na 2s jednou obsazených faktorech máme tensor standardních dvojrozměrných reprezentací. L je adjungovaný k R vzhledem k ortonormální slovní bázi. Na váze 2 platí ||Lz||²−||Rz||²=2||z||², tedy L je injektivní a R z váhy 0 na váhu 2 surjektivní. Na váze 0 z Rz=0 plyne Lz=0. Dimenze společného jádra na 2s faktorech je tedy binom(2s,s)−binom(2s,s−1), Catalanovo číslo. Nenulové váhy nemají společné jádro.

Tolik existuje neprotínajících se perfektních párování 2s lineárně uspořádaných indexů, ekvivalentně Dyckových slov délky 2s (reflexní princip). Každé takové párování dává invariantní součin párových členů A_i B_j−B_i A_j; při převodu z tensoru do vnější algebry mohou vzniknout pouze celková znaménka jednotlivých součinů. V lexikografickém pořadí A před B má každý z těchto tensorů vedoucí slovo s A na levých koncích párů a B na pravých. U neprotínajících se párování tato slova jednoznačně určují párování (zásobníkové párování závorek), takže jsou lineárně nezávislá. Počet se rovná dimenzi jádra, tedy je to báze. Všechny párové členy jsou racionální násobky smíšeného členu reálného vlákna po odečtu os; všechny osy jsou algebraické. Proto jsou všechny invarianty algebraické.

Alternativně celkovou dimenzi invariantů ve stupni 2k transcendentní rodiny dává počet monomů váhy nula minus počet monomů váhy 2, tj. binom(m_0,k)^2−binom(m_0,k−1)binom(m_0,k+1). Mimo rozsah je binom rovno nule. Stejná adjungovanost a komutátor platí v celé vnější algebře. Tento vzorec se v kódu kontroluje proti nezávisle vypočtenému jádru.

**Závěr.** Součiny algebraických generátorů všech rodin generují celý racionální Hodgeův prostor. Pro každou konečnou kombinaci faktorů a každou kodimenzi tedy vzniká požadovaná rovnost. Dimenzionální polynom je součin polynomů jednotlivých rodin. Důkaz používá nativní generátor, přizpůsobení period, přesné konečné operace a standardní srovnávací fakta o komplexních torech. Netvrdíme historickou prioritu klasického výsledku o součinech eliptických křivek.

## 4. Determinantový certifikát a hladká kompenzace
Pro získané cykly Z_i kodimenze k a W_j komplementární kodimenze je B_ij=integrál [Z_i][W_j]. Párování Hodgeových tříd je perfektní také přímo v tomto modelu: vnější párování invariantního podprostoru s jeho komplementárním stupněm je perfektní — pro CM váhu nula je duální váha nula; u generické rodiny lze použít invariantní přímý doplněk z adjungovanosti R,L, nebo invariantní Hodgeův operátor ploché metriky po rozšíření skalárů. Obecně jde o Poincarého dualitu a Hodge–Riemannovy relace. Kód kontroluje každou konkrétní matici nezávisle přesnou racionální inverzí.

Je-li b_j=integrál alpha[W_j], koeficienty c_i=sum_j b_j(B^{-1})_{ji}. Obraz korespondence sum_{j,i}(B^{-1})_{ji} W_j × Z_i je tedy identita na Hodgeově prostoru a současně leží v rozpětí vypočtených cyklů. Algebraičnost každé součinové korespondence je zachována.

Srovnávací hladká vrstva: pro každý kladný stupeň a vnější monom dx_I v reálných souřadnicích toru volíme j=min I a
  eta_I = sin(2*pi*x_j)/(2*pi) dx_(I\{j}).
Pak d eta_I = cos(2*pi*x_j) dx_I. Tedy při reprezentaci F(alpha)=alpha+sum r_I d eta_I a A(alpha)=harmonická forma algebraicky syntetizované třídy vzniká
  F(alpha)−A(alpha) = (alpha−A(alpha)) + d(sum r_I eta_I).
První člen je auditován nezávislým determinantovým certifikátem, druhý je přesná exaktní kompenzace. Pro úspěšný certifikát první člen mizí. Pokud nemizí, kód jej nikdy neodečte jako exaktní. U stupně nula se exaktní změna nepřidává.

Dále jsou vyhodnoceny šestitikové historie v každém kladném stupni. Matice T je odvozena z prvních tří skutečných kernelových stavů; v souřadnicích algebraické báze se použije blokově (v liché dimenzi jednotka). Její působení na kohomologii je realizováno algebraickými součinovými korespondencemi přes duální průsečíkovou bázi. Hladký lift akumuluje explicitní exaktní příspěvek. Jádro odečtu je zachováno, tedy [Meta_history_exact](https://github.com/ligocky82-wq/TASA-matematika/blob/d35611fbb62a85cb0a04f49052e8b83b9fefb7b8/TASA/MetaHistory.lean#L59-L69) zajišťuje přesnost pro všechny délky historie. Hladký model v kódu je konečný podprostor konkrétních forem a kompenzace je symbolická, nikoli numerická aproximace trigonometrie ani obecný řešič PDE.

Negativní kontroly: pevný čtvercový J na nerovných periodách i a 2i neprojde Hodgeovým odečtem. Při odstranění imaginární větve zůstane skutečný chybějící Hodgeův směr. Přesná kompenzace exaktní části jej neskrývá. Přizpůsobená větev jej doplňuje.

## 5. Reprodukce
Ve složce tohoto souboru spusťte Python 3.10+ standardní knihovna, bez -O:
```sh
python udg_hodge.py
python verify_certificate.py
(cd UDG-Kernel-7.4 && python -m unittest discover -v)
```
Samostatný verifier znovu načte JSON, z původního kernelu regeneruje všechny deklarované dělitele a jejich součiny, znovu určí Hodgeovo jádro bez použití seznamu cyklů, nezávisle přepočte průsečíkové matice, ověří jejich inverze a rekonstruuje každou Hodgeovu bazickou třídu. Certifikáty v evidence/certificates.json obsahují jména operací, vnější souřadnice, párovací matice, inverze a cílové báze.

### Výsledky
7 případů, 30 kodimenzí, 3755 součinů kandidátních tříd, 234 rekonstruovaných Hodgeových bazických vektorů, 227 netriviálních exaktních hladkých kompenzací, 138 tiků auditovaných historií. Nezávislý verifier zkontroloval 5786 položek maticové identity a všech 234 vektorů. Největší případ X s pěti faktory má dimenze Hodgeových tříd (1,13,46,46,13,1); s pouhou reálnou větví (1,9,25,25,9,1). Všechny výsledky jsou přesné.

## 6. Lean a konečná hranice
lean/HodgeTransfer.lean obsahuje čtyři připravené obecné deklarace, včetně přímého volání TASA.Meta_history_exact a důkazu, že průsečíkový certifikát implikuje surjektivitu syntézy. Vložení do nového souboru vedle existujícího Lean korpusu ve zmražené revizi d35611f a příkaz lake env lean -DwarningAsError=true HodgeTransfer.lean jsou navrženou samostatnou kontrolou. Zde nebyly spuštěny; neprohlašujeme je za potvrzené Leanem.

Pro úplné Delignovo zadání by geometrický vstup musel zahrnout všechny hladké projektivní variety, nikoli jen popsané produkty eliptických křivek a již doložené produkty kuželoseček. Tato nová věta dokládá, že nativní konstrukce s adaptovaným periodovým přenosem a přesnou kompenzací umí algebraickou realizaci celé další rodiny, aniž bychom předpokládali rozměr algebraické báze. Pro obecnou varietu dosud není v kernelu implementován výpočet nezávislé Hodgeovy struktury z rovnic a pravidlo, které zaručí úplnost generovaných algebraických cyklů. Certifikát nezaměňuje tuto podmínku s pouhou invertibilitou souřadnic, ani identitu algebraické diagonály s faktorizací přes algebraické cykly. Nativní Geneze zůstala nedotčena.

## Dodatek: formální periodový model
TASA/AppendixHodge/Period.lean formalizuje šest souřadnic vnějšího stupně dva, kompatibilitu reálného a imaginárního vlákna, úplnou rekonstrukci jádra pro libovolné racionální kompatibilní parametry s nenulovými jmenovateli, nenulový defekt nepřizpůsobené větve a oboustrannou inverzi konkrétní průsečíkové matice pro i a 2i. TASA/AppendixHodge/Transfer.lean obsahuje obecné věty navazující na Meta_history_exact. Sestavení se provádí standardním CI po přidání importu do TASA.lean na této větvi.
