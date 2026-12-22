# UDG–Hodge 1.0 — auditní přenos
**Autor nativní konstrukce: Marek Ligocký.** Samostatná srovnávací a auditní vrstva. Původní UDG Kernel 7.4 je v adresáři beze změny. Datum 21. 12. 2026.

## Čtyři uzavřené etapy
1. [x] Reprodukce existujícího kernelu 7.4, V7.0 a dnešního předchozího Hodgeova testu.
2. [x] Nezávislé určení racionální Hodgeovy struktury a výpočet skutečných tříd algebraických cyklů pro níže uvedenou rodinu.
3. [x] Přesné průsečíkové matice, jejich inverze, kompenzace hladkých forem a test záměrného porušení přenosu. Obecný matematický důkaz pro celou rodinu, nikoliv jen testované rozměry.
4. [x] Překlad nové formální srovnávací vrstvy v Lean 4.19.0 na této oddělené větvi. Nové deklarace zahrnují obecný lineární přenos i rekonstrukci jádra pro kompatibilní dvojici period. Geometrická identifikace a důkaz oddílu 3 jsou samostatnou srovnávací vrstvou.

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
- Orientovaná diagonální větev pro stejné d: lambda=c*tau_j, c kladné celé s c*r_i*r_j*d celým. Matice je [[0,−c*r_i*r_j*d],[c,0]]. Toto je geometricky přizpůsobené J, nikoli slepá aplikace pevného pravotočivého operátoru na každou mřížku.
- Mezi různými rodinami párové homomorfismy nepotřebujeme.
Pro nativní (p,q) tvoříme algebraický cyklus jako celé nulové vlákno [q]lambda(z_i)−[p]z_j. Jeho třída je zpětný obraz třídy bodu, tedy vnější součin dvou jednoforem odvozených z konkrétní celočíselné periodové matice. Vlákno nemusí být souvislé, ale obsahuje všechny složky. Interpretace jako algebraický cyklus plyne z holomorfnosti homomorfismu projektivních eliptických křivek. Vyšší stupně dostáváme součiny dělitelových tříd, které jsou třídami algebraických cyklů s racionálními koeficienty. Nejsou tvrzením o efektivních jednotlivých cyklech.

## 3. Obecná věta pro tuto rodinu (bez omezení m)
**Věta.** Pro libovolný konečný součin výše popsaných eliptických křivek generují třídy bodů a vláken z bodu 2 celý racionální Hodgeův okruh. Stačí první nativní netriviální stav (1,1); další stav (3,2) poskytuje nezávislou regresní kontrolu. Není zapotřebí zvyšovat počet ticích do nekonečna.

**Důkaz.** Pište A_i=a_i, B_i=r_i b_i. Derivace v těchto bázích působí ve stejné rodině jednotně: A_i→−t B_i, B_i→A_i/t, kde t=sqrt(d) nebo pi. Podle nezávislosti koeficientů z bodu 2 se racionální invarianty rozloží na tensorový součin invariantů jednotlivých rodin. Přesněji každý operátor působí na jednom tensorovém faktoru a identicky na ostatních; jeho jádro je tensorovým součinem vlastního jádra s ostatními faktory. To platí i po zohlednění stupně a průniku jader.

**Kvadratická rodina s m_d faktory.** Nad tělesem rozkladu se komplexní struktura na H^1 rozpadá na dva vlastní prostory stejné dimenze m_d, s opačnými nenulovými vlastními hodnotami. Vnější monom je invariantní právě tehdy, když bere stejný počet prvků z obou prostorů. Každý takový monom je součinem dvojic z opačných prostorů. Proto invarianty generuje jejich stupeň dva a dimenze ve stupni 2k je binom(m_d,k)^2. V racionálních souřadnicích dává každý faktor jeden osový směr; pro každou dvojici reálné vlákno po odečtu os dává nenulový člen v rozpětí A_i B_j, B_i A_j, a orientované vlákno dává nenulový člen v rozpětí A_i A_j, B_i B_j. Tyto dva smíšené členy jsou nezávislé a mají navzájem různé podpory, stejně jako členy jiných dvojic. Celkem m_d+2*binom(m_d,2)=m_d^2 nezávislých algebraických tříd ve stupni dva. To je nezávisle zjištěná dimenze; rovnost po rozšíření skalárů implikuje rovnost již nad Q ve všech stupních.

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

Negativní kontroly: pevný čtvercový J na nerovných periodách i a 2i neprojde Hodgeovým odečtem. Při odstranění orientované diagonální větve zůstane skutečný chybějící Hodgeův směr. Přesná kompenzace exaktní části jej neskrývá. Přizpůsobená větev jej doplňuje.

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
lean/HodgeTransfer.lean obsahuje čtyři připravené obecné deklarace, včetně přímého volání TASA.Meta_history_exact a důkazu, že průsečíkový certifikát implikuje surjektivitu syntézy. Vložení do nového souboru vedle existujícího Lean korpusu ve zmražené revizi d35611f a příkaz lake env lean -DwarningAsError=true HodgeTransfer.lean jsou navrženou samostatnou kontrolou. Původní návrh byl následně vložen do TASA/AppendixHodge. Revize bf248e7244368d623f7b0f4c74ef428ccdaac06c prošla všemi třemi kontrolami; 23 deklarací má potvrzené výpisy závislostí bez nedokončených důkazů. [Cílený audit](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/50891427835).

Pro úplné Delignovo zadání by geometrický vstup musel zahrnout všechny hladké projektivní variety, nikoli jen popsané produkty eliptických křivek a již doložené produkty kuželoseček. Tato nová věta dokládá, že nativní konstrukce s adaptovaným periodovým přenosem a přesnou kompenzací umí algebraickou realizaci celé další rodiny, aniž bychom předpokládali rozměr algebraické báze. Pro obecnou varietu dosud není v kernelu implementován výpočet nezávislé Hodgeovy struktury z rovnic a pravidlo, které zaručí úplnost generovaných algebraických cyklů. Certifikát nezaměňuje tuto podmínku s pouhou invertibilitou souřadnic, ani identitu algebraické diagonály s faktorizací přes algebraické cykly. Nativní Geneze zůstala nedotčena.

## Dodatek: formální periodový model
TASA/AppendixHodge/Period.lean formalizuje šest souřadnic vnějšího stupně dva, kompatibilitu reálného a imaginárního vlákna, úplnou rekonstrukci jádra pro libovolné racionální kompatibilní parametry s nenulovými jmenovateli, nenulový defekt nepřizpůsobené větve a oboustrannou inverzi konkrétní průsečíkové matice pro i a 2i. TASA/AppendixHodge/Transfer.lean obsahuje obecné věty navazující na Meta_history_exact. Sestavení se provádí standardním CI po přidání importu do TASA.lean na této větvi.


## Dodatek: přímý přenos do Delignova zadání — CurrentBridge

První principy a nativní zdroje zůstávají beze změny. Tato nová srovnávací vrstva používá pouze již zavedený přenos a odděluje tři skutečné matematické objekty: třídu, reprezentanta a cyklus.

### Identifikace typů (libovolná hladká projektivní varieta X nad C)

| Symbol | Matematický objekt |
|---|---|
| V | H^{2k}(X,Q) |
| K | racionální Hodgeův podprostor V průnik H^{k,k}(X) |
| A | Q-vektorový prostor konečných lineárních kombinací algebraických cyklů kodimenze k (nebo konkrétní generovaná podrodina) |
| C | uzavřené proudy typu (k,k), jejichž komplexní kohomologická třída je racionální |
| E | proudy stupně 2k−1, jejichž vnější diferenciál je v C; pro k=0 nulový prostor |
| d | vnější diferenciál E → C |
| p | čtení kohomologické třídy C → K |
| s | lineární syntéza integračních proudů algebraických cyklů A → C |
| cl | skutečná mapa tříd cyklů A → V |

Deligne, str. 1–2, přímo připouští výpočet kohomologie prostřednictvím proudů a popisuje integrační proud algebraického cyklu ([oficiální PDF](https://www.claymath.org/wp-content/uploads/2022/06/hodge.pdf)). Hodgeova reprezentace dává surjektivitu p; z definice kohomologie proudů plyne ker p = im d. Čtverec (p ∘ s následované inkluzí K do V) = cl je definice třídy integračního proudu. Tyto tři identifikace nejsou posílením Delignova zadání. V Lean jde o typově obecný formální model; interpretace uvedených geometrických objektů je samostatný matematický argument.

### Přesná ekvivalence místo dodatečného požadavku

Dříve ověřený compensation_readout říká, že z rozdílu f − s(a) = d(e) plyne stejné kohomologické čtení. Nový current_compensation_iff_surjective přidává opačný směr: pokud je třída f již v obrazu syntézy, rozdíl mezi f a s(a) je v jádře p, tedy exaktní. exact_quotient_compensation_iff odvozuje surjektivitu čtení a přesnost jádra přímo z definice kanonického podílu C / im d.

cycle_range_eq_iff_surjective připojuje skutečnou ambientní rovnost im(cl) = K. deligne_current_compensation_iff tedy formálně dokazuje následující ekvivalenci v typovém modelu:

    im(cl) = K  ⇔  pro každý f v C existuje a v A a e v E: f − s(a) = d(e).

Nejde o tvrzení, že exaktní kompenzace je nezávislou další podmínkou zadání; je to ekvivalentní zápis samotné rovnosti. Ještě úspornější je spanning_currents_certificate: máme-li libovolné reprezentanty g, jejichž třídy generují K, stačí kompenzaci pro tuto jedinou generující rodinu (zejména bázi). Nelze z toho odvozovat nutnost konstrukce každé třídy zvlášť.

### Odvozená nativní korekce v existujícím periodovém modelu

Z již potvrzené period_reconstruct deklarace odvozujeme přesný residual při vynechání orientované diagonální větve. Označme D_v = cycleDecoder(v) a S_R syntézu obou osových tříd a nativního reálného vlákna s koeficienty D_v(0), D_v(1), D_v(2). Potom

    v − S_R(v) = (v_aa / c) nativeOrientedFiber(1,u,c).

Toto je konkrétní algebraická korekce pro každé kompatibilní v. Nejde pouze o odečet defektu: jeho chybějící příspěvek je odvozen z již existující nativní větve. Druhá nová deklarace dokazuje, že redukovaný defekt mizí právě tehdy, když v_aa = 0. Konkrétní model tedy přesně odlišuje odstranění exaktního rozdílu v kohomologii od doplnění skutečně chybějícího cyklického směru.

### Audit využití hotových deklarací

- W16_P_certificate a pell_signature zachovávají konkrétní kvadratickou formu; jejich tvrzení neměníme.
- unified_generation a finite_asymmetry klasifikují nativní aritmetické adresy a jejich polaritu; jejich tvrzení neměníme.
- Meta_history_exact zajišťuje přesnost při každé délce historie, zachovává-li aktualizace jádro čtení. Tuto větu původní Transfer již přímo volá.
- compensation_readout je znovu přímo použit ve dvou nových obecných důkazech.
- period_reconstruct, native_first_real a native_first_oriented jsou přímo použity v nové deklaraci native_completion_defect.

Výstupem je přesná formální redukce Delignova zadání na důkaz kompenzace jediné nezávisle úplné generující rodiny. Pro popsaný periodový model je chybějící člen přímo odvozen. Pro obecné X dosud nebylo z uvedených nativních deklarací odvozeno, že konkrétní syntéza dodává komplementární třídy pro celou nezávislou Hodgeovu bázi. Samotná historie, zachování jádra a kvadratické kompenzace nepoužívají geometrické typy C, K, A; jejich identifikaci s globální syntézou nelze vynechat. Sedm deklarací CurrentBridge v revizi a83ea0b2c314bf9be8505f324fcad82b59928406 prošlo kompletní verifikací a cíleným auditem ([běh](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/50897731137)). Následující úprava nahrazuje samostatný souřadnicový zápis orientované větve přímým voláním zmražené nativní operace.


## Přímé napojení orientované diagonální větve na zmraženou Genezi

V konstrukčním aparátu nepoužíváme pojmenování imaginární větev. Původní nativní [Phase.rightJ a rightJ_square](https://github.com/ligocky82-wq/TASA-matematika/blob/d35611fbb62a85cb0a04f49052e8b83b9fefb7b8/TASA/GenezeII/Phase.lean#L274-L290) zůstávají beze změny. Na řádkové čtveřici (a,b,c,d) působí rightJ jako (-b,a,-d,c).

V Period.lean je nyní nativeOrientedLattice **definována** přímo voláním Phase.rightJ na diag(c,u), následovaným změnou řádkového a sloupcového odečtu (transpozicí). native_oriented_lattice_coordinates dokládá, že výsledná matice je [[0,-u],[c,0]]. orientedFiber již není samostatně zadaný šestiprvkový vektor: vzniká jako wedgeTwo dvou jednoforem vytažených z řádků této matice. oriented_fiber_coordinates odvozuje původní šest souřadnic z této definice. Dřívější definice imagFiber/nativeImagFiber a názvy příslušných vět jsou v aktuální příloze nahrazeny názvy orientedFiber/nativeOrientedFiber a oriented; předchozí revize zůstávají reprodukovatelné.

Také periodJScaled v Exterior.lean je nově definován jako čtení scaledNativeRightJ. Tato definice používá původní Phase.rightJ a pouze racionální váhy závislé na periodách. scaled_native_return přímo volá původní důkaz Phase.rightJ_square. Souřadnicový výsledek periodJ_native_coordinates je odvozen, ne postulován; periodJ_square používá scaled_native_return. Exteriérová derivace, rekonstrukce, průsečíková matice a přesná kompenzace z CurrentBridge tedy odkazují na jediný již existující nativní orientační mechanismus.

V geometrické srovnávací vrstvě má tato matice při u=r*d*c význam holomorfního homomorfismu příslušných periodových mřížek, po vyčištění jmenovatelů. Toto přizpůsobení je geometrický údaj z period, nikoli nová vlastnost postulovaná v nativním generátoru. Pět nových důkazových deklarací bylo přidáno do cíleného CI (celkem 35). Revize 8a873898a774994e999eea9adb8e5eb2bffffa3d prošla všemi třemi kontrolami, včetně [cíleného auditu 35/35](https://github.com/ligocky82-wq/TASA-matematika/actions/runs/50921660752).


## Univerzální projektivní registrová prezentace (ProjectiveRegisters)

Cíl této etapy: přenést geometrii mimo součiny periodových křivek, bez nové nativní operace a bez zavádění dalších podmínek do Delignova zadání. Následující algebraická konstrukce funguje pro libovolnou vstupní projektivní varietu, nikoli pouze pro algebraické přímky či kuželosečky.

### 1. Nativní souřadnicová báze

Z již potvrzené věty [Phase.determinant_adjacent](https://github.com/ligocky82-wq/TASA-matematika/blob/d35611fbb62a85cb0a04f49052e8b83b9fefb7b8/TASA/GenezeII/Phase.lean) přímo plyne, že matice sousedních stavů B_n má determinant (-1)^n. native_det_in_field přenáší tuto identitu prostřednictvím celočíselných koeficientů do libovolného tělesa F; native_pair_roundtrip dokládá oba směry skutečné inverze čtení a syntézy. Není zapotřebí zavádět další generátor. Na konečné střední dimenzi použijeme bloky B_n a případný poslední jednotkový registr. Projektivní změna těchto souřadnic je lineární algebraický izomorfismus. Koeficienty definujících rovnic obecné komplexní variety jsou vstupem srovnávací vrstvy; netvrdíme, že každý komplexní koeficient je vytvořen konečným celočíselným slovem.

### 2. Kvadratický registr a přesná karta

Pro souřadnicový vektor x definujeme Q_ij = x_i*x_j. Při aktualizaci x generované nové hodnoty Q splňují přesný přírůstek

    Q'_ij−Q_ij = x_i Δx_j + x_j Δx_i + Δx_i Δx_j.

quadratic_register_tick přímo volá dosavadní W16_shift_product. Kvadratický registr je tedy auditován původní přesnou přírůstkovou identitou.

Registrové vazby jsou symetrie Y_ij=Y_ji a Y_ij*Y_aa=Y_ia*Y_aj. Pro nenulovou matici Y splňující tyto vazby existuje diagonální pozice a s Y_aa≠0: pokud Y_ij≠0, platí Y_ii*Y_jj=Y_ij², takže Y_ii ani Y_jj není nula. Na této kartě se vypočte x_i=Y_ia/Y_aa, x_a=1 a

    Y_ij = Y_aa*x_i*x_j.

Naopak pro každý nenulový vektor x jsou uvedené vazby splněny jeho kvadratickým registrem. Jde o výpočetně uzavřenou projektivní prezentaci, bez odmocnin a bez volby měřítka evolucí. Lean: quadratic_diagonal_chart, quadratic_chart_reconstruct, quadratic_chart_on_input a quadratic_projective_presentation. Algebraický geometrický význam odpovídá kvadratickému Veroneseově zobrazení; výsledek je zde odvozen přímo ze souřadnicových vztahů, nikoli převzat jako geometrická hypotéza.

### 3. Rekurentní zpracování obecných homogenních rovnic

Libovolná projektivní algebraická varieta X je definována konečným seznamem homogenních rovnic f_j v nějakém projektivním prostoru. V souřadnicích z bodu 1 lze tyto rovnice přepsat prostým dosazením B_n (resp. jeho inverze). Následuje konečně opakované kvadratické registrové zobrazení z bodu 2. Jedna dvojková úroveň zpracuje monom sudého stupně 2s rozdělením jeho faktorů do s párů a každý pár nahradí Y_ij. Výsledný polynom má stupeň s ve vyšších registrech. U lichého stupně d nejprve vytvoříme rovnice x_a*f_j=0 pro všechny a; protože projektivní vektor není nulový, jsou tyto rovnice ekvivalentní f_j=0. Po rozdělení do párů je nový stupeň (d+1)/2. Přidáme vlastní vazby symetrie a kvadratické vazby z bodu 2. Při dalším kroku lze lineární vazby přenést po vynásobení každou souřadnicí a kvadratické vazby se přenesou lineárně. Maximální stupeň větší než 2 se v každém kroku zmenší na ceil(d/2); proces proto konečně skončí systémem lineárních a kvadratických rovnic.

Tím je X algebraicky izomorfní s varietou X_reg danou výhradně registrovými vazbami nejvýše druhého stupně. Důkaz: na každé nenulové diagonální kartě je inverze pravidelná (podíly homogenních výrazů stejného stupně s nenulovým jmenovatelem), a podmínky výchozích rovnic jsou po vytažení nenulového měřítka ekvivalentní přeneseným podmínkám. Karty pokryjí celý nenulový projektivní prostor daného registru. Iterace těchto izomorfismů zachovává hladkost, projektivitu i dimenzi. Geometrický argument zde používá obvyklé pojetí redukované projektivní variety; nezaměňujeme souřadnicové rovnosti za numerický rastr.

Nativní adresa na úrovni n je binární strom párování písmen (RegisterIndex). register_word_length a register_word_value dokládají přesnou délku 2^n a přesný součin. register_address_complete konstruuje každou takovou adresu rekurentním půlením slova. register_projective_scaling potvrzuje homogenní změnu měřítka t^(2^n). register_pad_word a register_padding_iff zaručují přesnou homogenizaci bez ztráty na všech kartách. Tím je formálně ověřena aritmetická část uvedeného přepisu, nikoli kompletní knihovna projektivních schémat. Příklad: Fermatova kubická rovnice sum_i x_i^3=0 se po jediném kroku přepíše na kvadratické vazby sum_i Y_ii*Y_ia=0 pro každé a. cubic_register_readout a cubic_register_presentation dokazují tuto ekvivalenci pro libovolnou konečnou dimenzi.

### 4. Přenos Hodgeova zadání

Nechť F:X→X_reg je právě sestrojený algebraický izomorfismus. Jeho graf a transponovaný graf jsou algebraické korespondence; jejich kompozice jsou diagonály, protože F má algebraickou inverzi. F tedy přenáší všechny kohomologické stupně i Hodgeovy podprostory izomorfně a přenáší algebraické cykly obousměrně se zachováním kodimenze. Kompatibilita map tříd cyklů je přirozenost vzhledem k izomorfismu. Lean deklarace cycle_image_transport formálně prokazuje přesnou ekvivalenci rovnosti obrazu mapy tříd a Hodgeova podprostoru v obou prezentacích, pokud jsou použity tyto korespondující mapy.

Získáváme užitečnou redukci: Delignova rovnost pro libovolné X je ekvivalentní téže rovnosti v jeho nyní explicitně rekonstruovatelné kvadratické registrové prezentaci. Máme tedy obecnou konstrukci podkladové algebraické variety a identitní přenos při změně prezentace. To samo neříká, že každý Hodgeův směr X_reg je algebraický; například třídy vzniklé v omezené podvarietě nemusejí pocházet z ambientního projektivního prostoru. Další konstruktivní práce může probíhat přímo na registrových vazbách X_reg místo zavádění dalších tříd variet. Navazuje na CurrentBridge a původní přesnou kompenzaci, nikoli na povinnost dokázat další nezávislou domněnku.

Tato vrstva používá 17 nových deklarací a připravuje cílený audit celkem 52 deklarací. Zmraženou Genezi nemění.


## Konsolidace 22. 12. 2026 — obecné registrové rovnice, cykly, historie a návrat

Autor nativní konstrukce: Marek Ligocký. Konstrukční základ a zmražená Geneze II se nemění. Formální část následujících odvození je soustředěna v TASA/AppendixHodge/Consolidation.lean a importována z jediného vstupního modulu TASA/AppendixHodge.lean.

### A. Úplná souřadnicová a polynomiální reprezentace

Pro libovolnou konečněrozměrnou racionální vektorovou strukturu se zadanou bází dávají sousední Pellovy stavy blokovou souřadnicovou inverzi (native_pair_roundtrip). Hodgeova báze je zde nezávislý geometrický vstup, nikoli předpokládaná algebraická báze.

Nechť f je homogenní polynom stupně d, vyjádřený konečným součtem monomů s koeficienty c_i. Pro D=2^n≥d lze každý slovní monom l_i v každé kartě a zaplnit na délku D. Jeho registrová hodnota je součin původního monomu a x_a^(D−d). Sečtením vzniká přesná identita:

    sum_i c_i registerLift(x,n,w_(a,i)) = f(x) x_a^(D−d).

Proto pro nenulový projektivní vektor platí f(x)=0 právě tehdy, když všechny tyto registrové rovnice mizí. Nové deklarace register_polynomial_padding a register_polynomial_equation_iff formalizují jak obecný konečný součet, tak equivalenci na všech kartách. Stejné patro může reprezentovat celý konečný systém rovnic. Koeficienty včetně komplexních koeficientů jsou dodané z geometrické srovnávací vrstvy; nejsou postulovány jako nové výstupy celočíselného generátoru.

### B. Složky průniků a kompenzace na téže varietě

Samostatné geometrické odvození. Nechť X je hladká ireducibilní projektivní varieta dimenze N, Z její ireducibilní uzavřená podvarieta kodimenze k (0<k≤N) a h hyperrovinová třída. Pro k=0 je třída celého X přímo jednotková. Nesouvislé X lze zpracovat po jednotlivých komponentách.

Homogenní ideál Z v ambientním projektivním prostoru má konečně mnoho homogenních generátorů. Zvolme D=2^n nejméně tak velké jako jejich maximální stupeň (a D>0). Pro každý bod mimo Z existuje generátor nenulový v tomto bodě; jeho vynásobení vhodnou mocninou nenulové souřadnice dává rovnici ve stupni D. Prostor rovnic stupně D mizejících na Z má proto společnou množinu nul přesně Z.

Rekurentně volíme k takových rovnic. Po j<k krocích má každý dosavadní komponent očekávanou dimenzi N−j a nemůže být obsažen v Z. Rovnice, které na daném komponentu identicky mizí, tvoří vlastní lineární podprostor prostoru dostupných rovnic. Konečné sjednocení vlastních lineárních podprostorů nad C nepokrývá celý prostor. Lze tedy zvolit další rovnici neobsahující žádný dosavadní komponent. Průnik je řádný a jeho komponenty mají dimenzi N−j−1. Po k krocích obsahuje průnik Z jako ireducibilní komponent stejné dimenze. Tím je každá algebraická podvarieta dosažitelná jako složka průniku rovnic reprezentovaných stávajícím registrem.

Fundamentální cyklus řádného průniku těchto k efektivních Cartierových dělitelů má tvar Y=sum_i m_i Z_i s kladnými celočíselnými násobnostmi. Jeho kohomologická třída je součin tříd dělitelů:

    sum_i m_i cl(Z_i) = D^k h^k = 2^(nk) h^k.

Odtud přímo m_j cl(Z_j)=2^(nk) h^k−sum_(i≠j) m_i cl(Z_i). component_compensation ověřuje obecnou aditivní identitu tohoto rozkladu. Existence geometrických komponent a interpretace průniku jsou zde dokázány matematicky, nikoli předstírány jako deklarace Lean. Základní geometrické odkazy: [Mihalcea, Algebraic Geometry, oddíl 10](https://personal.math.vt.edu/lmihalce/lecture-notesAG.pdf); [Deligne, str. 1–2](https://www.claymath.org/wp-content/uploads/2022/06/hodge.pdf).

Pro pevné X,k má prostor tříd algebraických cyklů konečnou dimenzi. Vezmeme konečnou bázi sestávající ze tříd ireducibilních podvariet; maximum potřebných pater je konečné. Tím je prokázána dosažitelnost celého obrazu mapy algebraických tříd konečnou množinou registrových průniků. Nejde o tvrzení, že stupeň nebo počet rovnic univerzálně vypočítá všechny Hodgeovy třídy.

### C. Explicitní kontrola mimo součiny křivek

U Fermatovy kubiky dimenze čtyři X: sum_(i=0)^5 x_i^3=0 tvoří rozdělení indexů do tří dvojic a tři volby koeficientu se třetí mocninou −1 celkem 15*27=405 algebraických rovin. Při průniku dvou rovin je průsečíkové číslo 0,1,−1 pro prázdný průnik, bod nebo přímku; vlastní průsek je 3. Závislosti souřadnic se přesně počítají s exponenty šesté odmocniny modulo 6. 

Reprodukční skript TASA/AppendixHodge/fermat_planes.py sestaví 405×405 Gramovu matici, vybere 21 nezávislých sloupců modulo 101 a celočíselným Bareissovým výpočtem ověří determinant odpovídající hlavní podmatice 27. Jelikož h^(2,2)=21, jde o plnou racionální Hodgeovu bázi. Kontrola reprodukuje známý výsledek [Yang–Yu, On lattice polarizable cubic fourfolds, Proposition 6.3](https://cam.tju.edu.cn/research/downAchiev.php?id=706). Není vydávána za historicky nový důkaz Fermatova případu ani za obecnou Hodgeovu domněnku.

### D. Celá konečná historie

Pro libovolné již algebraicky a exaktně realizované kroky v_(j+1)=v_j−s(a_j)−d(e_j) je indukcí

    v_0−v_N = s(sum_(j<N) a_j) + d(sum_(j<N) e_j).

Je-li p*d=0, odečet dává p(v_0)−p(v_N)=p(s(sum a_j)). Deklarace finite_history_compensation, finite_history_readout a finite_history_terminal_iff dokazují identitu pro každou konečnou historii a přesnou ekvivalenci vymizení koncové třídy s rovností počáteční a algebraicky syntetizované třídy. Není předem postulován zánik rezidua.

### E. Přesná nativní návratová identita

Pro k>0 položme a=p_(2k), b=q_(2k), M_k=2b=Spectrum.orbitModulus(k). Phase.norm_coordinates dává a²−2b²=1 a Phase.pair_add dává T^(2k)=[[a,2b],[b,a]]. Z toho:

    T^(4k)−I = M_k [[2b,2a],[a,2b]] = M_k T^(2k)(T−I).

Normalizovaný návrat působí (x,y)↦(2bx+2ay,ax+2by) a má konstantní determinant −2. Jeho racionální inverze je (u,v)↦(−bu+av,(a/2)u−bv). Pro M_k≠0 je tudíž celý návratový přírůstek bijektivní na Q². Deklarace normalized_return_det, normalized_return_roundtrip, native_even_norm, native_state_positive, native_return_factor, native_return_modulus_nonzero, native_return_surjective, native_return_injective a native_return_unique používají přímo zmražené nativní Pellovy souřadnice a modulus_coordinates. Nezavádějí nový generátor. Modulární návrat neznamená nulový celočíselný přírůstek; naopak jeho normalizovaná hodnota uchovává úplnou racionální informaci.

### F. Jediný cílový výrok a stav

Výsledky A–E tvoří integrovanou návaznost na ProjectiveRegisters, CurrentBridge a Transfer. Formální závěr zůstává jediný: deligne_current_compensation_iff. Nové deklarace neztotožňují souřadnicovou úplnost, zachování kvadratického invariantu ani nulový modulární odečet s obecnou algebraickou realizací. Pro libovolné X a k je dokázána registrová prezentace a dosažitelnost algebraických cyklů ve srovnávací vrstvě; univerzální rovnost jejich tříd s nezávisle definovaným racionálním Hodgeovým prostorem zůstává jediným neuzavřeným geometrickým výrokem. Žádný nový předpoklad řešení se nepřidává.

Cílený CI je rozšířen o Consolidation.lean (15 výpisů závislostí; celkem 67) a reprodukci 405 rovin. Výsledek verifikace se vztahuje ke konkrétnímu GitHub commitu a záznamu běhu.


## Explicitní algebraická historie a nulový koncový proud

Navazuje přímo na Consolidation.lean, finite_history_compensation a finite_history_terminal_iff. Nový modul AlgebraicHistory.lean nepřidává nový nativní generátor. Zvolme dva skutečné algebraické cykly z_1,z_2 (případně z_2=0) a označme

    c_j = (T^j w)_1 z_1 + (T^j w)_2 z_2,
    a_j = c_(j+1)−c_j.

native_cycle_sum dokazuje teleskopický součet pro každé N; native_cycle_return specializuje N=4k a native_algebraic_synthesis používá existující native_return_surjective k nalezení w pro libovolné dva racionální koeficienty u=(u_1,u_2):

    sum_(j<4k) a_j = u_1 z_1 + u_2 z_2.

V typové interpretaci CurrentBridge je A prostor algebraických cyklů na téže X. Každý a_j je tedy sám algebraický cyklus s racionálními koeficienty, nikoli pouze souřadnicová třída. Je-li x skutečný uzavřený proud a p(x)=p(s(u_1 z_1+u_2 z_2)), přesnost jádra čtení dává r s

    d(r)=x−s(u_1 z_1+u_2 z_2).

Definujeme skutečnou historii

    v_j = x−s(sum_(i<j) a_i)−(0 pro j=0, jinak d(r)),
    e_j = r pro j=0, jinak 0.

Pak v_0=x, pro všechna j platí v_(j+1)=v_j−s(a_j)−d(e_j) a přímo v_(4k)=0. native_algebraic_terminal_history formálně konstruuje všechny tyto objekty a dokazuje včetně samotné proudové nuly, která je silnější než p(v_(4k))=0. Historie splňuje přesný předpoklad h ve finite_history_compensation. native_terminal_from_cycle_surjectivity zkonstruuje tuto historii pro každý x a každé kladné patro k, je-li známa geometrická surjektivita mapy tříd v daném stupni.

### Geometrická specializace na obecné X

Nechť X je libovolná hladká komplexní projektivní varieta čisté dimenze n. Pro kodimenzi 0 a n jsou racionální Hodgeovy třídy generovány komponentami X, respektive třídami bodů. V kodimenzi 1 dokazuje Lefschetzova věta o (1,1)-třídách racionální algebraickou realizaci: po vyčištění jmenovatelů je integrální (1,1)-třída prvním Chernovým členem algebraického přímkového svazku, tedy třídou dělitele. Deligne toto výslovně odvozuje v §2(iii); viz [oficiální formulace, str. 2](https://www.claymath.org/wp-content/uploads/2022/06/hodge.pdf#page=2). Pro každý reprezentant x v těchto stupních existuje skutečný racionální algebraický cyklus z s p(x)=p(s(z)), a lze použít právě dokázanou historii s (z_1,z_2)=(z,0), u=(1,0).

Pro n≥2 je násobení hyperrovinovou třídou η^(n−2) dle již dokázané těžké Lefschetzovy věty racionální izomorfismus H²(X,Q) → H^(2n−2)(X,Q) a přenáší (1,1) na (n−1,n−1). Jeho omezení na racionální Hodgeovy podprostory je tedy surjektivní. Na úrovni algebraických cyklů máme přímo dopřednou operaci průniku s n−2 hyperrovinami. Přirozenost mapy tříd dává cl'(m(z))=L(cl(z)), kde L je násobení η^(n−2). forward_cycle_surjective formálně přenáší surjektivitu třídy z kodimenze 1 na komplementární kodimenzi a forward_native_terminal_history konstruuje pro tento přenos celou historii s nulou na konci. Nepoužíváme algebraickou realizaci inverzní Lefschetzovy korespondence; ta není pro tento výsledek potřebná. Srovnávací geometrický fakt o Lefschetzově izomorfismu je uveden u Deligna §4, příklad 2 ([str. 4](https://www.claymath.org/wp-content/uploads/2022/06/hodge.pdf#page=4)).

Proto je konstrukce h a koncového nulového proudu doložena pro libovolné X a kodimenze 0,1,n−1,n, zejména ve všech kodimenzích pro n≤3. Jde o geometrickou specializaci známých vět z Delignova zadání, nikoli o tvrzení jejich historické priority. Lean ověřuje explicitní konstrukci historie a dopředný lineární přenos; algebraická realizace v těchto kodimenzích je doložená citovanými geometrickými větami. Obecná algebraická realizace ve zbývajících kodimenzích není v této specializaci předpokládána ani deklarována jako hotový výsledek.

Cílený audit je rozšířen o sedm deklarací AlgebraicHistory.lean; celkem 74 výpisů závislostí ve společné příloze. Zmraženou Genezi II neupravujeme.


## Obecná primitivní redukce ve všech kodimenzích

Zobecnění předchozího čtyřrozměrného rozkladu se provádí přímo ve stávajícím AlgebraicHistory.lean, bez nového generátoru nebo historie. Nechť X je hladká komplexní projektivní varieta dimenze n a H_i její nezávisle definovaný racionální Hodgeův prostor v kodimenzi i. A_i je prostor racionálních algebraických cyklů na X a cl_i jeho mapa tříd do H_i.

Pro j<floor(n/2) označme L násobení hyperrovinovou třídou η, R_j=L^(n-2j-1):H_(j+1)→H_(n-j) a J_j=L^(n-2j):H_j→H_(n-j). Podle těžké Lefschetzovy věty je J_j racionální izomorfismus. Kompatibilita R_j L=J_j plyne z násobení třídou η. Pro α∈H_(j+1) definujeme

    β = J_j^(-1)(R_j α),
    ρ = α − L β.

lefschetz_primitive_split dokazuje R_j ρ=0 a α=L β+ρ. Je-li předchozí kodimenze realizována, zvolíme skutečný algebraický cyklus z s cl_j(z)=β. Je-li w skutečný algebraický cyklus s cl_(j+1)(w)=ρ, pak průnik m_j(z) s hyperrovinou a součet m_j(z)+w přímo realizují α. primitive_cycle_surjectivity_iff dokazuje tento krok i jeho obrácení.

primitive_degree_induction_iff z dokázaného základního stupně 0 provádí indukci podle kodimenze až do floor(n/2). Pro stupně i>floor(n/2) existuje dopředný Lefschetzův izomorfismus L^(2i−n):H_(n−i)→H_i a odpovídající algebraická operace průniku. all_degrees_primitive_iff použije existující forward_cycle_surjective a dokazuje, že realizace všech stupňů je přesně ekvivalentní realizaci všech primitivních tříd v dolní polovině stupňů. Kód používá typové rodiny nad přirozenými čísly; mimo relevantní konečný rozsah lze zvolit pomocné prostory a nulové mapy, protože žádné kompatibility v těchto stupních nejsou vyžadovány.

Po získání levé strany lze v každé kodimenzi použít cycle_range_eq_iff_surjective a deligne_current_compensation_iff s dříve popsanými kanonickými mapami; tím by byla odvozena přesně Delignova rovnost. Není zapotřebí algebraické realizace inverzní Lefschetzovy korespondence. Tato nová formalizace ověřuje celou logickou redukci (obě implikace), nikoli samostatnou obecnou platnost primitivní realizace. Ta je pravou stranou all_degrees_primitive_iff, nikoli novým axiomem nebo další podmínkou mimo Delignovo zadání.

Odkaz: [Pierre Deligne, The Hodge Conjecture, §1–2 a §4, příklad 2](https://www.claymath.org/wp-content/uploads/2022/06/hodge.pdf).

Cílená kontrola je rozšířena na 11 deklarací AlgebraicHistory.lean, celkem 78 výpisů závislostí ve společné příloze. Zmraženou Genezi neměníme.


## Konečná rekonstrukce přímo v prostoru cyklů

Stávající nativní signedLift/inversePartial z GenezeII.Algebra (finite_inverse) se přenáší z celočíselných slov do libovolného racionálního prostoru algebraických cyklů A. Nezavádí se nový generátor, nový geometrický axiom ani dodatečná podmínka Delignova zadání. Pro r>1 a slovo a definujeme

    lift(a)(n) = a(n) − (2 a(n/r) pokud r|n, jinak 0),
    inv_0(d)(n) = d(n),
    inv_(t+1)(d)(n) = d(n) + (2 inv_t(d)(n/r) pokud r|n, jinak 0).

native_cycle_inverse_exact dokazuje přímo v A, že inv_t(lift(a))(n)=a(n) pro 0<n≤t+1. Důkaz používá stejnou konečnou divizní rekurenci jako původní frozen finite_inverse. native_cycle_inverse_map navíc pro každou racionálně lineární mapu tříd cl:A→H dokazuje cl(inv_t(z)(n))=inv_t(cl∘z)(n).

Z toho native_cycle_lift_realization přímo sestrojí konkrétní racionální algebraický cyklus inv_n(z)(n) s třídou a(n), pokud z jsou skutečně dodané algebraické cykly realizující signed-lift slovo a. Tento výpočet tedy probíhá v prostoru skutečných cyklů na téže varietě až do výsledného odečtu, nikoliv pouze v souřadnicích Hodgeova prostoru. Pro obecnou Hodgeovu třídu existence takového vstupního slova z dosud není odvozena; samotná konečná inverze ji nepředpokládá jako globálně platný výrok. all_degrees_primitive_iff zůstává dokončenou redukcí, nikoli nově postulovanou realizací primitivních tříd.

Kontrolní příklad významu nulového odečtu ve vyšším stupni: pro X=P²×P² s generátory a,b a a³=b³=0 je ρ=a²−ab+b² nenulová algebraická primitivní třída, ale (a+b)ρ=0. Proto nelze odvodit zánik původní třídy jen ze zániku jejího Lefschetzova obrazu. Tento příklad není protipříkladem Hodgeovy domněnky.

Formální příloha má po této úpravě 81 auditovaných deklarací, z toho 14 v AlgebraicHistory.lean. Kód pro zmraženou Genezi zůstává nedotčen. Nová vrstva ověřuje přesný konečný inverzní přenos cyklů, nikoliv obecné vyřešení Hodgeovy domněnky.
