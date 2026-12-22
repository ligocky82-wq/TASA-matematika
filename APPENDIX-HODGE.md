# Aritmetická geneze — geometrická syntéza Hodgeovy přílohy

**Autor nativní konstrukce: Marek Ligocký.** TASA slouží výhradně jako audit přenosu. Nativní Geneze II a UDG Kernel 7.4 zůstávají nedotčeny.

Tato verze soustřeďuje hlavní důkazovou cestu na přímo registrované rovnice téže variety, jejich průniky, komponenty a konečnou nativní rekonstrukci. Normalizovaný geometrický přenos ze zdrojové variety je zachován jako vedlejší výsledek. Úplná dokumentace předchozích výsledků, periodových výpočtů, regresních testů, průsečíkových matic a redukcí byla beze ztráty přesunuta do [historie a vedlejších výsledků](APPENDIX-HODGE-HISTORY.md).

## Nová hlavní cesta: přímá konstrukce na registrových rovnicích X

Přímý směr již nepotřebuje pomocnou zdrojovou varietu. Na návrh auditu byl proveden úplný test stupně 7 přímo na Fermatově čtyřvarietě, jejíž prostor globálních čtyřforem má dimenzi šest. Z registrových rovnic jsou odvozeny párové algebraické vazby, 1860 explicitních nezávislých primitivních stopových cyklů a hyperrovinový čtverec. Celkem 1861 tříd odpovídá nezávisle vypočtenému racionálnímu Hodgeovu prostoru. Viz [DIRECT-SEPTIC.md](DIRECT-SEPTIC.md) a [DirectSeptic.lean](TASA/AppendixHodge/DirectSeptic.lean).

### Komponentový průnik a návrat v původním prostoru cyklů

Pro integrální podvarietu Z kodimenze k na hladké X lze z homogenních registrových rovnic sestavit k řádných řezů stejného stupně D. Jejich cyklus W obsahuje Z s násobností jedna; součet ostatních komponent s násobnostmi je R. Geometrický důkaz je v [DIRECT-SEPTIC.md, oddíl 6](DIRECT-SEPTIC.md#6-přímé-oddělení-komponent-obecného-průniku-navázání-na-dotův-návrh).

    W = Z + R      (rovnost skutečných cyklů)
    cl(W) = D^k h^k
    p(cl(Z)) = −p(cl(R))      (p zabíjí hyperrovinovou část h^k)

Stávající `component_compensation` odděluje libovolnou komponentu z konečného součtu. V `native_component_return` v [AlgebraicHistory.lean](TASA/AppendixHodge/AlgebraicHistory.lean) se nyní tato věta skládá s `native_algebraic_synthesis` přímo v prostoru algebraických cyklů: vstupní dvojice je (W,R), cílové koeficienty (1,−1). Výstup konečného návratu je přesně příslušná komponenta s její násobností; její odečet je opačný k odečtu rezidua. Nepřidáváme zdrojovou varietu ani předpoklad surjektivity mapy tříd. Samotná geometrická existence řádného rozkladu se dokazuje v dokumentaci, Lean ověřuje nativní kompozici z této rovnosti cyklů.

### Syntéza registrových cyklů a diagonály

`projective_diagonal_iff` v [ProjectiveRegisters.lean](TASA/AppendixHodge/ProjectiveRegisters.lean) formálně dokazuje, že na dvojici nenulových projektivních souřadnicových vektorů jsou všechny křížové determinanty nulové právě tehdy, když vektory reprezentují stejný bod. Na X × X tak příslušné bilineární rovnice přesně vymezují diagonálu.

`native_registered_cycle_image_eq` v [AlgebraicHistory.lean](TASA/AppendixHodge/AlgebraicHistory.lean) spojuje nativní návrat s úplnou generující rodinou skutečných algebraických cyklů Zᵢ. Pro řezy Wᵢ = Zᵢ + Rᵢ existuje pro každý kladný návrat 4k společná rodina počátečních dvojic wᵢ, jejíž výstupní cykly jsou přesně Zᵢ. Jejich třídy tedy generují přesně celý obraz cyklové mapy:

    span_Q {cl(Σ_j nativeCycleTick(Wᵢ,Rᵢ,wᵢ,j))} = im(cl_X).

Geometrické řezy se získávají postupem z oddílu 6 DIRECT-SEPTIC.md; jako generující rodinu lze použít integrální podvariety kodimenze k, které z definice generují racionální prostor algebraických cyklů. Tato rovnost je o obrazu skutečné cyklové mapy, nikoli o předem ztotožněném Hodgeově prostoru: Delignův cíl je porovnání tohoto obrazu s nezávisle definovaným racionálním Hodgeovým prostorem. Není zapotřebí ztratit orientovanou historii ani vyžadovat nulový geometrický reziduální cyklus Rᵢ.

Doplňující nediagonální septický příklad má přesnou polynomiální faktorizaci potvrzovanou `septic_residual_factorization`. Jeho dvě nenulové primitivní třídy se kompenzují a mají vlastní průsek 1512 (geometrický výpočet v dokumentaci).

Tato syntéza využívá původní redukci `all_degrees_primitive_iff`; její podmínku primitivní realizace zatím nelze odvodit jen z komponentové identity. Rozlišení je v zápisu zachováno.

Další přímé srovnání v [DIRECT-SEPTIC.md, oddíl 7](DIRECT-SEPTIC.md#7-nezávislá-hodgeova-podmínka-a-slučování-komplementárních-komponent) spojuje registrovou faktorizaci s nezávislou Hodgeovou podmínkou pro prostřední ambientní úplné průniky v hladkých hypersurfách. Komplementární faktory vymění znaménko determinantového reprezentantu a zachovají jeho anihilátor. Pro septiku je při sloučení dvou lineárních komponent v kvadratickou přesně odstraněn rozdíl tří omezení (50 → 47); hodnota 47 odpovídá Hodgeově podmínce součtu. Geometrické srovnání používá známé periodové věty; přesné hodnosti reprodukuje původní direct_septic.py. Žádné deklarace Lean se v této etapě nepřidávají.

Další test v [DIRECT-SEPTIC.md, oddíl 8](DIRECT-SEPTIC.md#8-přímý-nativní-kvadratický-registr-jako-cyklus-mimo-ambientní-úplné-průniky) ukazuje přímé použití původního quadratic_projective_presentation pro Veroneseho plochu na velmi obecné kubické čtyřvarietě C20. Její nezávisle určený Hodgeův prostor má bázi (h²,v) s determinantem 20. Žádný ambientní úplný průnik zde nemá nenulovou primitivní třídu; šest kvadratických registrových vazeb ale poskytuje skutečný cyklus a příslušný reziduální návrat. Matice změn registru má přesnou hodnost 27 z 28. Tím je překonáno omezení ambientního úplného průniku pro tuto rodinu, nikoli prokázána obecná Hodgeova rovnost. Nové deklarace Lean nejsou potřeba.

Předchozí geometrický přenos zůstává platným vedlejším výsledkem pro svůj vlastní rozsah. Není podmínkou přímé konstrukce ani Delignova zadání. Níže je ponechán beze změny jeho matematický důkaz.

---

## 1. Přesný cíl

Pro hladkou komplexní projektivní varietu X označme H_k(X) nezávisle definovaný racionální Hodgeův prostor v kodimenzi k a A_k(X) racionální prostor algebraických cyklů (lze pracovat i s Chowovou grupou tensorovanou Q). Mapa tříd je cl_X:A_k(X)→H_k(X). Delignovo zadání je přesně surjektivita této mapy pro každé X a k, nikoli požadavek na výpočet každé třídy zvlášť.

[Oficiální formulace, Deligne §1, str. 2](https://www.claymath.org/wp-content/uploads/2022/06/hodge.pdf#page=2).

## 2. Nativní báze a geometrický přenos

Nechť f:Y→X je dominantní, genericky konečný morfismus hladkých souvislých projektivních variet stejné dimenze. Jeho generický stupeň d je kladné celé číslo. Zobrazení f* na kohomologii zachovává Hodgeův typ a Gysinův obraz f_* v téže kodimenzi zachovává třídy algebraických cyklů. Projekční formule a f_*1=d dávají

    f_* f* ρ = d ρ.

Jestliže je na Y již doložena úplná algebraická báze Z_i v relevantní kodimenzi, existuje konečný racionální zápis

    f*ρ = Σ_i a_i cl_Y(Z_i).

V A_k(Y) se přírůstky skládají prostřednictvím kladného nativního návratu. Pro z_Y=Σ_i a_i Z_i lze použít existující native_algebraic_synthesis s dvojicí (z_Y,0) a koeficienty (1,0); libovolný kladný návrat 4k₀ konstruuje w a skutečné algebraické přírůstky a_j s Σ_(j<4k₀) a_j=z_Y. Nejde pouze o rekonstrukci souřadnic kohomologie: nativeCycleTick pracuje přímo v prostoru A_k(Y).

Výstupní cyklus na téže cílové varietě X je

    z_X = (1/d) f_*(Σ_j a_j) = (1/d) Σ_i a_i f_*Z_i.

Přirozenost mapy tříd a projekční formule dávají

    cl_X(z_X) = (1/d) f_* cl_Y(z_Y)
              = (1/d) f_* f*ρ = ρ.

Tím je dokázána Delignova rovnost v dané kodimenzi pro každou takto dominovanou X, jejíž zdrojová Y má doloženou úplnou algebraickou bázi. Důkaz používá racionální koeficienty, jak požaduje Deligne.

**Lean:** [GeometricTransfer.lean](TASA/AppendixHodge/GeometricTransfer.lean): 
- degree_trace_cycle — skutečný normalizovaný obraz cyklu.
- native_degree_trace_cycle — kompozice s nativním návratem.
- native_degree_trace_basis — úplnost přenesená z celé zdrojové báze, bez předpokladu surjektivity cílové mapy cl_X.

Geometrická přirozenost a projekční formule jsou srovnávací vrstvou; Lean ověřuje přesně vypsanou racionálně lineární kompozici těchto map. Viz [Voisin, Hodgeova domněnka a algebraické korespondence](https://webusers.imj-prg.fr/~claire.voisin/Articlesweb/voisinhodge.pdf).

## 3. Sdílený projekční odečet a primitivní třída

Pro hladkou souvislou projektivní X dimenze n zvolme konečnou lineární projekci g:X→P^n stupně e>0 (projektivní Noetherova normalizace). Hyperrovinová třída na X je η=g*h, kde h je hyperrovinová třída P^n. Operace na cyklech i kohomologii je

    C_g(v) = v − (1/e) g* g_* v.

Na hladkých projektivních varietách působí g* a g_* algebraicky na Chowových grupách a jejich třídách. Platí g_*g*=e·id způsobem z předchozího oddílu. Pro každý v tedy

    g_* C_g(v)=0.

Nechť ρ je primitivní racionální Hodgeova třída kladné kodimenze k≤n/2 vzhledem k η, tj. η^(n−2k+1)ρ=0. Násobením η^(k−1) dostáváme η^(n−k)ρ=0. Jelikož g_*ρ=c h^k v jednorozměrném H^(2k)(P^n,Q), projekční formule dává

    c = ∫_(P^n) (g_*ρ) h^(n−k) = ∫_X ρ η^(n−k) = 0.

Proto C_g(ρ)=ρ. Tato rovnost platí pro každou takovou primitivní třídu, nezávisle na tom, zda je její algebraická realizace již známa. Neztotožňuje nulový projekční odečet s nulovou původní třídou. Zdroj: [projektivní Noetherova normalizace, Buium, str. 25](https://math.unm.edu/~buium/ag.pdf#page=25).

**Lean:** projection_compensation_fixed, projection_compensation_kernel, projection_compensation_class. První dvě deklarace dokazují zachování jádra a vynulování projekčního odečtu; třetí ověřuje komutaci cyklového přenosu s mapou tříd.

## 4. Jediná syntéza obou operací

Složením oddílů 2 a 3 dostáváme explicitní algebraický cyklus

    z = C_g((1/d) f_*(Σ_j a_j)).

Pro primitivní ρ platí cl_X(z)=C_g(ρ)=ρ. Deklarace native_primitive_trace provádí přímo tuto kompozici a native_primitive_trace_basis používá úplnou zdrojovou bázi bez potřeby jednotlivě zadat realizaci na X. Samotný oddíl 2 ostatně stačí pro všechny Hodgeovy třídy daného cíle, pokud máme příslušnou úplnou zdrojovou bázi.

Existující all_degrees_primitive_iff uzavírá všechny kodimenze, pokud je primitivní realizace odvozena ve všech potřebných stupních. Existující deligne_current_compensation_iff váže tento výsledek na přesnou kompenzaci proudů. Tyto důkazy se neopakují.

**Rozsah syntézy:** obecný geometrický přenos je odvozen pro všechny cíle s výše popsaným dominantním genericky konečným zdrojem. Existence konečné projekce g:X→P^n platí obecně, avšak její směr je opačný než f:Y→X. Samotná kvadratická registrová prezentace obecného X z ProjectiveRegisters.lean není důkazem, že je takto dominováno varietou s již ověřenou algebraickou bází. Příloha proto nedeklaruje obecnou existenci takového zdroje, ani ztotožnění Hodgeova prostoru s obrazem cl_X jako definici. Úplný Delignův výrok pro všechny X touto syntézou zatím není odvozen.

## 5. Vedlejší výsledky a reprodukovatelnost

Všechny dřívější formální důkazy jsou ponechány beze změny. Jejich úlohy jsou:

- Period a Exterior: nezávislá periodová Hodgeova struktura, konkrétní úplné báze.
- CurrentBridge a Transfer: zákony přenosu a kompenzace; spanning_currents_certificate.
- ProjectiveRegisters: reverzibilní registrové prezentace a přenos při izomorfismu.
- Consolidation: nativní návraty, projektivní omezení, kompenzace konečné historie.
- AlgebraicHistory: algebraická syntéza, přesná konečná inverze a all_degrees_primitive_iff.

Čisté geometrické případy (součiny nativních kuželoseček, dříve vymezená rodina eliptických křivek, Fermatova kubika), detailní důkazy, auditní historie a numerické certifikáty: [APPENDIX-HODGE-HISTORY.md](APPENDIX-HODGE-HISTORY.md).

Překlad: Lean 4.19.0, verze připnuté původní konfigurací. Cílené CI kontroluje všech 96 deklarací: původních 94 plus přímou kompozici komponentového návratu a faktorizaci nediagonální rovnice. Kontroluje jejich logické závislosti a izolaci zmražené nativní větve. Výsledek verifikace se vztahuje vždy ke konkrétnímu commitu a záznamu GitHub Actions.
