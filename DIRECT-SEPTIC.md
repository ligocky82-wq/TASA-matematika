# Přímá konstrukce — Fermatova čtyřvarieta stupně 7

Autor nativní konstrukce: Marek Ligocký. TASA je auditní vrstva; zde používáme stávající registrové rovnice a konečnou aritmetickou syntézu. Nevyžadujeme žádnou pomocnou zdrojovou varietu ani genericky konečný přenos na X.

## 1. Překážka původní cesty a volba testu

Pro hladkou hypersurfu X stupně 7 v P⁵ dává adjunkce K_X=O_X(1), takže h⁰(X,K_X)=6. Součin čtyř eliptických křivek má h⁰(Y,K_Y)=1. Dominantní morfismus stejně dimenzionálních hladkých komplexních variet by indukoval injekci globálních čtyřforem H⁰(X,K_X)→H⁰(Y,K_Y), což je nemožné. (Srovnání: [Popa, Kodaira dimension, Example 1.1.4](https://people.math.harvard.edu/~mpopa/271/Kodaira-posted.pdf#page=5).)

Zvolme proto přímo hladkou Fermatovu hypersurfu

    X: x₀⁷+x₁⁷+x₂⁷+x₃⁷+x₄⁷+x₅⁷=0 v P⁵.

Je hladká, protože šest parciálních derivací 7x_i⁶ se v projektivním prostoru nemůže současně rovnat nule. Patří do výše uvedené rodiny s šesti globálními čtyřformami. Není tedy případem, který by bylo možné převést z uvedeného součinu eliptických křivek dominantním morfismem stejné dimenze.

## 2. Rovnice ve stávajícím registru

Použijeme register_polynomial_equation_iff s délkou slova 7 a patrem 3 (2³=8). Každý monom x_i⁷ je v kartě a zapsán jako slovo délky osm, jehož hodnota je x_a x_i⁷. Soustava všech šesti kartových rovnic je na nenulových projektivních souřadnicích přesně ekvivalentní původní rovnici; to specializuje septic_register_equation.

Nechť ζ je primitivní sedmá odmocnina jednotky. Rozdělíme indexy 0,...,5 do tří neuspořádaných párů (i,j). V každém páru zavážeme registry rovnicí

    x_i = −ζ^r x_j,   r ∈ Z/7.

Pak x_i⁷+x_j⁷=0. Tři vazby tedy přímo definují projektivní rovinu L_r ≅ P² ležící v téže X. To dokazují septic_pair_cancellation a septic_plane_equation jako polynomiální identity. Máme 15 párování a 7³=343 rovin v každém, celkem 5145 různých rovin. Příslušné fáze jsou cyklické exponenty rovnice X; neztotožňujeme je s fázemi jiného registru bez samostatného odvození.

## 3. Nezávislé určení racionální Hodgeovy báze

Srovnávací geometrie: standardní charakterový rozklad primitivní kohomologie Fermatových variet podle Ran–Shioda (viz [Notes on the Hodge conjecture for Fermat varieties, Theorem 2.1](https://www.cambridge.org/core/journals/experimental-results/article/notes-on-the-hodge-conjecture-for-fermat-varieties/214625A5A650A760059F9C06D92A196D)). Jednorozměrné komplexní směry indexují šestice α=(a₀,...,a₅), 1≤a_i≤6, se součtem 0 modulo 7. Racionální primitivní (2,2)-část odpovídá přesně těm, pro něž pro každý t=1,...,6 platí Σ_i (t a_i mod 7)=21. Její dimenze se tedy určuje nezávisle na dodaných rovinách.

Označíme b_j četnost zbytku j, Σ b_j=6. Pro t=1,2,3 vzniknou tři přesné lineární rovnice v b_j. Po odečtení střední hodnoty 7/2 mají soustavu ve třech rozdílech D=(b₁−b₆,b₂−b₅,b₃−b₄):

    [-5 -3 -1] D = 0
    [-3  1  5]
    [-1  5 -3]

Determinant je 196. Proto D=0. Obráceně každá dvojice opačných zbytků přispívá při libovolném jednotkovém násobiteli přesně sedmi, tedy Σ=21. Formálně septic_residue_balance dokazuje obě implikace pro celé četnosti. Tím je nezávislá Hodgeova podmínka ekvivalentní třem komplementárním párům. Nejde o definici Hodgeova prostoru pomocí algebraických cyklů.

Počet ze vzorců pro permutace multisetů je

    3·20 + 6·180 + 720 = 1860.

Přesný nezávislý výčet direct_septic.py prochází všech 6⁶=46656 šestic a ověřuje rovnost obou množin, nikoli pouze shodu jejich počtů. Komplexní h^{2,2}_prim je 4332; nelze je zaměňovat s dimenzí racionální Hodgeovy části 1860. Množina se dělí na 310 disjunktních Galoisových orbit po šesti.

## 4. Explicitní racionální cykly na X

Pro každou orbitu vybereme reprezentanta α a k němu párování (i_k,j_k) s a_{i_k}+a_{j_k}=7, k=1,2,3. Označme b=(a_{i₁},a_{i₂},a_{i₃}). Pro každý fázový registr r∈(Z/7)³ použijeme rovinu L_r z oddílu 2 a zavedeme šest skutečných celočíselných algebraických cyklů, j=0,...,5:

    C_{α,j}=Σ_r c(j−b·r) L_r,
    c(m)=6 při m=0 mod 7, jinak −1.

Koeficient je stopa Tr_{Q(ζ)/Q}(ζ^m), takže cyklus je definován jako celočíselná kombinace komplexních algebraických rovin a není potřeba, aby jednotlivé roviny byly definovány nad Q. Znaménko určuje orientovanou kompenzaci, nikoliv efektivitu cyklu.

Důkaz nezávislosti: pro dané párování se dvě roviny L_r a L_s protínají v dimenzi m−1, kde m je počet stejných fázových registrů. Pro dvě lineární roviny v hladké hypersurfě stupně 7 dává průsečíkový vzorec I(r−s)=(1−(−6)^m)/7, tj. 0,1,−5,31. Lze jej získat z excess intersection: pro průnik P^ν má svazek přebytku totální Chernovu třídu (1+h)^(ν+1)/(1+7h); jeho koeficient h^ν je (1−(−6)^(ν+1))/7.

Definujme nad K=Q(ζ) pomocný vektor P(b)=Σ_r ζ^(−b·r) cl(L_r). Změna souřadnic x_i↦ζ^{t_i}x_i posune fázové registry o t_{i_k}−t_{j_k}; P(b) tedy má charakter α (pro pullback opačný, což neovlivní orbitu). Součet jeho koeficientů je nula.

Pro všechny tři nenulové složky b dostáváme přímo z faktorizace průsečíkového jádra

    Σ_r ζ^(b·r) I(r) = (0−(−7)³)/7 = 49.

Každý ze tří jednorozměrných součtů charakteru je nula, zatímco součet s činitelem (1−7 δ_{r,0}) je −7. Proto P(b)·P(−b)=7³·49=7⁵=16807, tj. P(b) není nulový.

Racionální stopové cykly mají třídy

    cl(C_{α,j})=Σ_{t=1}^6 ζ^(tj) P(tb).

Pro jednu orbitu tvoří jejich matice průseků přesně 16807·(7I₆−J₆). Je kladně definitní, protože pro šest racionálních koeficientů x platí 7Σx_i²−(Σx_i)²=Σx_i²+Σ_{i<j}(x_i−x_j)²; to ověřuje septic_trace_gram_identity. Výpočet direct_septic.py nezávisle reprodukuje všech 36 položek matice přímými součty přes 343 rovin. Jiné trojice nenulových fází jsou pouze permutace registrů této matice. Různé orbity jsou navzájem ortogonální, protože průsečíkové párování je invariantní vůči skupině a páruje pouze opačné charaktery. Všechny stopové cykly mají nulový průsek s hyperrovinovou třídou h² (součet jejich koeficientů je nula).

Celkem tedy máme 310·6=1860 nezávislých primitivních tříd přímo na X a jednu další třídu h², součin dvou hyperrovin, jejíž vlastní průsek je 7. Celkový počet 1861 je přesně nezávisle určená dimenze racionálního Hodgeova prostoru. Pro tuto Fermatovu čtyřvarietu je Delignova rovnost v kodimenzi 2 doložena explicitní bází; ostatní kodimenze plynou ze standardních již použitých Lefschetzových vět.

Koeficienty 6 a −1 lze následně syntetizovat v prostoru algebraických cyklů existujícím native_algebraic_synthesis, po dvojicích. Kontrola používá čtyřtikovou inverzi (T⁴−I)⁻¹(u,v)=((-2u+3v)/4,(3u−4v)/8), a ověřuje přesně všechny čtyři kombinace těchto dvou koeficientů. Nativní syntéza zde navazuje na již nezávisle sestrojenou bázi, není použita jako předpoklad její úplnosti.

## 5. Rozsah a reprodukce

Tímto testem je geometrický návrh přímé konstrukce proveden na varietě, na kterou původní zdrojový součin jednoduše přenést nelze. Nejde o novou historickou větu o Fermatových varietách: platnost Hodgeovy domněnky pro Fermatovy variety prvočíselného stupně je známá (Ran, Shioda). Přínosem zde je explicitní stopová báze a její reprodukovatelná vazba na stávající registrové a nativní operace.

Pro libovolnou X je stávající registrová prezentace obecná; zde doložená nezávislá charakterová klasifikace a párování vyplývají ze symetrie konkrétní Fermatovy rovnice. Pro libovolné koeficienty X nebyla tato klasifikace odvozena. Tento krok nemění zadaný výrok a nepoužívá požadavek na dominantní zdrojovou varietu.

- Geometrické srovnání: charakterová dekompozice Ran–Shioda a standardní průsečíkový vzorec, text výše.
- Formální aritmetická vrstva: [DirectSeptic.lean](TASA/AppendixHodge/DirectSeptic.lean), původní register_polynomial_equation_iff a native_algebraic_synthesis.
- Přesná nezávislá reprodukce: python3 TASA/AppendixHodge/direct_septic.py
- Volitelný výstup úplných receptů pro 1861 cyklových tříd: python3 TASA/AppendixHodge/direct_septic.py --basis-json basis.json


## 6. Přímé oddělení komponent obecného průniku (navázání na Dotův návrh)

Tento krok nepoužívá Fermatovu symetrii ani zdrojovou varietu. Nechť X je hladká integrální projektivní varieta dimenze n a Z je její libovolná integrální podvarieta kodimenze k, 1 ≤ k ≤ n.

**Tvrzení.** Existuje k homogenních rovnic stejného stupně D na X, jejichž řádný průnik W má Z jako komponentu s násobností jedna. Ostatní komponenty s příslušnými násobnostmi tvoří efektivní reziduální cyklus R. Platí v Chowově grupě, a tedy v kohomologii,
```
[W] = [Z]+[R],
cl(Z)+cl(R)=D^k h^k.
```
První identita je rovnost cyklů; druhá je rovnost tříd, h = c₁(O_X(1)).

Důkaz: zvolme homogenní generátory ideálu Z v ambientním projektivním prostoru. Vynásobíme každý všemi monomy, které jej doplní na společný stupeň D. Společný nulový prostor na X se nezmění, protože v každé projektivní kartě je některá souřadnice nenulová. Navíc v místních kroužcích na X tyto doplněné rovnice stále generují ideál Z: stačí vybrat monom tvořený nenulovou kartovou souřadnicí. To je geometrické použití principu register_padding_iff; jednotlivé homogenní rovnice lze bezeztrátově zapsat pomocí register_polynomial_equation_iff.

Vybíráme postupně k lineárních kombinací doplněných rovnic. Před j-tým řezem mají komponenty průniku kodimenzi j−1 < k, a tedy žádná neleží celá v Z. Pro každou z nich je podmínka identického vymizení další rovnice vlastní lineární podmínkou na koeficienty. Současně u generického bodu Z vybereme další nezávislý obraz v m/m² regulárního lokálního kroužku O_{X,η_Z} dimenze k; doplněné generátory toto k-rozměrné konormální místo generují nad jeho reziduálním tělesem. Předchozí obrazy lze rozšířit, protože některý generátor není v jejich obalu; zakázané kombinace tvoří vlastní C-lineární podprostor. Konečnou sjednocenou množinu vlastních lineárních podprostorů lze nad C vynechat. Tak získáme řádný průnik a u generického bodu Z soustavu regulárních parametrů. Jeho místní průsečíková násobnost je délka podílu regulárního lokálního kroužku jeho maximálním ideálem, tedy jedna. Zbytek je efektivní R. Každý řez má třídu D h, odtud plyne uvedená kohomologická identita. Srovnávací geometrie: [Stacks Project, intersection multiplicities](https://stacks.math.columbia.edu/tag/0B01).

Tím lze — dovolíme-li všem homogenním registrovým řezům jejich skutečné ireducibilní komponenty s násobnostmi — přímo generovat všechny algebraické cykly na X bez pomocné variety a bez omezení na lineární roviny. V libovolném lineárním odečtu p, který zabíjí h^k, platí p(cl(Z)) = −p(cl(R)); informace o obou nenulových komponentách zůstává zachována. Pro samotné primitivní třídy se použije odpovídající Lefschetzův odečet již zastoupený ve stávající redukci. Toto tvrzení je o algebraických cyklech; samo neidentifikuje jejich obraz s nezávisle definovaným prostorem Hodgeových tříd.

### 6.1 Přesný nediagonální test stupně 7, kodimenze 2

V P⁵ uvažujme
```
F = Σ_{i=0}^5 x_i^7 + (x₄+x₅)x₀^6/2.
```
Varieta X=V(F) je hladká: při nulových všech derivacích je x₁=x₂=x₃=0. Pokud x₀=0, zmizí i x₄,x₅, což v projektivním prostoru není možné. Normalizujeme tedy x₀=1. Derivace podle x₄,x₅ vyžadují x₄^6=x₅^6=−1/14, tedy |x₄+x₅|<2. Derivace podle x₀ však vyžaduje x₄+x₅=−7/3, spor.

Při řezech x₀+x₁=0 a x₂+x₃=0 zbývá přesně
```
(x₄+x₅)(Q₆(x₄,x₅)+x₀^6/2)=0,
Q₆(c,d)=c⁶−c⁵d+c⁴d²−c³d³+c²d⁴−cd⁵+d⁶.
```
První komponentou je projektivní rovina L. Druhá komponenta R má stupeň 6 a je ireducibilní: Q₆ je součin šesti různých lineárních faktorů nad C, takže polynom v x₀ je Eisensteinův vzhledem k libovolnému jednomu z těchto faktorů. Proměnná x₂ je volná. Žádná pomocná varieta není použita.

Na této X platí
```
cl(L)+cl(R)=h²,
ρ_L=7cl(L)−h²,
ρ_R=7cl(R)−6h²=−ρ_L.
```
Protože h⁴=7 a cl(L)·h²=1, jsou ρ_L,ρ_R ortogonální k h²; na hladké hypersurfě v P⁵ je to v prostředním stupni ekvivalentní primitivitě (Lefschetzova věta o hyperrovinném řezu a Poincarého dualita). Vlastní průsek L je 31: ze sekvence normálních svazků je c(N_{L/X})=(1+h)^3/(1+7h) na L a koeficient h² je 3−21+49=31. Tedy
```
ρ_L²=49·31−14·1+7=1512 > 0.
```
Kompenzace je skutečně mezi dvěma nenulovými algebraickými primitivními třídami. Není pouze vynulováním jednoho odečtu a nevyžaduje Fermatovu čistě diagonální rovnici.

### 6.2 Výsledek etapy

Obecné odvození pokrývá generování skutečných algebraických cyklů komponentami k řezů. Registr, syntéza a historie už byly formalizovány. Nyní je jejich přímá kompozice s existující větou component_compensation zapsána jako native_component_return v AlgebraicHistory.lean; polynomiální identita z oddílu 6.1 jako septic_residual_factorization v DirectSeptic.lean. Geometrický důkaz existence řádných řezů, ireducibility, hladkosti a průsečíkových čísel je doložen výše, nikoli vydáván za novou formální deklaraci algebraické geometrie. Navržené komponentové generování dovoluje pracovat přímo na libovolné X. Větou o komponentách však nebyla doložena surjektivita cyklové mapy na primitivní Hodgeův prostor; takové tvrzení nelze vyvodit pouze z identity součtu komponent. Původní přesný výrok je nadále cílem, ne předpokladem.


## 7. Nezávislá Hodgeova podmínka a slučování komplementárních komponent

Následující srovnání nepožaduje variaci jako součást Clayova zadání. Zkoumá přímo, zda algebraické registrové vazby zachycují nezávislou Hodgeovu podmínku i při změně rovnic. Používáme klasickou periodovou teorii pouze jako kontrolní vrstvu.

### 7.1 Obecná komplementární faktorizace a lineární podmínka

Nechť X={F=0} je hladká hypersurfa stupně d v P^(2m+1), m≥1. Uvažujme skutečný prostřední cyklus Z, který je úplným průnikem v ambientním prostoru, s homogenními rovnicemi f₀,...,f_m stupňů e_i v rozmezí 1,...,d−1 a s přesnou vazbou

    F=Σ_i f_i g_i,   deg(g_i)=d−e_i.

Označme S=C[x₀,...,x_(2m+1)] a I=(f₀,g₀,...,f_m,g_m). Všechny tyto rovnice a jejich homogenní přírůstky mají již ověřený registrový zápis pomocí register_polynomial_equation_iff. Společný projektivní nulový bod všech f_i,g_i by byl singulárním bodem F, tedy neexistuje. I je úplný průnik 2m+2 kladně odstupňovaných polynomů.

Přesná lineární změna registrové vazby je

    δF = Σ_i (δf_i g_i + f_i δg_i).

Její obraz pro všechny přírůstky příslušných stupňů je přesně I_d. Na nezávislé Hodgeově straně poskytne Griffithsův / Villaflorův periodový výpočet reprezentant primitivní třídy Z jako nenulový skalární násobek P_Z=det Jac(f₀,g₀,...,f_m,g_m) v Jacobianově okruhu S/J_F. Tečný prostor Hodgeova lokusu této třídy ve stupni d je (J_F:P_Z)_d. Pro tento typ úplného průniku platí J_F:P_Z=I (viz [Villaflor, Thm. 1.1 a Cor. 8.2](https://arxiv.org/abs/1812.03964), [Kloosterman, Example 3.6](https://link.springer.com/article/10.1007/s12215-025-01307-4)). Dostáváme tedy přesnou rovnost obrazů:

    Im(δf,δg ↦ δF) = I_d = T_F V_[Z].

Jde o známou geometrickou větu v této třídě cyklů; zde je explicitně zapojena do registrové faktorizace. Rovnost tečných prostorů se zde také realizuje lokálně: omezíme parametrizaci (f,g)↦Σ f_i g_i na nezávislé směry jejího diferenciálu v daném bodě. Její lokální obraz je hladký podprostor odpovídající dimenzi I_d; v jeho okolí zůstávají f_i úplným průnikem a jejich třída je lokálně konstantní. Obraz proto leží v Hodgeově lokusu. Ten má stejnou tečnou dimenzi, a tedy je jeho germ v tomto bodě hladký a odpovídá tomuto lokálnímu obrazu. Souvisí to se známou variační Hodgeovou větou pro ambientní úplné průniky, nikoli s novým obecným důkazem Hodgeovy domněnky.

Hilbertova řada S/I dává přesnou kodimenzi tohoto lokusu jako

    [t^d] ∏_(i=0)^m (1+t+...+t^(e_i−1))(1+t+...+t^(d−e_i−1)).

Výměna libovolného e_i ↔ d−e_i zachovává vzorec. Zejména při řezu f₀=...=f_(m−1)=0 uvnitř X vzniknou dvě komplementární větve f_m=0 a g_m=0; jejich primitivní odečty jsou opačné (oddíl 6). Výměna f_m ↔ g_m mění přesně pořadí dvou řádků Jac(H), tedy P_R = −P_Z; přitom ideál I zůstává totožný. Proto i jejich nezávislé Hodgeovy lokusy mají tentýž lineární odečet. Znaménko vyplývá z orientace determinantové vazby, nikoli z uměle přiřazené fáze. Toto je konkrétní obecná vazba mezi kompenzací, komplementaritou stupňů a Hodgeovým prostorem.

### 7.2 Přesný test slučování větví (stupně 1+1 → 2)

Pro septickou čtyřvarietu (m=2,d=7) a komponentu ambientního typu (1,1,r) má uvedená řada tvar

    (1+t+...+t⁵)²(1+t+...+t^(r−1))(1+t+...+t^(6−r)).

Kodimenze pro r=1,2,3,4,5,6 jsou přesně 27,47,58,58,47,27. Tedy stupně 1↔6, 2↔5, 3↔4 mají stejný Hodgeův lineární odečet.

Na Fermatově X vybereme dvě roviny sdílející první dvě registrové párové vazby a lišící se třetí fází. Jejich sjednocení má typ (1,1,2) v P⁵: místo dvou oddělených třetích lineárních vazeb ξ a η použijeme jedinou vazbu

    (x₄−ξ x₅)(x₄−η x₅)=0,

kde ξ⁷=η⁷=−1 a ξ≠η. Tato sloučená komponenta je přesně úplný průnik; třída je součet tříd obou rovin. Při deformaci může kvadratická rovnice zůstat nerozložená — součet tříd se přitom zachová. Oddělené zachování obou rovin tedy nemá být vnucováno sloučené třídě.

Nezávislý výpočet rozdílu: Jacobianův okruh Fermatovy septiky je tensor tří binárních okruhů C[x,y]/(x⁶,y⁶). Pro jednu párovou fázi ξ má polynomiální reprezentant až na společnou konstantu tvar P_ξ = Σ_(l=0)^5 ξ^(l+1) x^(5−l)y^l (determinant Jac lineárního faktoru a komplementárního sextického faktoru). Násobení v binárním stupni c≤5 má vstupní dimenzi c+1 a výstupní 6−c; matice v monomických bázích má prvky ξ^(j−i+1), i=0,...,c a j=c,...,5. Je vnějším součinem dvou geometrických posloupností, tedy hodnosti jedna. Pro různé fáze jsou dvě vstupní, resp. výstupní posloupnosti nezávislé, kdykoli příslušná dimenze dosahuje alespoň dvou. Společná matice dvou samostatných podmínek má hodnost jedna pro c=0, jinak dvě. Matice součtu má hodnost jedna pro c=0 i c=5, jinak dvě. Ostatní dva binární bloky jsou společné a mají hodnost jedna.

Pro celkový stupeň sedm jsou počty bloků a+b+c=7, 0≤a,b,c≤5 pro c=0,...,5 rovny (4,5,6,6,4,3). Součet blokových hodností je tedy 50 pro samostatné zachování a 47 pro zachování součtu. Poslední hodnota se shoduje s nezávislou kodimenzí úplného průniku typu (1,1,2). Rozdíl 3 je odstraněn skutečným geometrickým sloučením fázových komponent, nikoli definicí Hodgeova prostoru ani vynucením další rovnice. Obě jednotlivé primitivní třídy jsou nezávislé (jejich průsečíková matice po celočíselné normalizaci má diagonálu 1512 a mimodiagonální položku −252).

Test je reprodukován v dřívějším direct_septic.py: spočítá Hilbertovy koeficienty, přesné blokové hodnosti a navíc je ověří nad F_29. Konečné těleso je regresní kontrola, důkaz hodností v charakteristice nula je uveden výše.

### 7.3 Vymezení výsledku vzhledem k původnímu zadání

Třída společné větve může zůstat Hodgeova i tam, kde oba původní algebraické komponenty nelze současně zachovat. Registrová konstrukce s jejich sloučením umí takovou změnu zachytit na úrovni výše popsaných skutečných úplných průniků. To přímo opravuje příliš úzkou strategii oddělených, neměnných komponent. Není z toho odvozeno, že libovolná racionální Hodgeova třída obecné variety má tuto polynomiální prezentaci; oddíl 6 se týkal komponent úplného průniku uvnitř X, nikoli tvrzení, že každá z nich je úplný průnik v ambientním prostoru. Všechny dosavadní Lean deklarace jsou ponechány beze změny. Tato etapa přidává matematické srovnání a přesný reprodukční test, nikoli další abstraktní kompenzační větu.


## 8. Přímý nativní kvadratický registr jako cyklus mimo ambientní úplné průniky

Tento test zkoumá skutečné omezení oddílu 7, nikoli novou podmínku Delignova výroku. Zvolíme velmi obecnou hladkou kubickou čtyřvarietu X z Hassettova lokusu C20 s Veroneseho plochou V. Nezávislé srovnávací výsledky o Hodgeově struktuře říkají, že V existuje a prostor racionálních Hodgeových tříd u velmi obecné X v tomto lokusu má dimenzi dva. Viz [Hassett, Special cubic fourfolds, §4.1](https://www.math.brown.edu/bhassett/papers/cubics/cubiclong.pdf) a [Lai–Oguiso–Tanimoto, New rational cubic fourfolds, §2](https://content.algebraicgeometry.nl/2023-4/2023-4-014.pdf).

### 8.1 Vlastní registrová konstrukce

Veroneseho plocha je přesně projektivní kvadratický registr již formalizovaný v ProjectiveRegisters.lean pro tři vstupní souřadnice (a,b,c):

    [a:b:c] ↦ [a²:ab:b²:bc:c²:ca].

Šest výstupů tvoří symetrický registr Y = x xᵀ. Věty quadratic_register_compatible a quadratic_projective_presentation dokazují obě implikace pro nenulový projektivní registr; quadratic_register_tick je přímo specializací původní W16_shift_product. Jde tedy o konkrétní existující nativní konstrukci, nikoli dodatečný geometrický generátor.

V souřadnicích x₀,...,x₅ jsou kvadratické vazby (minory symetrické rank-one matice)

    q₀=x₀x₂−x₁²,  q₁=x₀x₄−x₅²,  q₂=x₂x₄−x₃²,
    q₃=x₀x₃−x₁x₅, q₄=x₁x₃−x₂x₅, q₅=x₁x₄−x₃x₅.

Jsou ekvivalentní kompatibilním vztahům v uvedeném registru nad C. Generují homogenní ideál V. Kubické rovnice obsahující V jsou právě

    F=Σ_(i=0)^5 L_i q_i,

kde L_i jsou lineární. Každý člen i jeho součet lze registrovat existující větou register_polynomial_equation_iff. Žádné f:Y→X ze zdrojové variety nepoužíváme.

### 8.2 Úplná algebraická báze v tomto nezávisle určeném prostoru

Nechť h je hyperrovinová třída na X a v=cl(V). Platí h⁴=3 a v h²=4. Na V≅P² je h=2l, kde l je hyperrovinová třída P². Z normálních sekvencí

    c(N_(V/X)) = (1+2l)^6 / ((1+l)^3 (1+6l))
              = 1+3l+12l²

plyne v²=12. Gramova matice (h²,v) je tedy [[3,4],[4,12]] s determinantem 20. Jelikož nezávisle určený racionální Hodgeův prostor velmi obecné X v C20 má dimenzi dva, jde o úplnou algebraickou bázi. Primitivní třídu reprezentuje nativně sestavitelný cyklus 3[V]−4[H²], její vlastní průsek je 60.

Odtud zároveň bez dalšího geometrického předpokladu vyplývá, že taková X neobsahuje rovinu. Kdyby její třída byla a h²+b v, a,b∈Q, vyžadovaly by průsečíky roviny 3a+4b=1 a 3a²+8ab+12b²=3. Následně 1+20b²=9, tj. b²=2/5, což není čtverec racionálního čísla. (V opačném případě by exponent prvočísla 5 v prvočíselném rozkladu čtverce byl lichý.)

**Přesné omezení oddílu 7:** žádný ambientní úplný průnik na takové kubice nemůže mít nenulovou primitivní třídu. Je-li Z dán třemi kladně odstupňovanými f_i a je F=Σ f_i g_i, pak nenulový konstantní g_i dovolí nahradit příslušnou f_i samotnou F; Z je pak úplným průnikem dvou hypersurf přímo na X a jeho třída je násobkem h². Není-li žádný g_i nenulová konstanta, hladkost vyloučí nulový g_i: jinak nejvýše pět kladně odstupňovaných rovnic f_i a nenulových g_i má společný projektivní nulový bod a tento bod by byl singulární na X. Všechny f_i,g_i mají tedy kladné stupně se součtem 3, a z každé dvojice lze vybrat lineární faktor. Jejich společný nulový prostor je obsažen v X a obsahuje projektivní rovinu, spor. Proto u těchto X nemohou samotné ambientní úplné průniky vytvořit výše doložený nenulový směr. To je překážka zvolené úzké metody, nikoli Hodgeovy domněnky nebo obecného komponentového principu.

### 8.3 Skutečný reziduální cyklus a obecnější registr

Použijeme dva obecné kvadratické řezy Q₁,Q₂ ze span(q₀,...,q₅), které podle oddílu 6 vyříznou V s násobností jedna. Jejich průnik W na X má třídu 4h² a skutečný zbytek R stupně 8:

    [W]=[V]+[R],
    cl(R)=4h²−v,
    3cl(R)−8h²=−(3v−4h²).

Nový primitivní směr má přesně tvar nativního komponentového návratu z AlgebraicHistory.lean. Takto je překážka ambientního úplného průniku pro tuto rodinu překonána skutečnou syzygiovou registrovou prezentací, nikoli přidáním roviny nebo cizího zdroje.

### 8.4 Nezávislá podmínka změny registrových rovnic

Pro pevný V má prostor kubik rozměr 56 a jejich omezení na V je surjektivní na stupeň šest v proměnných a,b,c (všechny sextické monomy jsou součiny tří kvadratických monomů), tedy má obraz rozměr 28 a jádro rozměr 28. Změnu samotného V přímo zachytí změna šesti kvadratických souřadnic δx_i=Σ_j A_ij x_j. Po dosazení registru vzniká ve stupni šest přesná lineární matice

    A ↦ Σ_(i,j) A_ij (∂F/∂x_i)|_V · x_j|_V.

Má 28 řádků a 36 sloupců. Devět lineárně nezávislých infinitesimálních změn parametrů GL₃ působících na Sym² leží v jejím jádru: pouze přeparametrizují V. Hodnost je tedy nejvýše 27 v charakteristice nula. Pro konkrétní celočíselnou volbu koeficientů L_i (matice M v direct_septic.py) vychází hodnost přesně 27 nad F_101; nenulový minor dává dolní mez i v charakteristice nula. Horní a dolní mez se shodují, a proto je hodnost obecně 27 na neprázdné otevřené podmnožině prostoru těchto kubik. Zvolený koeficientový bod je svědkem hodnosti; samostatnou hladkost tohoto konkrétního bodu netvrdíme. Neprázdná otevřená množina hladkých kubik obsahujících V existuje dle citovaných geometrických výsledků, obě otevřené množiny se protínají.

Obraz variace kubiky obsahující pohyblivý V má rozměr 28+27=55 v afinním prostoru kubik rozměru 56. Shoduje se s nezávislou kodimenzí jedna Hodgeova lokusu C20 (v jeho obecném hladkém bodě). Výpočet přesné matice a Gramovy konstanty se reprodukuje ve stávajícím direct_septic.py; není to heuristická numerická aproximace ani nová deklarace Lean.

### 8.5 Uzávěr provedeného testu

Podařilo se přímo odstranit konkrétní omezení předchozího kroku: i když žádný ambientní úplný průnik nenese potřebnou primitivní třídu, existující nativní kvadratický registr poskytuje úplnou algebraickou bázi v nezávisle určeném Hodgeově prostoru velmi obecné X v C20. Toto využívá známé geometrické určení C20, nikoli novou obecnou Hodgeovu větu. Výsledek nevyžaduje nové pomocné deklarace, ale ani neodvozuje univerzální pokrytí všech Hodgeových prostorů: k tomu by musela být prokázána přímá realizace nezávisle daných primitivních tříd obecné X, nikoli pouze další příklad nebo algebraická identita. Původní cíl podle all_degrees_primitive_iff tak zůstává stejný, bez nových požadavků na metodu.
