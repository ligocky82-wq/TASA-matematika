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
