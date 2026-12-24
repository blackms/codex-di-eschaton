# Il margine di un picosecondo

*Quaderno di cinematica locale · [Codex di Eschaton, capitolo X](../Codex_di_Eschaton.md#c10) · [Dimostrazioni in Lean](../Eschaton/Rientro.lean)*

Sul foglio di rientro sono scritti tre numeri. Sessanta micrometri verso la finestra, ottanta lungo la parete e duecentoquaranta verso l’alto. Accanto, una mano ha aggiunto «errore massimo quaranta micrometri». In fondo alla pagina qualcuno ha arrotondato il cammino della luce a tre decimi di millimetro.

Per decidere se firmare quel foglio ci serviranno proprio le cifre che ha tolto.

## 1. I due eventi nella stanza

Si scelga un punto di riferimento sulla sagoma di chi parte. Indichiamo con $\varepsilon$ l’intervallo sull’orologio della stanza fra la partenza e il rientro, con $\mathbf v=(x,y,z)$ lo spostamento del punto lungo tre assi ortogonali. Qui $\mathbf v$ ha le dimensioni di una lunghezza. Usiamo $s=c\varepsilon$ per esprimere anche il tempo in metri.

Lavoriamo nel modello piatto di Minkowski con segnatura $(-,+,+,+)$. Posti

$$
d=\lVert\mathbf v\rVert=\sqrt{x^2+y^2+z^2},
\qquad I(s,\mathbf v)=-s^2+d^2,
$$

il rientro è strettamente nel futuro temporale della partenza quando

$$
s>0\quad\land\quad I(s,\mathbf v)<0
\quad\Longleftrightarrow\quad d<s.
$$

Infatti, per $s>0$, la differenza $s^2-d^2$ ha il segno di $s-d$, essendo $s+d$ positivo. Nel verso opposto $d<s$ implica già $s>0$. Il segno del solo intervallo non distingue un ritorno futuro da uno passato.

Sul bordo $s=d>0$ la separazione è di tipo luce. La norma del transito ordinario richiede una separazione di tipo tempo ed esclude il bordo. Questo è un vincolo sui due eventi in casa. Quale percorso abbia seguito il viaggiatore fra i due resta una questione distinta.

## 2. Quanto può sbagliare l’ancoraggio

La posizione effettiva può differire dalla previsione di un vettore $\mathbf e$. Si supponga fisso l’intervallo e si ammetta come errore qualunque punto della palla chiusa di raggio $\rho\geq0$. La garanzia richiesta è

$$
G(s,\mathbf v,\rho)
\iff
\forall\mathbf e\in\mathbb R^3,\quad
\lVert\mathbf e\rVert\leq\rho\quad\Longrightarrow\quad
\lVert\mathbf v+\mathbf e\rVert<s.
$$

**Soglia necessaria e sufficiente.** Per $c>0$ si ha

$$
\boxed{G(c\varepsilon,\mathbf v,\rho)
\iff
\varepsilon>\frac{\lVert\mathbf v\rVert+\rho}{c}}.
$$

**Perché basta.** In tre dimensioni l’identità di Lagrange dà

$$
\lVert\mathbf v\rVert^2\lVert\mathbf e\rVert^2-
(\mathbf v\cdot\mathbf e)^2
=\sum_{1\leq i<j\leq 3}(v_i e_j-v_j e_i)^2\geq0.
$$

Quindi $\mathbf v\cdot\mathbf e\leq d\lVert\mathbf e\rVert$. Sviluppando il quadrato della norma della somma e prendendo la radice non negativa si ottiene

$$
\lVert\mathbf v+\mathbf e\rVert\leq d+\lVert\mathbf e\rVert\leq d+\rho.
$$

**Perché occorre.** Se $d>0$, l’errore $\mathbf e=(\rho/d)\mathbf v$ è ammesso e porta il punto esattamente alla distanza $d+\rho$. Se $d=0$ basta scegliere $\mathbf e=(\rho,0,0)$. In entrambi i casi il limite superiore viene raggiunto. Anche l’uguaglianza $d+\rho=s$ lascia quindi un errore possibile fuori dal cono aperto.

**Lettura di una specifica.** Si verifichi se sul foglio l’errore è riferito alla distanza totale o a ciascun asse. Tre errori simultanei di ampiezza $h$ possono produrre una distanza $\sqrt{3}h$. La sfera di quel raggio contiene il cubo degli errori per asse. Usarla dà un controllo sufficiente, talvolta più severo del necessario. Una deviazione standard, da sola, lascia aperta la possibilità di errori oltre quella distanza.

## 3. Il foglio vicino alla finestra

Adottiamo per il calcolo il valore esatto di $c$ nel Sistema internazionale. I conti seguenti usano secondi e metri prima della conversione finale.

$$
c=299792458\thinspace{}\mathrm{m/s},
\qquad
c\cdot10^{-12}\thinspace{}\mathrm{s}
=299{,}792458\thinspace{}\mu\mathrm m.
$$

Per il riferimento descritto in apertura,

$$
d=\sqrt{60^2+80^2+240^2}\thinspace{}\mu\mathrm m
=260\thinspace{}\mu\mathrm m.
$$

Resta un margine di $39{,}792458\thinspace{}\mu\mathrm m$. Il raggio dichiarato deve essere strettamente inferiore a questo valore.

| Errore massimo totale in micrometri | Distanza nel caso peggiore in micrometri | Esito |
| --- | --- | --- |
| 39 | 299 | Tutti gli errori ammessi lasciano il punto nel futuro temporale |
| 39,792458 | 299,792458 | L’errore allineato raggiunge il bordo |
| 40 | 300 | L’errore allineato supera il bordo di 0,207542 micrometri |

Si può mostrare a chi ha compilato il foglio uno scarto preciso che impedisce di firmarlo. Basta moltiplicare ciascuna delle tre componenti nominali per $2/13$ e aggiungere i risultati alle letture iniziali. Si è prodotto un errore di quaranta micrometri, esattamente nella direzione più sfavorevole. Un errore diverso della stessa ampiezza potrebbe lasciare il rientro all’interno del cono.

## 4. Due intervalli consecutivi

Per due spostamenti nello stesso riferimento inerziale, se $\lVert\mathbf u\rVert<s$ e $\lVert\mathbf v\rVert<t$, allora

$$
\lVert\mathbf u+\mathbf v\rVert
\leq\lVert\mathbf u\rVert+\lVert\mathbf v\rVert<s+t.
$$

La proprietà si conserva anche sommando le tolleranze. Per raggi non negativi

$$
G(s,\mathbf u,\rho)\land G(t,\mathbf v,\sigma)
\quad\Longrightarrow\quad
G(s+t,\mathbf u+\mathbf v,\rho+\sigma).
$$

Infatti $\lVert\mathbf u+\mathbf v\rVert+\rho+\sigma$ è al più la somma delle due distanze massime, ciascuna sotto il proprio limite. La deduzione resta valida anche se i due errori si somigliano per un difetto dello stesso strumento. Non richiede indipendenza statistica.

Questa somma si può fare nella stanza. La durata trascorsa nel mondo visitato si annota invece nel registro del tempo proprio. Aggiungerla a $\varepsilon$ per allargare il margine di casa confonderebbe le due colonne.

## 5. Che cosa vedrebbe un osservatore in moto

Consideriamo un cambio di riferimento inerziale lungo il primo asse. Per una velocità relativa $V$ con $|V|<c$, si usano $\beta=V/c$, $a=1/\sqrt{1-\beta^2}$ e $b=a\beta$. Nella dimostrazione bastano $a>0$ e $a^2-b^2=1$.

$$
s'=as-bx,\qquad x'=ax-bs,\qquad y'=y,\qquad z'=z.
$$

Sviluppando i quadrati si cancellano i termini misti.

$$
-(s')^2+(x')^2=(a^2-b^2)(-s^2+x^2)=-s^2+x^2.
$$

Resta da controllare il verso del tempo. Da $a>|b|$ e $s>\lVert\mathbf v\rVert\geq|x|$ segue

$$
2s'=(a+b)(s-x)+(a-b)(s+x)>0.
$$

Quindi ogni rientro ammesso nel primo riferimento resta nel futuro temporale anche nel secondo. Per confrontare una famiglia di errori si trasformi ciascun evento ammesso. La stessa trasformazione che cambia $x$ cambia anche $s$. Una palla di errori a tempo fissato nella stanza in generale comprende tempi diversi per l’osservatore in moto.

## 6. Dove finisce il calcolo

La formula è esatta nello spaziotempo piatto e per vettori in uno stesso spazio tangente lorentziano. Applicarla a eventi separati in una stanza curva è un’approssimazione locale. In coordinate normali di Fermi attorno a una geodetica, la curvatura introduce correzioni già al secondo ordine nelle coordinate spaziali. Una stanza accelerata o rotante richiede inoltre di specificare il moto del riferimento. Se l’effetto delle correzioni è confrontabile con il margine, il conto piatto lascia il caso aperto.

L’esistenza del taglio tridimensionale, il suo costo in mana e la sutura conservativa sono ipotesi distinte del Codex. Il controllo di un punto non assicura il riallineamento dell’intera sagoma. Per i cicli che coinvolgono trasmissioni fra mondi occorre inoltre consultare il [quaderno di causalità globale](Causalita.md).

### Mappa delle dimostrazioni

I nomi del [modulo Lean](../Eschaton/Rientro.lean) appartengono a `Eschaton.Rientro`. Le grandezze sono reali. I numeri dell’esempio sono espressi mediante interi e frazioni esatte.

| Passaggio | Dichiarazioni |
| --- | --- |
| Norma sulle tre componenti | `quadrato_nonneg`, `norma_nonneg`, `norma_sq`, `norma_scala` |
| Identità di Lagrange e limite superiore | `lagrange`, `prodotto_le`, `triangolare` |
| Errore che realizza il massimo | `errore_estremo` |
| Segno dell’intervallo e soglia esatta | `futuro_iff_intervallo`, `garantito_iff`, `soglia_tempo` |
| Composizione con e senza errori | `futuro_somma`, `garantito_somma` |
| Intervallo e orientamento nel cambio di riferimento | `intervallo_boost`, `futuro_boost` |
| Un picosecondo e le due tolleranze | `luce_un_ps`, `norma_scarto`, `margine_canonico`, `due_tolleranze` |

### Letture di fisica e metrologia

- Bureau international des poids et mesures, [*SI base unit, metre*](https://www.bipm.org/en/si-base-units/metre). Definizione del metro mediante il valore esatto della velocità della luce nel vuoto.
- E. Minguzzi, [*Lorentzian causality theory*](https://link.springer.com/article/10.1007/s41114-019-0019-x), *Living Reviews in Relativity* **22**, 3 (2019). Per la distinzione fra futuro cronologico, futuro causale e proprietà globali dello spaziotempo.
- A. C. Gutiérrez-Piñeres, [*Fermi-normal coordinates for the Newtonian approximation of gravity*](https://arxiv.org/abs/2211.12780), [*Physica Scripta* **99**, 015202](https://doi.org/10.1088/1402-4896/ad0fc7). Un esempio esplicito di calcolo della metrica al secondo ordine attorno a una geodetica radiale in campo debole.
