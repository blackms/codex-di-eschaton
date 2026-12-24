# La sutura di due sezioni spaziali

[Capitolo IX · Adiacenza](../Codex_di_Eschaton.md#c09) · [Capitolo X · Il transito](../Codex_di_Eschaton.md#c10) · [Dimostrazioni Lean](../Eschaton/Sutura.lean)

Due stanze hanno le stesse distanze interne all’istante scelto per il raccordo. Nella prima, durante il breve intervallo che precede il taglio, le pareti si allontanano fra loro. Nella seconda, subito dopo, restano alla stessa distanza. Se le pareti seguono le normali alla sezione, i due rilievi possono concordare su tutte le lunghezze e rivelare una discontinuità nella loro variazione.

**Prima verifica.** Identificate i punti dei due intorni. Confrontate le metriche indotte mediante la stessa identificazione. Se non coincidono, fermate il calcolo. Scegliere separatamente una base ortonormale in ogni stanza farebbe apparire entrambe le matrici uguali all’identità perfino in assenza di un’isometria fra gli intorni.

## Il segno della giunzione

Usiamo la relatività generale in quattro dimensioni con segnatura $(-,+,+,+)$. Supponiamo una giunzione regolare a tratti, con metrica continua e derivate prime dotate di limiti dai due lati. La normale unitaria $n$ punta dal lato meno al lato più su entrambi i lembi. Scriviamo $\epsilon=g(n,n)$, $[A]=A^+-A^-$ e, per vettori tangenti $e_a$,

$$
K_{ab}=g(\nabla_{e_a} n,e_b),\qquad X_{ab}=[K_{ab}],\qquad t=h^{ab}X_{ab}.
$$

Con questa convenzione la relazione di Lanczos per uno strato sottile [1, 2] è

$$
\kappa S_{ab}=-\epsilon(X_{ab}-t h_{ab}),\qquad \kappa=\frac{8\pi G}{c^4}.
$$

$S_{ab}$ è il coefficiente tangente della parte del tensore energia-impulso concentrata sulla giunzione, con delta riferita alla coordinata normale propria. Il simbolo $\epsilon$ indica qui un segno, distinto dall’intervallo di ritorno del capitolo X.

La sezione del taglio è **spaziale**. La sua normale è temporale, $\epsilon=-1$, e la metrica indotta $h$ è positiva definita. Per una parete che perdura nel tempo l’ipersuperficie è invece temporale, $\epsilon=+1$, e la metrica indotta è lorentziana. Le stime euclidee che seguono valgono soltanto nel primo caso. Una superficie nulla richiede un altro formalismo [2].

## Le sei componenti del salto

Fissiamo nel punto una base ortonormale comune. Con $I$ indichiamo l’identità e con $Y=\kappa S$ la tensione ridotta. La mappa di giunzione e la sua inversa sono

$$
Y=X-tI,\qquad \operatorname{tr}Y=-2t,\qquad
X=Y-\frac{\operatorname{tr}Y}{2}I.
$$

Basta prendere la traccia della prima equazione, ricordando che $\operatorname{tr}I=3$, e sostituire il risultato. Una tensione ridotta assegnata determina un unico salto. In particolare lo strato scompare esattamente quando le curvature estrinseche coincidono.

La parte senza traccia $D=X-(t/3)I$ resta invariata nel passaggio a $Y$. La parte isotropa cambia segno e raddoppia in modulo. Per misurare entrambe usiamo il quadrato della norma di Frobenius

$$
q(X)=X_{11}^2+X_{22}^2+X_{33}^2+2(X_{12}^2+X_{13}^2+X_{23}^2).
$$

Ogni componente fuori diagonale occupa due posizioni. Poiché $D$ ha traccia nulla, il termine misto con $I$ si annulla. Segue

$$
q(X)=q(D)+\frac{t^2}{3},\qquad
q(Y)=q(D)+\frac{4t^2}{3}=q(X)+t^2.
$$

Quindi $\lVert X\rVert_F\leq\lVert Y\rVert_F\leq 2\lVert X\rVert_F$. L’estremo inferiore si raggiunge per $t=0$, quello superiore per $D=0$. Entrambi sono esatti. Per ottenere la norma di $S$ si divide quella di $Y$ per $\kappa$. Nessuna delle due norme rappresenta da sola un’energia.

## Una prova di disponibilità del mana

**Ipotesi di gioco.** Dividiamo il raccordo in celle. A ciascuna assegniamo un salto rappresentativo $X_i$ e un peso positivo $a_i$ che incorpora volume e taratura. Se le curvature sono in metri inversi, l’unità dei pesi è $\mathrm{JA}\cdot\mathrm{m}^2$. Sia $C_0\geq0$ il costo di base. Proponiamo il conto

$$
B=\sum_i a_i q(X_i),\qquad
C=C_0+\sum_i a_i q(Y_i)=C_0+B+\sum_i a_i t_i^2.
$$

Con disponibilità $M$, basta confrontare $M$ con due soglie.

| Disponibilità | Verdetto sul solo costo |
| --- | --- |
| $M<C_0+B$ | Insufficiente per qualunque traccia |
| $C_0+B\leq M<C_0+4B$ | Calcolare se $\sum_i a_i t_i^2\leq M-C_0-B$ |
| $M\geq C_0+4B$ | Sufficiente per qualunque traccia compatibile con i salti misurati |

**Esempio.** Una cella, peso unitario, costo di base 2 JA, disponibilità 8 JA. Riportiamo le componenti nell’ordine $11,22,33,12,13,23$ in metri inversi.

| Salto | $q(X)$ | Traccia | $q(Y)$ | Costo |
| --- | --- | --- | --- | --- |
| $(0,0,0,1,1,1)$ | 6 | 0 | 6 | 8 JA |
| $(1,1,2,0,0,0)$ | 6 | 4 | 22 | 24 JA |

Chi registrasse soltanto $q(X)$ assegnerebbe alle due stanze lo stesso preventivo. La seconda eccede la disponibilità di 16 JA.

Restano da verificare la taratura, la sensibilità alla suddivisione in celle e i requisiti di adiacenza e causalità. Il calcolo locale presuppone geometrie assegnate. Non dimostra l’esistenza di uno spaziotempo globale che le raccordi o la fattibilità fisica di un portale. Anche il passaggio a teorie gravitazionali diverse può modificare le condizioni di giunzione [3].

## Verifica formale

Il modulo [Sutura.lean](../Eschaton/Sutura.lean) formalizza l’algebra sulle sei componenti reali e la somma finita dei costi nel namespace `Eschaton.Sutura`. Assume la relazione geometrica iniziale.

| Risultato | Teoremi |
| --- | --- |
| Traccia e parte anisotropa | `traccia_deviatore`, `traccia_tensione`, `deviatore_invariato` |
| Inversione e assenza di strato | `inversa_sinistra`, `inversa_destra`, `soluzione_unica`, `senza_strato_iff` |
| Norma e casi di uguaglianza | `q_nonneg`, `q_zero_iff`, `scomposizione`, `q_tensione`, `stima_quadratica`, `stima_norma`, `estremi` |
| Costo e decisione | `costo_esatto`, `costo_base_iff`, `costo_stime`, `ammissibile_iff`, `necessario`, `sufficiente`, `due_celle` |

## Fonti di fisica

1. W. Israel, [Singular hypersurfaces and thin shells in general relativity](https://doi.org/10.1007/BF02710419) (1966), con [errata corrige](https://doi.org/10.1007/BF02712210) (1967).
2. B. Racskó, [Variational formalism for generic shells in general relativity](https://doi.org/10.1088/1361-6382/ac38d2) (2022). [Equazioni 24–28](https://arxiv.org/pdf/2203.03049#page=10) e [87–88](https://arxiv.org/pdf/2203.03049#page=22) per il segno e il caso nullo.
3. J. M. M. Senovilla, [Junction Conditions for General Gravitational Theories](https://arxiv.org/pdf/2603.04645#page=8), preprint (2026), sezioni 3.3–3.4.
