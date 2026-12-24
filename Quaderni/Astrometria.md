# Astrometria · La stella che si avvicinò dopo il collaudo

[Capitolo I · Misure](../Codex_di_Eschaton.md#c01) · [IV · Astronomia](../Codex_di_Eschaton.md#c04) · [VII · AXIOM](../Codex_di_Eschaton.md#c07) · [Dimostrazioni Lean](../Eschaton/Astrometria.lean)

«Siamo pronti a riaprire l’osservatorio. Manca solo la firma.»

La responsabile del collaudo di AXIOM posa due carte sul pavimento appena ricresciuto. Su entrambe la stessa stella percorre due centesimi di secondo d’arco per intervallo. Sulla prima dista venti parsec, sulla seconda dieci. Chiede di rivedere le immagini intere. Nel ritaglio che le hanno consegnato manca il quasar all’angolo del campo.

## Tre osservazioni lungo la stessa direzione

**Geometria.** Per piccoli angoli, la parallasse $p$ in secondi d’arco su una base di un’unità astronomica corrisponde a una distanza $d$ in parsec data da $d\simeq 1/p$. Il capitolo IV usa lo spostamento complessivo su due unità astronomiche. Per una stella a dieci parsec si misurano quindi $0{,}20$ secondi d’arco fra gli estremi, con $p=0{,}10$.

**Riduzione matematica.** Si proiettino le osservazioni sullo stesso asse del piano tangente al cielo. Scegliamo tre epoche equidistanti $t=-1,0,1$. Il fattore noto $P_t$ contiene lo spostamento trasversale dell’osservatore in unità astronomiche con il segno della proiezione apparente. Siano $x$ la posizione all’epoca centrale al netto della parallasse, $m$ il moto proprio uniforme per intervallo e $z_t$ lo scarto strumentale. La lettura prevista è

$$
y_t=x+mt+pP_t+z_t.
$$

Con letture calibrate, $z_t=0$. Per ogni terna definiamo $D(v)=v_{-1}-2v_0+v_1$. La costante e il termine lineare scompaiono. Rimane $D(y)=pD(P)$. Se $D(P)\neq0$ si recuperano tutti i parametri.

$$
p=\frac{D(y)}{D(P)},\qquad x=y_0-pP_0,\qquad
m=\frac{y_1-y_{-1}-p(P_1-P_{-1})}{2}.
$$

**Quando fallisce la misura.** Lungo una traiettoria con $P=(-1,0,1)$, la stella si sposta apparentemente di $m+p$ per intervallo. Le coppie $(m,p)=(0{,}02,0{,}10)$ e $(0{,}07,0{,}05)$ producono le stesse letture a parità di $x$. In generale, quando $D(P)=0$, a ogni variazione di parallasse si possono opporre variazioni di posizione e moto che salvano tutte e tre le misure.

## Il quasar nell’angolo

**Ipotesi di bordo.** Si immagini che AXIOM compia un percorso con $P=(1,-1,1)$. Le due posizioni estreme distano due unità astronomiche lungo la proiezione. La base viene dal viaggio della nave. Il pavimento potrebbe inclinarsi a ogni cambio di assetto introducendo un errore $z_t=bP_t$. In tal caso la parallasse apparente diventa $p+b$ per qualunque itinerario.

Si consegni alla squadra prima la riga della stella, poi quella del quasar. Le letture simulate sono in secondi d’arco, rispetto a origini convenzionali distinte.

| Sorgente | Prima epoca | Epoca centrale | Ultima epoca |
| --- | --- | --- | --- |
| Stella | 0,08 | −0,10 | 0,12 |
| Quasar | 0,05 | −0,05 | 0,05 |
| Differenza | 0,03 | −0,05 | 0,07 |

Per la stella si trova $D(y)=0{,}40$ e $D(P)=4$. Si leggerebbero dieci parsec. Nel modello il quasar ha parallasse e moto trascurabili. Supponendo uguali il fattore geometrico e lo scarto strumentale per le due sorgenti vicine sulla carta, sottrarre le righe elimina qualunque scarto comune. Si ottiene $0{,}20/4=0{,}05$ e dunque **venti parsec**. Se il riferimento ha parallasse nota diversa da zero, occorre aggiungerla al risultato differenziale.

Prima di firmare il collaudo si ripeta il confronto con sorgenti distribuite sul campo. Un errore che varia da un angolo all’altro può sopravvivere alla sottrazione. Per attribuirlo al pavimento si misuri anche l’inclinazione dei sostegni.

## Quanto vale una base più lunga

Se ogni lettura finale ha un errore residuo $|e_t|\leq\varepsilon$, la somma dei valori assoluti dei coefficienti di $D$ vale quattro. Per lo stimatore $\hat p$ segue

$$
|\hat p-p|=\frac{|D(e)|}{|D(P)|}\leq\frac{4\varepsilon}{|D(P)|}=\delta.
$$

La terna $(\varepsilon,-\varepsilon,\varepsilon)$ raggiunge il limite. Con $|P_t|\leq R$ e $R>0$, la sequenza $(R,-R,R)$ realizza il massimo $|D(P)|=4R$. Raddoppiare $R$ dimezza il peggior errore in questa configurazione. Il limite riguarda la geometria disponibile e prescinde dai costi di navigazione.

Per $\hat p>\delta$, nel modello inverso l’intervallo di distanza è

$$
\frac{1}{\hat p+\delta}\leq d\leq\frac{1}{\hat p-\delta}.
$$

Se l’intervallo di parallasse include zero e valori positivi, sono compatibili distanze arbitrariamente grandi. Questo è un limite deterministico. Per usarlo dopo la sottrazione, $\varepsilon$ deve includere l’errore di entrambe le letture.

## Confronti con le osservazioni reali

- Lindegren e collaboratori, [soluzione astrometrica Gaia EDR3](https://arxiv.org/abs/2012.03380), *A&A* **649**, A2 (2021). Gaia combina molte scansioni con calibrazioni strumentali e stime di posizione, parallasse e moto proprio.
- Butkevich e collaboratori, [variazioni dell’angolo di base](https://arxiv.org/abs/1704.04786), *A&A* **603**, A45 (2017). Nel limite di campi infinitesimi alcune perturbazioni imitano uno spostamento globale delle parallassi. Il termine $bP_t$ illustra questa ambiguità con una geometria semplificata.
- Ding e collaboratori, [verifica sulle stelle brillanti di Gaia DR3](https://doi.org/10.3847/1538-3881/adba44), *AJ* **169**, 211 (2025). Le parallassi orbitali di sistemi binari offrono un controllo esterno. Il moto orbitale richiede particolare attenzione.

## Verifica formale

In `Eschaton.Astrometria` le identità sono esatte per il modello scalare. L’approssimazione a piccoli angoli, la stabilità del riferimento e il comportamento del pavimento restano ipotesi fisiche da controllare.

| Risultato | Teoremi |
| --- | --- |
| Separazione di posizione, moto e parallasse | `bend_scan`, `estimate_exact`, `recover_exact`, `affine_ambiguity`, `scan_injective_iff` |
| Errore strumentale e confronto fra sorgenti | `instrument_ambiguity`, `two_distances`, `differential`, `calibrated`, `deck_observations` |
| Propagazione e raggiungibilità del limite | `bend_bound`, `estimate_error`, `error_bound`, `error_attained` |
| Scelta della base e intervallo di distanza | `alternate_bounded`, `bend_alternate`, `optimal_baseline`, `distance_interval`, `unbounded_distance` |
