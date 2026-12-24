# Il campo di mana e il lavoro di un incantesimo

[II · Mana](../Codex_di_Eschaton.md#c02) · [III · Incantesimi](../Codex_di_Eschaton.md#c03) · [XIII · La fontana](../Codex_di_Eschaton.md#c13) · [Campo.lean](../Eschaton/Campo.lean) · [Scambio.lean](../Eschaton/Scambio.lean)

Sul banco della Forgia due cristalli identici oscillano. Il primo si spegne e il secondo si accende. Una lettura della sola intensità totale prima e dopo l’esperimento non rivela il passaggio. Per ricostruire il comando occorre conservare anche la fase.

La proposta è studiare la parte coerente del mana come un campo non lineare su un insieme finito di celle. Una cella può essere un cristallo o un modo di oscillazione dello stesso cristallo. Le celle descrivono *variazioni attorno al fondo* di KZ-01. Il valore di fondo di $10^{36}$ JA per metro cubo non fissa l’ampiezza di queste variazioni.

## 1. Dalle giunzioni di Josephson a un modello del campo

Nei condensati debolmente accoppiati si possono studiare popolazioni e fasi mediante riduzioni a due modi dell’equazione di Gross–Pitaevskii [1]. Esperimenti con anelli di giunzioni e con due strati di gas bosonico permettono di sondare correnti e coerenza di fase [2, 3]. Trasferiamo a Eschaton la struttura matematica del modello. L’esistenza di un grado di libertà coerente del mana è un’ipotesi aggiuntiva.

Scriviamo $z_i=q_i+\mathrm{i}p_i$ per l’ampiezza complessa della cella $i$. Le due componenti reali sono le quadrature dell’oscillazione. Scegliamo scale di ampiezza, tempo ed energia e lavoriamo con numeri adimensionali. Siano $K$ una matrice reale simmetrica e $g$ un coefficiente reale che regola la risposta locale. Poniamo

$$
r_i=q_i^2+p_i^2,\qquad N(z)=\sum_i r_i,
$$

$$
H(z)=\frac12(q^\top Kq+p^\top Kp)+\frac{g}{4}\sum_i r_i^2.
$$

$N$ misura l’intensità integrata, che chiameremo azione in queste unità. $H$ è l’energia del modello, riferita a uno zero convenzionale. Due profili con lo stesso $N$ possono avere energie diverse a causa della distribuzione delle ampiezze e della fase relativa. Il segno di $g$ conta per la stabilità, che resta da studiare.

Senza comando, le equazioni canoniche continue darebbero

$$
\dot q_i=(Kp)_i+g r_i p_i,\qquad
\dot p_i=-(Kq)_i-g r_i q_i.
$$

La variabile complessa soddisferebbe $\mathrm{i}\dot z_i=(Kz)_i+g r_i z_i$. Le prove che seguono riguardano direttamente un passo finito ispirato agli schemi conservativi per Schrödinger non lineare [4]. Non richiedono l’esistenza di una soluzione continua.

## 2. Il passo che si può verificare

Una lettera con apice indica il valore finale. Scriviamo $\Delta q=q'-q$, $\bar q=(q'+q)/2$ e analogamente per $p$ e $r$. Attenzione alla media delle intensità. In generale $\bar r_i$ è diversa dal quadrato del modulo dell’ampiezza media.

$$
D_{q,i}=(K\bar q)_i+g\bar r_i\bar q_i,\qquad
D_{p,i}=(K\bar p)_i+g\bar r_i\bar p_i.
$$

A ogni passo di durata $h$ il praticante produce un comando $f=(f_q,f_p)$. Proponiamo le due equazioni implicite

$$
\Delta q_i=h(D_{p,i}+f_{q,i}),\qquad
\Delta p_i=h(-D_{q,i}+f_{p,i}).
$$

Il comando raccoglie l’azione effettiva del praticante sulle quadrature. Come l’intenzione lo generi e quali comandi siano accessibili a un corpo biologico restano due questioni sperimentali.

**Ricostruzione.** Fissati $K,g,h$ con $h\ne0$ e due stati completi, esiste esattamente un comando compatibile con il passo.

$$
f_q=\Delta q/h-D_p,\qquad f_p=\Delta p/h+D_q.
$$

Per usarlo occorre misurare entrambe le quadrature in ciascuna cella. Conoscere soltanto l’intensità nasconde la fase. L’unicità nel problema inverso lascia aperta l’unicità dello stato finale quando si assegnano lo stato iniziale e il comando.

## 3. Due bilanci distinti

**Energia.** Per una matrice simmetrica i termini incrociati si cancellano nella differenza della forma quadratica. Inoltre $r_i'^2-r_i^2=2\bar r_i\Delta r_i$ e $\Delta r_i=2\bar q_i\Delta q_i+2\bar p_i\Delta p_i$. Si ottiene la regola della catena discreta

$$
H(z')-H(z)=\sum_i(D_{q,i}\Delta q_i+D_{p,i}\Delta p_i).
$$

Sostituendo le equazioni del passo, i prodotti $D_{q,i}D_{p,i}$ entrano con segni opposti. Resta esattamente il lavoro sul campo

$$
H(z')-H(z)=h\sum_i(D_{q,i}f_{q,i}+D_{p,i}f_{p,i})=A.
$$

**Azione.** Prima di sommare le celle, il conto per ciascuna è

$$
\Delta r_i=2h\sum_j K_{ij}(\bar q_i\bar p_j-\bar p_i\bar q_j)
+2h(\bar q_i f_{q,i}+\bar p_i f_{p,i}).
$$

La prima somma misura il trasporto da una cella all’altra. Il contributo della coppia ordinata $(i,j)$ è opposto a quello di $(j,i)$. La non linearità in sito scompare dal bilancio locale esplicito, pur influenzando i valori delle quadrature. Con comando nullo, sia $H$ sia $N$ si conservano lungo ogni sequenza finita di passi ammessi, anche se la durata cambia fra un passo e l’altro.

### Il collaudo dei due cristalli

Si prendano due celle, tutti e quattro gli elementi di $K$ pari a $-1$, $g=2$, $h=2$ e comando nullo. Un passo ammesso è

$$
(z_1,z_2)=(1,0)\quad\longrightarrow\quad(0,\mathrm{i}).
$$

Qui $\bar q=(1/2,0)$, $\bar p=(0,1/2)$ e $\bar r=(1/2,1/2)$. I due gradienti discreti sono $D_q=(0,-1/2)$ e $D_p=(-1/2,0)$. Si ritrovano le differenze $(-1,0)$ e $(0,1)$ del passo. L’azione passa tutta a destra, $N=1$ e $H=0$ a entrambi gli estremi. Lo zero risulta dalla cancellazione dei due termini di $H$. Anche il passaggio da $(0,-\mathrm{i})$ a $(1,0)$ è ammesso a durata positiva.

**Che cosa cercare alla Forgia.** Preparare ora entrambi i cristalli con intensità diverse da zero. Ripetere la preparazione variando la fase relativa, a parità di intensità iniziali. Confrontare le letture finali con quelle previste per lo stesso $K$ e lo stesso $g$. Se per salvare il modello occorre aggiungere a ogni prova un comando sconosciuto diverso, la formula inversa spiega perché il solo accordo con i dati non avrà valore predittivo.

## 4. Dal campo alla goccia

Nel [quaderno di termodinamica](Termodinamica.md) si poteva racchiudere tutto il dispositivo entro un solo confine. Ora separiamo una porzione coerente del campo, che non sarà più inclusa nell’energia libera $F$ del dispositivo residuo. Supponiamo di avere misurato una scala $s>0$ in joule per unità di $H$. Il campo scambia con il dispositivo soltanto lavoro. Ogni altro apporto di lavoro dall’esterno, compreso l’eventuale reintegro, si registra una volta in $R_k^{\mathrm{ext}}$.

**Ipotesi di raccordo.** Il lavoro netto in entrata al dispositivo nel passo $k$ è

$$
R_k=R_k^{\mathrm{ext}}-sA_k.
$$

Se il campo riceve energia, il dispositivo ne cede. Sommando i bilanci isotermi e usando l’identità del lavoro sul campo, si ottiene per $n$ passi, con $\mathcal{F}_k=F_k+sH(z_k)$,

$$
\sum_{k=0}^{n-1} W_k+T\sum_{k=0}^{n-1}\sigma_k
=\sum_{k=0}^{n-1} R_k^{\mathrm{ext}}+\mathcal{F}_0-\mathcal{F}_n.
$$

La temperatura $T$ è positiva e la produzione di entropia $\sigma_k$ è non negativa a ogni passo. Dunque, se la riserva complessiva torna al valore iniziale e l’apporto esterno netto è nullo, il lavoro utile netto è al più zero. Un cristallo che si riaccende non prova che l’intera riserva sia tornata alla condizione iniziale. Si controllino la fase, il dispositivo e il Nucleo.

## 5. Che cosa verifica Lean

| Risultato | Dichiarazioni |
| --- | --- |
| Simmetria e polarizzazione | `simmetria`, `op_medio`, `diff_quad` |
| Gradiente discreto e lavoro | `differenza_energia`, `lavoro` |
| Continuità locale e somma globale | `continuita`, `bilancio_azione` |
| Invarianti del sistema libero | `invarianti`, `traiettoria` |
| Problema inverso e due soluzioni esplicite | `comando_unico`, `DueCelle.trasferimento`, `DueCelle.stesso_conto` |
| Collegamento fra i due modelli | `bilancio_comune`, `limite`, `senza_apporti` |

Le prime cinque righe appartengono a `Eschaton.Campo`, l’ultima a `Eschaton.Scambio`. Le identità sono esatte sui reali per ogni soluzione del passo. Le prove lasciano aperte l’esistenza generale del passo in avanti, la convergenza al continuo, la calibrazione di $s$ e la natura fisica del mana.

## Riferimenti

1. S. Raghavan, A. Smerzi, S. Fantoni e S. R. Shenoy, [dinamica coerente di due condensati debolmente accoppiati](https://arxiv.org/abs/cond-mat/9706220). Motivazione fisica della riduzione a due modi.
2. [Stabilizing persistent currents in an atomtronic Josephson junction necklace](https://doi.org/10.1038/s41467-024-47759-7), *Nature Communications* (2024). Correnti in una rete di giunzioni.
3. [Observation of a bilayer superfluid with interlayer coherence](https://doi.org/10.1038/s41467-025-62277-w), *Nature Communications* (2025). Osservazione sperimentale della coerenza tra strati.
4. C. Besse, S. Descombes, G. Dujardin e I. Lacroix-Violet, [Energy-preserving methods for nonlinear Schrödinger equations](https://doi.org/10.1093/imanum/drz067), *IMA Journal of Numerical Analysis* **41**, 618–653 (2021). Riferimento per la discretizzazione conservativa. Le identità forzate e il raccordo con il dispositivo sono sviluppati qui per il modello finito.
