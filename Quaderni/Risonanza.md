# Quaderno XI · Quanto sa l’illustratrice del ponte?

[Capitolo XI del Codex](../Codex_di_Eschaton.md#c11) · [Dimostrazioni in Lean](../Eschaton/Risonanza.lean)

Un cartografo in B appende una lanterna alla terza arcata. Un sorteggio decide se accenderla. In A, prima che le si mostri il registro, l’illustratrice deve segnare sul foglio «accesa» oppure «spenta». Un disegno fedele del ponte sarebbe un indizio suggestivo. La risposta sulla lanterna permette una domanda più precisa. **Quanto cambia ciò che si osserva in A quando in B si cambia una scelta?**

Il modello seguente separa tre passaggi. La meccanica quantistica ordinaria pone un vincolo sulle operazioni locali. Il capitolo XI ipotizza una trasmissione aggiuntiva. Per misurare che cosa comporterebbe, qui ne studiamo una versione binaria. Nessun esperimento citato in fondo al quaderno attesta una trasmissione fra universi.

## 1. Il margine di chi resta in A

Concediamo ai due osservatori la risorsa più favorevole alla spiegazione tramite correlazioni quantistiche. Per questo calcolo li trattiamo come sottosistemi di uno stesso sistema quantistico finito, in uno stato iniziale comune $\rho_{AB}$, anche entangled. Assumere una simile composizione per due universi è già un’ipotesi. La scelta del cartografo è indipendente dallo stato preparato.

Scriviamo $\rho_{ai,a'j}$ nella base prodotto, con $a,a'$ in A e $i,j$ in B. L’osservatrice in A dispone della matrice ridotta

$$
(\rho_A)_{aa'}=\left(\operatorname{Tr}_B\rho\right)_{aa'}
=\sum_i\rho_{ai,a'i}.
$$

La **traccia parziale** elimina gli indici a cui l’osservatrice non ha accesso. Per un effetto di misura $0\leq H\leq I_A$, la probabilità di rispondere «accesa» è $\operatorname{Tr}(H\rho_A)$.

Per ciascuna scelta in B si applichi un canale quantistico locale, completamente positivo e a traccia preservata. Siano $K_e$ i suoi operatori di Kraus da B a uno spazio di uscita C. L’indice $e$ comprende gli esiti che vengono ignorati. La condizione di completezza è

$$
\sum_e K_e^\dagger K_e=I_B,
\qquad
\sum_{c,e}\overline{(K_e)_{cj}}(K_e)_{ci}=\delta_{ji}.
$$

Lo stato dopo l’operazione è $\sigma_{AC}=\sum_e(I_A\otimes K_e)\rho_{AB}(I_A\otimes K_e)^\dagger$. Sommando sugli indici di C e scambiando somme finite otteniamo

$$
(\operatorname{Tr}_C\sigma)_{aa'}
=\sum_{i,j}\rho_{ai,a'j}\sum_{c,e}\overline{(K_e)_{cj}}(K_e)_{ci}
$$

$$
=\sum_{i,j}\rho_{ai,a'j}\delta_{ji}=\sum_i\rho_{ai,a'i}=(\rho_A)_{aa'}.
$$

Si conserva ogni elemento, comprese le coerenze fuori diagonale. Un’ulteriore somma su $a=a'$ dà la conservazione della traccia totale. Due canali diversi scelti in B, persino con uscite di dimensioni differenti, lasciano quindi identica ogni statistica ricavata con una lettura fissa in A.

**Il ruolo del registro.** Misurando entrambi i qubit di una coppia nello stato $(|00\rangle+|11\rangle)/\sqrt{2}$ nella base computazionale $|0\rangle,|1\rangle$, si ottengono risultati concordi. Ciascuna serie presa da sola ha due esiti equiprobabili. Se si conserva solo la parte della serie in cui B ha ottenuto zero, anche A mostra zero. Per riconoscere quella parte occorre sapere quali prove scegliere. È proprio l’informazione che il registro porta con sé. Nei test di Bell si confrontano le correlazioni ottenute con diverse scelte di misura [1, 2].

## 2. Un’ipotesi in più per il Codex

Supponiamo ora che il segno della lanterna passi davvero da B ad A. Chiamiamo $X=1$ la luce accesa, $X=0$ quella spenta e $x=P(X=1)$. Un canale binario simmetrico scambia i due valori con probabilità $p$ uguale per entrambi. La probabilità di leggere uno diventa

$$
F_p(x)=p(1-x)+(1-p)x=p+(1-2p)x.
$$

È una possibile riduzione a un solo dettaglio della trasmissione e della rielaborazione descritte nel capitolo XI. Qui $p$ è la probabilità di **invertire il dettaglio**. Nel calcolo sulla frequenza delle opere il simbolo $p$ indica invece la probabilità che un’occasione lasci una traccia. La legge di accoppiamento $\Gamma_{AB}$ da sola non determina nessuna delle due probabilità.

Supponiamo che la percezione inverta la luce con probabilità $p$ e che la trascrizione introduca un secondo errore indipendente di probabilità $q$. Due inversioni si cancellano. La probabilità di un’unica inversione è

$$
p(1-q)+(1-p)q=p+q-2pq,
\qquad
F_q(F_p(x))=F_{p+q-2pq}(x).
$$

Per una sequenza finita di questi canali, applicati nell’ordine $p_1,\ldots,p_n$, poniamo

$$
F=F_{p_n}\circ\cdots\circ F_{p_1},
\qquad g=\prod_{k=1}^n(1-2p_k).
$$

Ogni stadio moltiplica la differenza di due probabilità per $1-2p_k$. Per induzione, $F(x)-F(y)=g(x-y)$. Per due leggi di Bernoulli la distanza in variazione totale è $\tfrac12(|x-y|+|(1-x)-(1-y)|)=|x-y|$. La sua contrazione lungo la sequenza è esatta [3].

$$
|F(x)-F(y)|=|g|\thinspace{}|x-y|\leq |x-y|.
$$

**Che cosa si può ricostruire.** Se i parametri sono noti e nessuno stadio ha $p_k=1/2$, dalla probabilità d’uscita esatta si risale a quella d’ingresso. Quando $|g|$ è piccolo, un errore nella stima dell’uscita viene amplificato di $1/|g|$ nell’inversione. Basta uno stadio con $p_k=1/2$ per perdere ogni distinzione. Uno stadio con $p_k=1$ inverte sempre il segno e conserva tutta la distinguibilità. Queste affermazioni riguardano le distribuzioni. Un singolo foglio può sempre trarre in inganno quando l’errore è aleatorio.

## 3. La miglior risposta possibile

Con una lanterna accesa o spenta con pari probabilità, si consenta all’illustratrice qualunque regola di decisione basata sul solo bit ricevuto. Indichiamo con $u$ la probabilità di rispondere «accesa» leggendo zero e con $v$ la stessa probabilità leggendo uno. Sommando i casi di risposta corretta si ottiene

$$
2P_{\rm ok}=(1-F(0))(1-u)+F(0)(1-v)+(1-F(1))u+F(1)v.
$$

$$
P_{\rm ok}=\frac{1+g(v-u)}{2}\leq\frac{1+|g|}{2}.
$$

Se $g\geq0$ basta riportare il valore ricevuto. Se $g<0$ conviene invertirlo. Entrambe le scelte raggiungono il limite nel rispettivo regime.

Quanto dovrebbe sbagliare un modello puramente locale per riprodurre le due probabilità? Il risultato della sezione 1 gli impone una stessa previsione $r$ in entrambi i casi. Se ammettiamo uno scarto massimo $\delta$, la disuguaglianza triangolare dà

$$
|g|=|F(1)-F(0)|\leq |F(1)-r|+|F(0)-r|\leq 2\delta.
$$

Pertanto **su una delle due scelte lo scarto fra il modello locale e il canale è almeno $|g|/2$**. Scegliendo il punto medio si raggiunge quel limite. Se $g\neq0$, nessuna coppia di operazioni locali sullo stesso stato iniziale riproduce esattamente il canale con una lettura fissa in A.

## 4. La prova della lanterna

Per una scena di gioco si scelgano, a titolo d’esempio, $p=1/10$ per la percezione e $q=1/5$ per la trascrizione. Sono parametri ipotetici. La probabilità di errore composta è $13/50$. La differenza fra le uscite è $g=12/25$.

| Registro in B | Probabilità di leggere «accesa» in A | Probabilità di risposta corretta riportando il segno |
| --- | --- | --- |
| Spenta | 0,26 | 0,74 |
| Accesa | 0,74 | 0,74 |

La miglior probabilità di successo è $37/50$. Una previsione identica nei due casi deve sbagliare di almeno 0,24 su una delle due righe. Sono differenze fra probabilità teoriche. Un conteggio finito oscilla anche quando il modello è esatto.

1. Prima della prova si fissino il numero di tentativi, la sponda da cui contare, il segno da leggere, il trattamento delle mancate risposte e la regola di confronto. Una prova corrisponde a una voce di registro, senza presupporre orologi sincronizzati fra A e B.
2. In B si sorteggi ogni volta un bit equo e indipendente. In A si sigilli ogni risposta prima che il registro o qualunque altro indizio possa raggiungere l’illustratrice.
3. Al confronto si tengano separate le frequenze di «accesa» nei due gruppi. Un’artista che disegni sempre la luce accesa darebbe due frequenze entrambe pari a uno. La differenza sarebbe zero.
4. Si controllino le vie ordinarie di comunicazione, gli errori di abbinamento e le fonti condivise. Una differenza osservata richiede una valutazione statistica. Neppure una differenza riproducibile identificherebbe da sola la RII.

La prova dei tre disegni nel Codex riguarda la provenienza di una traccia. La lanterna pone una condizione più forte, la possibilità di trasmettere una scelta nuova. Una risonanza spontanea e incontrollabile potrebbe non superare questa seconda prova.

## 5. Che cosa verifica Lean

Nel modulo [Eschaton/Risonanza.lean](../Eschaton/Risonanza.lean) i nomi seguenti appartengono allo spazio `Eschaton.Risonanza`.

| Risultato | Teoremi |
| --- | --- |
| Invarianza della matrice ridotta e della traccia totale | `marginal_invariant`, `trace_preserved` |
| Indipendenza della lettura dalla scelta locale | `no_communication` |
| Probabilità ammissibili e composizione | `flipBit_prob`, `flipBit_comp`, `cascade_prob` |
| Differenze, variazione totale e contrazione | `cascade_sub`, `cascade_variation`, `gain_bound`, `cascade_contracts` |
| Perdita completa del segnale e identificabilità | `gain_zero_iff`, `cascade_injective_iff` |
| Limite di successo, regola ottima ed esempio | `accuracy_eq`, `accuracy_le`, `accuracy_attained`, `bridge_example` |
| Scarto minimo obbligato e impossibilità di simulazione locale esatta | `local_error_floor`, `no_local_signal` |

La parte quantistica tratta coefficienti complessi e somme finite. L’identità vale per ogni matrice di ingresso e usa la completezza degli operatori di Kraus. La positività dello stato e l’interpretazione della lettura come misura fisica servono per parlare di probabilità, mentre l’identità algebrica vale anche senza queste restrizioni. Il modulo non dimostra il teorema di rappresentazione di Kraus. La parte binaria opera su parametri reali. Il collegamento tra quei parametri e la fisica di Eschaton resta un’ipotesi.

## Fonti e ambito

1. D. Beckman, D. Gottesman, M. A. Nielsen e J. Preskill, [*Causal and localizable quantum operations*](https://arxiv.org/abs/quant-ph/0102043), *Physical Review A* **64**, 052309 (2001). Per la distinzione fra operazioni locali, risorse condivise e comunicazione.
2. S. Storz e collaboratori, [*Loophole-free Bell inequality violation with superconducting circuits*](https://doi.org/10.1038/s41586-023-05885-0), *Nature* **617**, 265–270 (2023). Per il confronto sperimentale delle correlazioni di Bell fra circuiti superconduttori distanti.
3. Y. Polyanskiy e Y. Wu, [*Strong data-processing inequalities for channels and Bayesian networks*](https://arxiv.org/abs/1508.06025), versione 4 (2016). Per i coefficienti di contrazione e la loro composizione. Le formule binarie del quaderno sono derivate direttamente sopra.
