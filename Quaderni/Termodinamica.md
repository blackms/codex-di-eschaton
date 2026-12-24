# Termodinamica del mana

[Capitolo II · Il campo](../Codex_di_Eschaton.md#c02) · [Capitolo III · L’incanto](../Codex_di_Eschaton.md#c03) · [Capitolo XIII · La fontana](../Codex_di_Eschaton.md#c13) · [Dimostrazioni Lean](../Eschaton/Termodinamica.lean)

Una goccia sale di dieci centimetri. Il praticante la tiene sospesa finché un osservatore ha finito di disegnarla. Alla fine il campo ha la stessa densità di prima. Chi ha pagato il tempo del disegno?

**Per decidere sul posto.** Misurate il lavoro entrato durante la prova, compreso il reintegro del Nucleo. Aggiungete ciò che il dispositivo ha perduto in energia libera. Dal totale togliete il costo del sollevamento e le perdite minime di trasporto. Se la sosta dissipa almeno una certa potenza, dividete il residuo per quella potenza. Otterrete un limite superiore alla durata. [Il conto della fontana](#il-conto-della-fontana) mostra come usarlo.

## Dove si chiude il conto

Immaginiamo di racchiudere entro il confine del capitolo II il dispositivo che governa l’incanto, la porzione di campo che lo alimenta e i gradi di libertà in cui si dissipa il movimento. Teniamo all’esterno il Nucleo, un solo bagno termico a temperatura assoluta costante $T>0$ e il carico utile, cioè la riserva di energia gravitazionale della goccia. Così il sollevamento compare come lavoro in uscita. Includendo la riserva nel sistema dovremmo registrarlo invece nella variazione di energia interna.

Consideriamo prove ripetibili, prive di scambi di materia. Le grandezze termodinamiche sono medie su preparazioni equivalenti. Una singola fluttuazione può discostarsene. L’entropia del sistema include quella degli eventuali meccanismi di misura e controllo che abbiamo racchiuso nel confine.

| Simbolo | Cosa si registra | Unità |
| --- | --- | --- |
| $E_i,\ S_i$ | Energia ed entropia del sistema all’inizio del passo $i$ | J e J/K |
| $Q_i$ | Calore netto ricevuto dal bagno | J |
| $R_i$ | Lavoro netto ricevuto dalle sorgenti, compreso il reintegro contato una volta sola | J |
| $W_i$ | Lavoro utile netto ceduto al carico | J |
| $\sigma_i$ | Entropia prodotta nel passo, compreso il contributo del bagno | J/K |

**Ipotesi sul mana.** Trattiamo il reintegro come lavoro, ossia come un apporto privo di flusso entropico. Se trasportasse anche entropia occorrerebbe modificare il bilancio. La taratura fra JA e J rimane aperta. Per un ingresso misurato in JA serve un coefficiente indipendente in J/JA, verificato nel regime della prova. Una densità di $10^{36}$ JA per metro cubo lascia indeterminati sia quel coefficiente sia la potenza della sorgente.

## Il lavoro estraibile

Per ogni passo assumiamo i due bilanci isotermi della termodinamica fuori equilibrio [1]. Scriviamo $\Delta E_i=E_{i+1}-E_i$ e analogamente per l’entropia.

$$
\Delta E_i=Q_i+R_i-W_i,\qquad
T\Delta S_i=Q_i+T\sigma_i,\qquad \sigma_i\geq 0.
$$

Sottraendo la seconda uguaglianza dalla prima si elimina il calore. Introduciamo l’energia libera fuori equilibrio $F_i=E_i-TS_i$. Resta

$$
W_i+T\sigma_i=R_i+F_i-F_{i+1}.
$$

Sommiamo i passi da $0$ a $n-1$. L’energia libera di ogni stato intermedio compare una volta con ciascun segno. Indicando con $B$ il bilancio disponibile prima delle perdite otteniamo

$$
\sum_i W_i+T\sum_i\sigma_i=\underbrace{\sum_i R_i+F_0-F_n}_{B},
\qquad \sum_i W_i\leq B.
$$

Si raggiunge il limite esattamente quando **ogni** passo ha produzione nulla. Infatti $T$ è positivo e i contributi non negativi non si possono compensare. Se $F_n=F_0$, il lavoro estratto è al più il reintegro netto. È sufficiente l’uguaglianza delle energie libere agli estremi, condizione più debole del ritorno allo stesso stato.

**Controesempio.** Si supponga che la stessa lettura all’inizio e alla fine di un ciclo dimostri l’assenza di alimentazione. Ecco un dispositivo a $T=1$ K con entropia interna costante. Le energie sono in J e la produzione in J/K.

| Passo | Energia iniziale | Energia finale | $Q_i$ | $R_i$ | $W_i$ | $\sigma_i$ |
| --- | --- | --- | --- | --- | --- | --- |
| Carica | 0 | 2 | −1 | 4 | 1 | 1 |
| Scarica | 2 | 0 | −1 | 0 | 1 | 1 |

La lettura torna a zero. Il dispositivo ha ricevuto 4 J, ceduto 2 J al carico e scaricato 2 J nel bagno. Nella piazza, chi avesse misurato soltanto il campo prima e dopo l’incanto avrebbe perduto la prima riga.

## Il prezzo della fretta

Nella dinamica di Langevin sovrasmorzata con attrito uniforme $\gamma$, il trasporto ottimo fra distribuzioni di posizione $p_0$ e $p_\tau$ comporta un limite alla dissipazione [2]. In una dimensione, per densità regolari e costo quadratico finito, si scrive

$$
T\Sigma\geq\frac{\gamma}{\tau}\thinspace{}W_2^2(p_0,p_\tau).
$$

Qui $\Sigma$ è l’entropia prodotta e $W_2$ è la distanza di Wasserstein. Il suo quadrato è il minimo di $\mathbb E[(Y-X)^2]$ fra le leggi congiunte aventi le due distribuzioni assegnate. Se il centro si sposta di $h$, ogni accoppiamento ha costo $h^2+\operatorname{Var}(Y-X)\geq h^2$. Per una traslazione rigida basta scegliere $Y=X+h$ per raggiungere $h^2$. Esperimenti con microparticelle in trappole ottiche hanno messo alla prova il limite di trasporto in tempo finito [3].

**Ipotesi per la fontana.** Una goccia visibile a occhio nudo può avere inerzia, deformarsi e scambiare acqua con l’aria. Occorre stabilire con prove indipendenti se ammetta una descrizione a resistenza lineare. Adottiamo per l’incanto la seguente versione discreta, che si può studiare senza risolvere la dinamica microscopica.

Nel passo $i$ siano $d_i$ il tempo destinato al movimento, $v_i$ la corrispondente velocità verticale media con segno e $s_i$ il tempo in sosta. Le durate sono non negative. Nei passi di sola sosta poniamo $d_i=0$. Supponiamo che l’attrito e il mantenimento siano perdite distinte e additive, con $\gamma\geq 0$ in kg/s e $P\geq 0$ in watt.

$$
T\sigma_i\geq \gamma d_i v_i^2 + P s_i.
$$

Per un moto a velocità costante nel passo la prima voce è il lavoro dissipato da una forza resistente di modulo $\gamma |v_i|$. La seconda è una soglia di dissipazione del comando del capitolo III. Una goccia ferma non riceve lavoro meccanico dalla forza che la sostiene. Il dispositivo che esercita la forza potrebbe tuttavia scaldarsi.

### Una dimostrazione per tratti

Fissiamo $\tau=\sum_i d_i>0$, $h=\sum_i d_i v_i$ e $s=\sum_i s_i$. Per ogni velocità di confronto $u$, sviluppando il quadrato troviamo

$$
\sum_i d_i(v_i-u)^2=\sum_i d_i v_i^2-2uh+u^2\tau.
$$

Poniamo $u=h/\tau$. Si ottiene un’identità che misura esattamente il sovraccosto cinematico di un moto irregolare.

$$
\sum_i d_i v_i^2-\frac{h^2}{\tau}
=\sum_i d_i\left(v_i-\frac h\tau\right)^2\geq 0.
$$

Il minimo di questa somma quadratica richiede $v_i=h/\tau$ su ogni tratto di durata positiva. Una sosta da sola non cambia la velocità media usata nel conto. Un tratto di discesa durante una salita accresce lo scarto. Anche un moto uniforme può dissipare più del minimo previsto, per esempio se il controllo vibra.

## Il conto della fontana

Poniamo la goccia già separata dalla superficie all’inizio della prova. Supponiamo gravità uniforme, massa costante e nessun altro carico che restituisca lavoro. Allora $\sum_i W_i\geq mgh$. Sommiamo le perdite dei passi e usiamo il bilancio del lavoro.

$$
\boxed{mgh+\gamma\frac{h^2}{\tau}+Ps\leq B}
$$

Per $P>0$ il limite alla sosta è dunque

$$
s\leq \frac{B-mgh-\gamma h^2/\tau}{P}.
$$

Un numeratore negativo esclude già il sollevamento richiesto. Per $P=0$ questo argomento lascia la durata indeterminata. Se la sorgente continua a fornire energia durante la sosta, occorre ricalcolare $B$ in funzione del tempo. Un limite fissato in anticipo richiede un tetto al bilancio dell’intera prova.

**Esempio.** Riprendiamo il grammo d’acqua e i dieci centimetri del capitolo XIII. Sono dati di prova, da sostituire con quelli della fontana che si sta osservando. Poniamo $g=9{,}8$ m/s², $\gamma=0{,}004$ kg/s, $P=0{,}05$ mW e un tetto di $1{,}30$ mJ per il bilancio disponibile.

| Salita | Lavoro gravitazionale | Dissipazione minima di trasporto | Residuo massimo | Sosta massima consentita dal conto |
| --- | --- | --- | --- | --- |
| 2 s | 0,98 mJ | 0,02 mJ | 0,30 mJ | 6 s |
| 1 s | 0,98 mJ | 0,04 mJ | 0,28 mJ | 5,6 s |
| 0,1 s | 0,98 mJ | 0,40 mJ | −0,08 mJ | Salita esclusa |

Con due secondi di salita, sei secondi di sosta consumerebbero tutto il margine. Per concederli occorrerebbe saturare ogni limite. Osservarne sette in media, oltre le incertezze, metterebbe in difficoltà almeno una delle ipotesi o delle misure.

**Prova da ripetere.** A pari altezza e massa, cambiate prima la durata della salita e poi quella della sosta. Confrontate i bilanci minimi osservati in funzione di $1/\tau$ e di $s$. Se i protocolli si avvicinano al limite, le pendenze attese sono $\gamma h^2$ e $P$. Una pendenza misurata con un solo incanto inefficiente rischia di sovrastimare il costo inevitabile. Conservate una combinazione di durate per una previsione indipendente.

## Che cosa certifica Lean

Il modulo [Termodinamica.lean](../Eschaton/Termodinamica.lean) usa il namespace `Eschaton.Termodinamica` e numeri reali. Le strutture `Registro`, `Ammissibile` e `Trasporto` separano i dati dalle ipotesi. La prova copre il modello discreto. Il risultato continuo sul trasporto ottimo, la taratura e l’applicabilità alla fontana restano esterni alla formalizzazione.

| Risultato | Dichiarazioni |
| --- | --- |
| Restrizione a un prefisso, bilancio del passo e cancellazione degli stati intermedi | `Ammissibile.restringi`, `passo`, `bilancio` |
| Limite del lavoro e condizione necessaria e sufficiente di uguaglianza | `lavoro_le`, `saturazione_iff` |
| Ciclo, caso senza apporto netto e controesempio costruttivo | `ciclo`, `ciclo_senza_reintegro`, `ciclo_alimentato` |
| Identità quadratica, difetto dal minimo, disuguaglianza e criterio di uguaglianza | `scarto`, `eccesso`, `azione_minima`, `minimo_iff` |
| Perdite sommate, limite di spesa e durata della sosta | `dissipazione`, `costo_goccia`, `sosta_massima` |
| Quoziente esatto, limite per ogni protocollo della prima riga e impossibilità della terza entro il tetto | `esempio_fontana`, `sosta_fontana_le_sei`, `salita_rapida_esclusa` |

## Fonti di fisica

1. M. Esposito e C. Van den Broeck, [Second law and Landauer principle far from equilibrium](https://doi.org/10.1209/0295-5075/95/40004), *EPL* **95**, 40004 (2011). [Equazioni 6–10](https://arxiv.org/pdf/1104.5165#page=2) per il bilancio isotermo. Il lavoro entrante degli autori corrisponde qui a $R_i-W_i$.
2. E. Aurell, K. Gawędzki, C. Mejía-Monasterio, R. Mohayaee e P. Muratore-Ginanneschi, [Refined Second Law of Thermodynamics for Fast Random Processes](https://doi.org/10.1007/s10955-012-0478-x), *Journal of Statistical Physics* (2012). [Equazione 6.4](https://arxiv.org/pdf/1201.3207#page=10) per il limite a tempo finito.
3. S. Oikawa, Y. Nakayama, S. Ito, T. Sagawa e S. Toyabe, [Experimentally achieving minimal dissipation via thermodynamically optimal transport](https://doi.org/10.1038/s41467-025-66519-9), *Nature Communications* (2025). [Testo aperto](https://pmc.ncbi.nlm.nih.gov/articles/PMC12669698/) per la verifica sperimentale con microparticelle.
