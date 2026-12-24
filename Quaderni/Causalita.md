# Il disegno che precede il ponte

*Quaderno di causalità globale · [Codex di Eschaton, capitoli IX–XI](../Codex_di_Eschaton.md#c09) · [Dimostrazioni in Lean](../Eschaton/Causalita.lean)*

Sul tavolo ci sono un disegno e la richiesta di consegnarlo ai muratori. Mancano ancora le fondamenta del ponte. Eppure l’illustratrice, quando tracciò la terza arcata, potrebbe averla vista già finita.

Prima di affidare il foglio a chi parte, si scriva in cima alla pagina la domanda da rivolgere all’archivio.

> Dal momento in cui i muratori riceveranno il foglio, per quali vie si potrebbe arrivare al momento in cui lo affidiamo al viaggiatore?

La ricerca comincia dalla consegna prevista. A ogni passo si seguono le frecce nel loro verso, anche quando si passa dalla pietra alla memoria di chi l’ha vista.

## 1. Quali eventi unire

Un evento comprende il mondo, il luogo e l’occasione. Due visite alla stessa stanza restano distinte. Sull’insieme $E$ degli eventi scriviamo $xRy$ quando il registro ammette una dipendenza diretta da $x$ a $y$. Vanno inclusi i tratti locali attraverso cui un effetto può propagarsi, i passaggi fra mondi e le trasmissioni di informazione che si intendono esaminare.

Una data anteriore sul calendario di un mondo, da sola, non dimostra che un segnale potesse arrivare in tempo. Servono anche le posizioni e i limiti di propagazione. Una somiglianza fra disegni lascia incerto perfino il verso della trasmissione. Si conservino a parte le frecce congetturali.

| Segno | Significato | Definizione in Lean |
| --- | --- | --- |
| $xRy$ | Un arco diretto | `Rete` |
| $xR^+y$ | Esiste una catena finita di almeno un arco | `Cammino` |
| $xR^\ast y$ | Vale $x=y$ oppure $xR^+y$ | `Raggiunge` |
| $\operatorname{Ac}(R)$ | Per ogni $x$ è escluso $xR^+x$ | `Aciclica` |

Si costruisce un cammino iniziando da un arco e aggiungendone uno alla volta in coda. Sono ammesse ripetizioni. Chiameremo *ciclo* qualunque cammino non vuoto che torni all’evento iniziale. Il registro può contenere infiniti eventi. Ogni prova positiva di un ciclo ne usa soltanto un numero finito.

## 2. Un ordine senza un orologio comune

**Teorema.** La rete è aciclica se e solo se esiste un ordine parziale stretto $\prec$ che rispetta ogni arco.

$$
\operatorname{Ac}(R)
\quad\Longleftrightarrow\quad
\exists\thinspace{}P\ \text{transitivo e irriflessivo con}\ R\subseteq P.
$$

**Dimostrazione.** Se ogni arco va da un evento a uno successivo nell’ordine, per transitività lo stesso vale dopo un numero finito di passi. Un ciclo darebbe $x\prec x$. Viceversa, se la rete è aciclica prendiamo per ordine proprio $R^+$. Due catene consecutive si possono concatenare, perciò l’ordine è transitivo. L’assenza di cicli lo rende irriflessivo. Ogni altro ordine che rispetti gli archi contiene tutte queste catene. Abbiamo così il più piccolo ordine sufficiente.

Per un registro finito si può esibire un certificato particolarmente breve. Si assegni a ogni evento un rango naturale $r$ e si controlli per ogni arco

$$
xRy\ \Longrightarrow\ r(x)<r(y).
$$

Due eventi senza alcun cammino che li unisca possono avere ranghi diversi. La differenza fra i ranghi non misura quanti giorni siano passati. Il fallimento di una numerazione particolare lascia aperta la possibilità di trovarne un’altra.

## 3. La regola della consegna

Sia $p$ la partenza del disegno e $q$ la consegna ai muratori. Si propone di aggiungere quell’unica freccia alla rete già esaminata. Scriviamo $S=R\cup\lbrace(p,q)\rbrace$.

**Criterio esatto.** Se il registro era aciclico, l’unico ostacolo all’aggiunta è che da $q$ si raggiunga già $p$, anche in zero passi. In forma generale

$$
\boxed{\operatorname{Ac}(S)\iff\operatorname{Ac}(R)\ \land\ \neg(qR^\ast p)}
$$

L’identità conta. Aprire un collegamento da un evento a sé stesso produce subito un ciclo di un arco, anche se il registro era vuoto.

**Dimostrazione.** Per due eventi qualunque $x,y$ vale una formula più informativa.

$$
xS^+y\iff xR^+y\ \lor\ \bigl(xR^\ast p\ \land\ qR^\ast y\bigr).
$$

Se la catena utilizza soltanto archi antichi, vale il primo termine. Altrimenti si conserva ciò che precede il primo uso della nuova freccia e ciò che segue l’ultimo. Il primo tratto finisce in $p$, il secondo comincia in $q$. Si possono ricongiungere con una sola copia della freccia. Anche quando l’originale la percorreva molte volte, questi due tratti bastano a ricostruire un cammino fra gli stessi estremi. La costruzione prova anche il verso inverso.

Ora si ponga $y=x$. Nel secondo caso il tratto da $q$ a $x$, seguito da quello da $x$ a $p$, dà precisamente il ritorno cercato. Viceversa, davanti a un tale ritorno basta anteporre $p\to q$ per chiudere il ciclo in $p$. Un ciclo preesistente, infine, sopravvive a ogni aggiunta.

**Uso del registro.** In un archivio finito si segni anzitutto $q$. Da ogni evento segnato si segnino gli arrivi di tutte le frecce uscenti, annotando per ciascuna nuova scoperta da quale evento si è giunti. Se compare $p$, risalendo le annotazioni si ricostruisce il percorso da mostrare a chi attende il foglio. Se non resta alcun evento da esaminare, si è esplorato tutto ciò che il registro rende raggiungibile. Dopo ogni consegna accettata si aggiorni la rete prima di giudicare la successiva.

## 4. Il caso delle tre rive

In questo esempio le lettere seguono l’ordine della catena. Il mondo del ponte è $A$ e quello dell’illustratrice è $B$, invertendo le lettere del capitolo XI. Si immagini un terzo mondo $C$ in cui il disegno passa per le mani di un copista. Il seguente caso di studio mette alla prova l’ipotesi del capitolo XI.

| Mondo | Primo evento locale | Secondo evento locale |
| --- | --- | --- |
| $A$ | $A_0$ · I muratori ricevono il disegno | $A_1$ · Il ponte è costruito secondo il disegno |
| $B$ | $B_0$ · L’illustratrice riceve una traccia del ponte | $B_1$ · Consegna il suo disegno |
| $C$ | $C_0$ · Il copista riceve il foglio | $C_1$ · Affida la copia al viaggiatore |

In ogni riga il primo evento contribuisce al secondo. Supponiamo che l’arcata compiuta sia la sorgente della traccia e che il disegno giunga al copista. Prima dell’ultima consegna si ottiene

$$
A_0\to A_1\to B_0\to B_1\to C_0\to C_1.
$$

I ranghi da zero a cinque certificano che il percorso è aciclico. Ora $p=C_1$ e $q=A_0$. Il cammino inverso richiesto dal criterio è già tutto sulla pagina. L’aggiunta di $C_1\to A_0$ lo chiude.

**Perché due archivi non bastano.** Si tolga un mondo per volta insieme alle frecce che lo toccano, anche dopo aver aggiunto l’ultima consegna. Restano rispettivamente le catene $B\to C$, $C\to A$ e $A\to B$, ciascuna numerabile da zero a tre. Tutte le coppie superano il controllo. L’intero percorso lo fallisce. In questa prova si tagliano gli archi prima di cercare i cammini. Un archivio che abbia già registrato gli effetti indiretti attraverso il mondo omesso dispone di più informazioni.

## 5. Se l’illustratrice non sa rispondere

Si cancelli per un istante la freccia $A_1\to B_0$. L’illustratrice potrebbe aver inventato l’arcata. Potrebbe averla ricevuta da un ponte diverso. Ora la copia può raggiungere i muratori senza che dal loro lavoro si ritorni al copista.

Sia $L$ il registro delle dipendenze certe e $U$ quello che comprende anche tutte le possibili. Supponiamo $L\subseteq U$, che $U$ sia aciclico prima della consegna e che siano ammesse tutte le ipotesi intermedie $L\subseteq R\subseteq U$.

| Riscontro | Conclusione consentita |
| --- | --- |
| $qL^\ast p$ | La consegna chiude un ciclo in ogni ipotesi |
| $\neg(qU^\ast p)$ | La consegna conserva l’aciclicità in ogni ipotesi |
| $\neg(qL^\ast p)$ e $qU^\ast p$ | Esistono due ipotesi con esiti opposti, già nei registri estremi |

Ogni cammino in $L$ sopravvive in $R$ e ogni cammino in $R$ sopravvive in $U$. Per questo il primo caso esibisce un impedimento certo e il secondo dà una garanzia. Nel terzo, cercare la provenienza dell’arcata può cambiare davvero la decisione.

Se due testimonianze si escludono a vicenda, la loro unione può disegnare un percorso che nessuna storia possibile ammette. Si ripeta allora il controllo separatamente per ciascuna famiglia di testimonianze compatibili. Se il registro omette una trasmissione reale, la garanzia riguarda soltanto quanto vi è scritto.

## 6. Portata della prova

Il criterio disciplina dipendenze fra eventi nel transito ordinario. La possibilità di raccordare i due volumi, il mana necessario, il margine di rientro e la monotonia delle visite conservano i controlli dei capitoli IX e X. La dimostrazione lascia aperte l’esistenza fisica della risonanza e la ricostruzione delle sue sorgenti. Un ciclo nel registro è una violazione della regola qui proposta. Per dedurne una curva temporale chiusa in una geometria lorentziana servirebbe anche una realizzazione geometrica degli archi.

Il [modulo Lean](../Eschaton/Causalita.lean) usa soltanto `Std`. I nomi seguenti appartengono a `Eschaton.Causalita`. La dimostrazione per induzione riguarda le relazioni e i certificati. La procedura di ricerca manuale del paragrafo 3 è un’applicazione per registri finiti.

| Risultato | Dichiarazioni |
| --- | --- |
| Concatenazione e inclusione dei cammini | `Cammino.concatena`, `Cammino.mono`, `Raggiunge.trans`, `Raggiunge.mono` |
| Ordine minimo e certificato di rango | `Ordine.lungo`, `Ordine.aciclica`, `ordineCanonico`, `aciclica_iff_ordine`, `aciclica_di_rango` |
| Conservazione per inclusione | `Aciclica.sottorete`, `inclusa_aggiunta` |
| Scomposizione e criterio di consegna | `cammino_aggiunta_iff`, `ciclo_aggiunta_iff`, `aciclica_aggiunta_iff` |
| Incertezza sulle dipendenze | `sicura_in_ogni_rete`, `esiti_opposti` |
| Registro iniziale e cammino di ritorno | `TreMondi.prima_aciclica`, `TreMondi.percorso_inverso`, `TreMondi.ciclo` |
| Insufficienza del controllo per coppie | `TreMondi.ogni_coppia_aciclica`, `TreMondi.coppie_non_bastano` |

## 7. Letture di fisica

- L. Bombelli, J. Lee, D. Meyer e R. D. Sorkin, [*Space-time as a causal set*](https://doi.org/10.1103/PhysRevLett.59.521), *Physical Review Letters* **59**, 521–524 (1987). La proposta fondativa associa l’ordine causale a un insieme parzialmente ordinato localmente finito.
- S. Surya, [*The causal set approach to quantum gravity*](https://link.springer.com/article/10.1007/s41114-019-0023-1), *Living Reviews in Relativity* **22**, 5 (2019). La finitezza locale richiede che gli intervalli d’ordine contengano un numero finito di elementi. Qui bastano cammini finiti, requisito più debole. Il quaderno non assume che lo spaziotempo fondamentale sia discreto.
- V. Vilasini e R. Renner, [*Embedding cyclic information-theoretic structures in acyclic space-times*](https://doi.org/10.1103/PhysRevA.110.022227), *Physical Review A* **110**, 022227 (2024). Gli autori distinguono le dipendenze nei processi informativi dalla loro realizzazione spaziotemporale e studiano il ruolo di una descrizione più fine. Nel registro di Eschaton questa distinzione invita a separare le singole occasioni di ricezione e di invio prima di concludere che vi sia un ciclo.
