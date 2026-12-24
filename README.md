# Codex di Eschaton

*Delle scienze, delle arti arcane e delle leggi dei mondi*

**[Apri il Codex](Codex_di_Eschaton.md)** · [Tavola delle materie](Codex_di_Eschaton.md#tavola) · [Fogli di lavoro](Codex_di_Eschaton.md#fogli)

Il *Codex* è il libro di scienze che si può trovare, prestare e annotare dentro Eschaton. Raccoglie le osservazioni delle Sette Torri, i conti della Forgia e le questioni che l’Osservatorio Cosmico di KZ-01 lascia aperte. Le leggi locali e le congetture appartengono all’ambientazione.

## Consultazione rapida

| Se in scena si discute di… | Apri a… |
| --- | --- |
| Una misura che cambia da un quartiere all’altro | [I · Le misure e le Sette Torri](Codex_di_Eschaton.md#c01) |
| Una sorgente inesauribile o un incanto riuscito male | [II · Fisica del mana](Codex_di_Eschaton.md#c02) · [III · Incantesimi](Codex_di_Eschaton.md#c03) |
| Una stella, una specie sconosciuta o un cristallo che cresce | [IV · Storia naturale dei mondi](Codex_di_Eschaton.md#c04) |
| Ascensione, identità e presenze simultanee | [V · Anima](Codex_di_Eschaton.md#c05) · [VI · Coscienza](Codex_di_Eschaton.md#c06) |
| La città-nave, i ricordi dell’Albero o le previsioni di Oracle | [VII · AXIOM](Codex_di_Eschaton.md#c07) · [VIII · Informazione](Codex_di_Eschaton.md#c08) |
| Due mondi, un varco o un ritorno | [IX · Adiacenza](Codex_di_Eschaton.md#c09) · [X · Tempo proprio](Codex_di_Eschaton.md#c10) |
| Un universo che altrove esiste sotto forma di libro, film, manga o racconto | [XI · Dei mondi che altrove sono racconti](Codex_di_Eschaton.md#c11) |
| Un popolo che osserviamo e il rischio di interferire | [XII · Civiltà](Codex_di_Eschaton.md#c12) |
| La legge unificata di scienza e magia | [XIII · La legge che cerchiamo](Codex_di_Eschaton.md#c13) |

## Fisica matematica e Lean 4

Il manoscritto contiene i risultati da usare in scena. I sette quaderni raccolgono le ipotesi, i passaggi matematici, gli esempi e le fonti scientifiche. Ogni quaderno indica quali enunciati sono formalizzati. Le dimostrazioni riguardano il modello precisato nel testo. L’esistenza del mana e dei varchi appartiene al mondo di gioco.

| Problema | Quaderno | Modulo Lean |
| --- | --- | --- |
| Ricostruire il comando di un incantesimo dalle quadrature di un campo non lineare | [Il campo e il lavoro](Quaderni/Campo.md) | [Campo](Eschaton/Campo.lean) · [Scambio](Eschaton/Scambio.lean) |
| Calcolare la durata massima della sospensione di una goccia | [Termodinamica fuori equilibrio](Quaderni/Termodinamica.md) | [Termodinamica](Eschaton/Termodinamica.lean) |
| Separare parallasse, moto proprio ed errore di assetto | [Il collaudo di AXIOM](Quaderni/Astrometria.md) | [Astrometria](Eschaton/Astrometria.lean) |
| Passare da un salto di curvatura alle tensioni e a un’ipotesi di costo | [Le due stanze](Quaderni/Sutura.md) | [Sutura](Eschaton/Sutura.lean) |
| Calcolare l’errore ammissibile restando dentro il cono futuro | [Un picosecondo](Quaderni/Rientro.md) | [Rientro](Eschaton/Rientro.lean) |
| Riconoscere un ciclo causale invisibile ai controlli per coppie | [Il disegno che precede il ponte](Quaderni/Causalita.md) | [Causalità](Eschaton/Causalita.lean) |
| Distinguere le correlazioni quantistiche da un canale che trasmette una scelta | [La lanterna](Quaderni/Risonanza.md) | [Risonanza](Eschaton/Risonanza.lean) |

### Come ripetere le verifiche

Con [Elan](https://github.com/leanprover/elan), Git e Bash disponibili, dalla radice del repository eseguire `./verifica.sh`. Le versioni di Lean e Mathlib sono fissate a **4.37.1**. I riferimenti esatti delle dipendenze si trovano in [lake-manifest.json](lake-manifest.json). Per riusare i pacchetti già presenti si può eseguire `./verifica.sh --locale`.

Lo script recupera la cache dei soli moduli matematici necessari e poi esegue tre controlli.

1. `lake build` compila gli otto moduli importati da [Eschaton.lean](Eschaton.lean).
2. `lake env lean Verifica.lean` controlla che i file della cartella siano importati, vieta nuovi assiomi e ispeziona le dipendenze dei teoremi compilati. Ammette soltanto i principi standard `propext`, `Classical.choice` e `Quot.sound`. Una prova incompleta che dipendesse da `sorryAx` fallirebbe il controllo.
3. `lake env leanchecker -v Eschaton` ripete la verifica delle dichiarazioni dei moduli del progetto con il kernel di Lean.

Il primo insieme di prove comprende **130 enunciati espliciti**. Il conteggio esclude i lemmi generati automaticamente. Per il contenuto matematico di ciascun risultato fanno fede la firma del teorema e le sue ipotesi.

## Al tavolo

Chi trova il libro scrive sul risguardo un dettaglio della scena. Quando il volume passa a un personaggio che era altrove, si apre il terzo foglio di lavoro. Basta una penna o una nota nella cronaca della sessione. Ogni esemplare può così accumulare una storia diversa.

Per consultare il libro senza interrompere una scena, si può leggere soltanto il paragrafo pertinente e lasciare ai presenti la scelta della prova. Una previsione annotata prima della prova rimane confrontabile con ciò che accadrà davvero.

## Redazione

Il [manoscritto Markdown](Codex_di_Eschaton.md) è il testo di lavoro. Le voci contrassegnate come ipotesi e le domande irrisolte sono parte del libro. Le osservazioni immaginate a scopo didattico non fissano eventi nelle campagne.

[Note di redazione e riferimenti scientifici](Note_di_redazione.md)
