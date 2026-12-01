import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_122232
private abbrev Table := (Fin 8 → Bool) → Bool
private def zeroTable : Table := fun _ => false
private abbrev Lit := ℕ × Bool
private abbrev Node := Lit × Lit

private def signed (p : Bool) (v : Table) : Table := fun r => xor (v r) p

private lemma signedFalse (v : Table) : signed false v = v := by
  funext r
  simp [signed]

private lemma signedFlip (v : Table) (p : Bool) :
    (fun r => !(signed p v r)) = signed (!p) v := by
  funext r
  cases p <;> cases v r <;> simp_all [signed, Bool.xor]

private def litVal (w : List Table) (a : Lit) : Table := signed a.2 (w.getD a.1 zeroTable)
private def netStep (w : List Table) (g : Node) : List Table :=
  w ++ [fun r => litVal w g.1 r && litVal w g.2 r]
private def runNet (inputs : List Table) (P : List Node) : List Table := P.foldl netStep inputs
private def ValidNet (n : ℕ) (P : List Node) : Prop :=
  ∀ i (hi : i < P.length), P[i].1.1 < P[i].2.1 ∧ P[i].2.1 < n + i
private def Encodes (inputs : List Table) (P : List Node) (v : Table) : Prop :=
  (∃ b : Bool, v = fun _ => b) ∨ ∃ a : Lit, a.1 < (runNet inputs P).length ∧ v = litVal (runNet inputs P) a

variable {inputs : List Table}

private lemma lengthRun (P : List Node) : (runNet inputs P).length = inputs.length + P.length := by
  have aux (G : List Node) (w : List Table) :
      (G.foldl netStep w).length = w.length + G.length := by
    induction G generalizing w with
    | nil => simp
    | cons g G ih =>
      simp only [List.foldl_cons, ih, netStep, List.length_append, List.length_nil,
        List.length_cons]
      omega
  simpa [runNet] using aux P inputs

private lemma encodesNeg {P : List Node} {v : Table} (h : Encodes inputs P v) :
    Encodes inputs P (fun r => !(v r)) := by
  rcases h with ⟨b, rfl⟩ | ⟨⟨i,p⟩, hi, rfl⟩
  · exact Or.inl ⟨!b, rfl⟩
  · exact Or.inr ⟨(i,!p), hi, signedFlip _ _⟩

private lemma encodesConstant (P : List Node) (b : Bool) : Encodes inputs P (fun _ => b) :=
  Or.inl ⟨b,rfl⟩

private lemma netAppend (P : List Node) (g : Node) :
    runNet inputs (P ++ [g]) = netStep (runNet inputs P) g := by simp [runNet]

private lemma validAppend (P : List Node) (g : Node) (valid : ValidNet inputs.length P)
    (ordered : g.1.1 < g.2.1) (limit : g.2.1 < (runNet inputs P).length) : ValidNet inputs.length (P ++ [g]) := by
  intro i hi
  by_cases h : i < P.length
  · simpa [List.getElem_append_left h] using valid i h
  · have eq : i = P.length := by simp at hi; omega
    subst i
    simpa [List.getElem_append_right, lengthRun] using And.intro ordered limit

private lemma encodesWeaken {P : List Node} {v : Table} (h : Encodes inputs P v) (g : Node) :
    Encodes inputs (P ++ [g]) v := by
  rcases h with h | ⟨⟨i,p⟩, hi, eq⟩
  · exact Or.inl h
  · refine Or.inr ⟨(i,p), ?_, ?_⟩
    · simp only [netAppend, netStep, List.length_append, List.length_singleton]
      omega
    · rw [eq, netAppend]
      simp [litVal, netStep, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma representOrdered {P : List Node} {a b : Lit} (valid : ValidNet inputs.length P)
    (ordered : a.1 < b.1) (limit : b.1 < (runNet inputs P).length) :
    ∃ Q : List Node, ValidNet inputs.length Q ∧ Q.length ≤ P.length + 1 ∧
      (∀ v, Encodes inputs P v → Encodes inputs Q v) ∧
      Encodes inputs Q (fun r => litVal (runNet inputs P) a r && litVal (runNet inputs P) b r) := by
  let g : Node := (a,b)
  refine ⟨P ++ [g], validAppend P g valid ordered limit, by simp, fun _ h => encodesWeaken h g,
    Or.inr ⟨((runNet inputs P).length,false), ?_, ?_⟩⟩
  · simp [netAppend, netStep]
  · rw [netAppend]
    simp [litVal, signedFalse, netStep, List.getD_eq_getElem?_getD, g]

private lemma representAnd {P : List Node} {a b : Table} (valid : ValidNet inputs.length P)
    (ha : Encodes inputs P a) (hb : Encodes inputs P b) :
    ∃ Q : List Node, ValidNet inputs.length Q ∧ Q.length ≤ P.length + 1 ∧
      (∀ v, Encodes inputs P v → Encodes inputs Q v) ∧ Encodes inputs Q (fun r => a r && b r) := by
  have base {v : Table} (hv : Encodes inputs P v) :
      ∃ Q : List Node, ValidNet inputs.length Q ∧ Q.length ≤ P.length + 1 ∧
        (∀ u, Encodes inputs P u → Encodes inputs Q u) ∧ Encodes inputs Q v :=
    ⟨P,valid,by omega,fun _ h => h,hv⟩
  rcases ha with ⟨c,rfl⟩ | ⟨⟨i,p⟩, hi, rfl⟩
  · cases c
    · exact base (encodesConstant P false)
    · simpa using base hb
  · rcases hb with ⟨c,rfl⟩ | ⟨⟨j,q⟩, hj, rfl⟩
    · cases c
      · simpa using base (encodesConstant P false)
      · simpa using base (Or.inr ⟨(i,p),hi,rfl⟩ : Encodes inputs P _)
    · change i < (runNet inputs P).length at hi
      change j < (runNet inputs P).length at hj
      rcases lt_trichotomy i j with lt | eq | gt
      · exact representOrdered (a := (i,p)) (b := (j,q)) valid lt hj
      · subst j
        by_cases same : p = q
        · subst q
          simpa using base (Or.inr ⟨(i,p),hi,rfl⟩ : Encodes inputs P _)
        · have eq : (fun r => litVal (runNet inputs P) (i,p) r && litVal (runNet inputs P) (i,q) r) =
              (fun _ => false) := by
            funext r
            cases p <;> cases q <;> simp_all [litVal, signed, Bool.xor]
          rw [eq]
          exact base (encodesConstant P false)
      · simpa [Bool.and_comm] using representOrdered (a := (j,q)) (b := (i,p)) valid gt hi


private def Bounds (b : ℕ) (P : List Node) : Prop :=
  ∀ i (hi : i < P.length), P[i].1.1 < P[i].2.1 ∧ P[i].2.1 < b+i
private def NetFacts (V : ℕ → Table) : ℕ → List Node → Prop
  | _, [] => True
  | b, g :: gs =>
    V b = (fun r => signed g.1.2 (V g.1.1) r && signed g.2.2 (V g.2.1) r) ∧ NetFacts V (b+1) gs

private lemma tailBounds {b : ℕ} {g : Node} {P : List Node} (valid : Bounds b (g :: P)) :
    g.1.1 < g.2.1 ∧ g.2.1 < b ∧ Bounds (b+1) P := by
  have hh := valid 0 (by simp)
  simp at hh
  refine ⟨hh.1, hh.2, ?_⟩
  intro i hi
  have ht := valid (i+1) (by simp [hi])
  simp only [List.getElem_cons_succ] at ht
  exact ⟨ht.1, by omega⟩

private def spends (k : ℕ) (g : Node) : ℕ :=
  if g.1.1 = k ∨ g.2.1 = k then 0 else 1

private lemma encodeSign {p : List Node} {t : Table} (e : Encodes inputs p t) (s : Bool) :
    Encodes inputs p (signed s t) := by
  cases s
  · simpa only [signedFalse] using e
  · have h : signed true t = fun x => !(t x) := by funext x; simp [signed]
    exact h ▸ encodesNeg e

private lemma constLeft {p : List Node} {a b : Table} (eb : Encodes inputs p b)
    (c : Bool) (ha : a = fun _ => c) : Encodes inputs p (fun r => a r && b r) := by
  subst a
  cases c
  · exact encodesConstant p false
  · simpa using eb

private lemma constRight {p : List Node} {a b : Table} (ea : Encodes inputs p a)
    (c : Bool) (hb : b = fun _ => c) : Encodes inputs p (fun r => a r && b r) := by
  simpa only [Bool.and_comm] using constLeft ea c hb

private lemma oneGateFixed (P : List Node) (V : ℕ → Table) (g : Node) (k : ℕ)
    (good : ValidNet inputs.length P) (ea : Encodes inputs P (V g.1.1))
    (eb : Encodes inputs P (V g.2.1)) (c : Bool) (hfixed : V k = fun _ => c) :
    ∃ Q : List Node, ValidNet inputs.length Q ∧ Q.length ≤ P.length + spends k g ∧
      (∀ t, Encodes inputs P t → Encodes inputs Q t) ∧ Encodes inputs Q
        (fun r => signed g.1.2 (V g.1.1) r && signed g.2.2 (V g.2.1) r) := by
  have a := encodeSign ea g.1.2
  have b := encodeSign eb g.2.2
  by_cases h : g.1.1 = k ∨ g.2.1 = k
  · refine ⟨P, good, by simp [spends,h], fun _ t => t, ?_⟩
    rcases h with h | h
    · apply constLeft b (xor c g.1.2)
      rw [h,hfixed]
      rfl
    · apply constRight a (xor c g.2.2)
      rw [h,hfixed]
      rfl
  · simpa only [spends,if_neg h] using representAnd good a b

private lemma compileFixed (G P : List Node) (V : ℕ → Table) (k b : ℕ)
    (bounds : Bounds b G) (facts : NetFacts V b G)
    (good : ValidNet inputs.length P) (wires : ∀ i < b, Encodes inputs P (V i))
    (c : Bool) (fixed : V k = fun _ => c) :
    ∃ Q : List Node, ValidNet inputs.length Q ∧ Q.length ≤ P.length + (G.map (spends k)).sum ∧
      ∀ i < b + G.length, Encodes inputs Q (V i) := by
  induction G generalizing b P with
  | nil => exact ⟨P,good,by simp,by simpa using wires⟩
  | cons g G ih =>
    obtain ⟨ab,bb,bt⟩ := tailBounds bounds
    obtain ⟨eq,ft⟩ := facts
    obtain ⟨mid,hm,cap,old,fresh⟩ := oneGateFixed P V g k good (wires _ (ab.trans bb))
      (wires _ bb) c fixed
    have upto (i : ℕ) (hi : i < b+1) : Encodes inputs mid (V i) := by
      by_cases hx : i = b
      · simpa only [hx,eq] using fresh
      · exact old _ (wires _ (by omega))
    obtain ⟨Q,hQ,cost,all⟩ := ih mid (b+1) bt ft hm upto
    refine ⟨Q,hQ,?_,?_⟩
    · simp only [List.map_cons, List.sum_cons]
      omega
    · intro i hi
      exact all _ (by simp only [List.length_cons] at hi; omega)

private def uses (k : ℕ) (P : List Node) : ℕ :=
  (P.filter fun g => decide (g.1.1 = k ∨ g.2.1 = k)).length

private lemma sumSpends (G : List Node) (k : ℕ) : (G.map (spends k)).sum + uses k G = G.length := by
  induction G with
  | nil => simp [uses]
  | cons g G ih =>
    by_cases hg : g.1.1 = k ∨ g.2.1 = k
    all_goals simp [uses,spends,hg] at *
    all_goals omega

private lemma twoUses (g : Node) (G : List Node) (k : ℕ)
    (head : g.1.1 = k ∨ g.2.1 = k)
    (later : ∃ h ∈ G, h.1.1 = k ∨ h.2.1 = k) : 2 ≤ uses k (g::G) := by
  obtain ⟨h,hh,hk⟩ := later
  have mem : h ∈ G.filter (fun h => decide (h.1.1 = k ∨ h.2.1 = k)) := by
    simpa using And.intro hh hk
  have pos := List.length_pos_of_mem mem
  simpa [uses,head] using Nat.succ_le_succ pos

private lemma unread {V : ℕ → Table} (G : List Node) (b k : ℕ)
    (bounds : Bounds b G) (facts : NetFacts V b G)
    (absent : ∀ g ∈ G, g.1.1 ≠ k ∧ g.2.1 ≠ k)
    (r s : Fin 8 → Bool) (base : ∀ i < b, i ≠ k → V i r = V i s) :
    ∀ i < b+G.length, i ≠ k → V i r = V i s := by
  induction G generalizing b with
  | nil => simpa using base
  | cons g G ih =>
    obtain ⟨ab,bb,bt⟩ := tailBounds bounds
    obtain ⟨eq,ft⟩ := facts
    obtain ⟨ha,hb⟩ := absent g (by simp)
    have gate : V b r = V b s := by
      rw [eq]
      simp only [signed, base _ (ab.trans bb) ha, base _ bb hb]
    have next (i : ℕ) (hi : i < b+1) (hk : i ≠ k) : V i r = V i s := by
      by_cases h : i = b
      · simpa only [h] using gate
      · exact base i (by omega) hk
    intro i hi hk
    exact ih (b+1) bt ft (fun g hg => absent g (List.mem_cons_of_mem _ hg)) next i
      (by simp only [List.length_cons] at hi; omega) hk

private def Sensitive (V : ℕ → Table) (b o i j : ℕ) (c : Bool) : Prop :=
  ∃ r s : Fin 8 → Bool, V o r ≠ V o s ∧ V j r = c ∧ V j s = c ∧
    ∀ z < b, z ≠ i → V z r = V z s

private lemma repeatsFirst {V : ℕ → Table} (g : Node) (G : List Node) (b o i : ℕ)
    (bounds : Bounds b (g::G)) (facts : NetFacts V b (g::G))
    (hout : o < b+(g::G).length) (different : o ≠ i)
    (leftOrRight :
       (g.1.1 = i ∧ Sensitive V b o i g.2.1 g.2.2) ∨
       (g.2.1 = i ∧ Sensitive V b o i g.1.1 g.1.2)) :
    2 ≤ uses i (g::G) := by
  have primary : g.1.1 = i ∨ g.2.1 = i := leftOrRight.imp And.left And.left
  apply twoUses _ _ _ primary
  by_contra! none
  obtain ⟨_,_,tail⟩ := tailBounds bounds
  obtain ⟨eq,ft⟩ := facts
  have witness : ∃ r s : Fin 8 → Bool, V o r ≠ V o s ∧ V b r = V b s ∧
      ∀ z < b, z ≠ i → V z r = V z s := by
    rcases leftOrRight with ⟨_,r,s,diff,hr,hs,old⟩ | ⟨_,r,s,diff,hr,hs,old⟩
    all_goals refine ⟨r,s,diff,?_,old⟩
    all_goals rw [eq]; simp [signed,hr,hs]
  obtain ⟨r,s,diff,gate,old⟩ := witness
  have base (z : ℕ) (hz : z < b+1) (hi : z ≠ i) : V z r = V z s := by
    by_cases h : z = b
    · simpa only [h] using gate
    · exact old z (by omega) hi
  exact diff (unread G (b+1) i tail ft none r s base o
    (by simp only [List.length_cons] at hout; omega) different)

private abbrev Row := Fin 8 → Bool
private def raw (i : ℕ) : Table := fun x => if h : i < 8 then x ⟨i,h⟩ else false
private def basis (n : ℕ) : List Table := (List.range n).map raw
private def eightEdges : List (Fin 8 × Fin 8) :=
  [(0,3),(0,4),(3,4),(1,5),(2,5),(1,6),(2,6),(5,6),(0,7),(1,7),(2,7),(3,7),(4,7),(5,7),(6,7)]
private def sevenEdges : List (Fin 8 × Fin 8) :=
  [(0,1),(0,2),(1,2),(3,4),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)]
private def graphTarget (es : List (Fin 8 × Fin 8)) (x : Row) : Bool :=
  es.any fun e => x e.1 && x e.2
private def t8 := graphTarget eightEdges
private def t7 := graphTarget sevenEdges
private def t6 (x : Row) : Bool :=
  Nat.testBit (4294967294 * 2 ^ 32 + 4293585600)
    (∑ i : Fin 6, if raw i x then 2 ^ (i : ℕ) else 0)

private def removeTwin (x : Row) : Row := ![x 0,x 3,false,x 1,x 2,x 4,x 5,x 6]
private def privateMap : List (List ℕ) := [[8, 1, 2, 0, 3, 4, 5, 8], [1, 8, 2, 0, 3, 4, 5, 8], [1, 2, 8, 0, 3, 4, 5, 8], [0, 3, 4, 8, 1, 2, 5, 8], [0, 3, 4, 1, 8, 2, 5, 8], [0, 3, 4, 1, 2, 8, 5, 8]]
private def removePrivate (k : Fin 6) (x : Row) : Row := fun j =>
  raw ((privateMap.getD k []).getD j 8) x

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma twinGivesSeven : ∀ x, t8 (removeTwin x) = t7 x := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma privateGivesSix : ∀ k x, t7 (removePrivate k x) = t6 x := by decide +kernel

private def asRow (m : ℕ) : Row := fun j => m.testBit j

private def testMasks : List ℕ := [2, 0, 4, 2, 2, 4, 2, 10, 2, 18, 2, 34, 2, 64, 4, 1, 1, 0, 1, 4, 1, 9, 1, 17, 1, 33, 1, 64, 2, 1, 1, 2, 1, 0, 1, 9, 1, 17, 1, 33, 1, 64, 16, 17, 16, 18, 16, 20, 16, 0, 32, 16, 16, 32, 16, 64, 8, 9, 8, 10, 8, 12, 32, 8, 8, 0, 8, 32, 8, 64, 8, 9, 8, 10, 8, 12, 16, 8, 8, 16, 8, 0, 8, 64, 2, 1, 1, 2, 1, 4, 1, 8, 1, 16, 1, 32, 1, 0]
private def testBase (i j : Fin 7) (c : Bool) : ℕ := testMasks.getD ((i.val*7 + (j.val : ℕ))*2+c.toNat) 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma sevenTest : ∀ i j : Fin 7, i ≠ j → ∀ c : Bool,
    let r := asRow (testBase i j c)
    let s := asRow (testBase i j c + 2 ^ i.val)
    t7 r ≠ t7 s ∧ raw j r = c ∧ raw j s = c ∧
      ∀ z : Fin 7, z ≠ i → raw z r = raw z s := by decide +kernel

private lemma restrictFacts (G : List Node) (V : ℕ → Table) (b : ℕ) (rho : Row → Row)
    (h : NetFacts V b G) : NetFacts (fun i x => V i (rho x)) b G := by
  induction G generalizing b with
  | nil => trivial
  | cons g G ih =>
    refine ⟨?_,ih (b+1) h.2⟩
    funext x
    exact congrFun h.1 (rho x)

private lemma realSensitivity (V : ℕ → Table) (o : ℕ) (q : Bool)
    (out : signed q (V o) = t7) (prim : ∀ i < 7, V i = raw i)
    (i j : Fin 7) (diff : i ≠ j) (c : Bool) : Sensitive V 7 o i j c := by
  let r := asRow (testBase i j c)
  let s := asRow (testBase i j c + 2^i.val)
  obtain ⟨sep,hr,hs,side⟩ := sevenTest i j diff c
  refine ⟨r,s,?_,?_,?_,?_⟩
  · intro eq
    apply sep
    rw [← out]
    change xor (V o r) q = xor (V o s) q
    rw [eq]
  · rw [prim _ j.isLt]
    exact hr
  · rw [prim _ j.isLt]
    exact hs
  · intro z hz hzi
    rw [prim z hz]
    exact side ⟨z,hz⟩ (fun h => hzi (congrArg Fin.val h))

private lemma earlierRead (w : List Table) (g : Node) (i : ℕ) (hi : i < w.length) :
    (netStep w g).getD i zeroTable = w.getD i zeroTable := by
  simp [netStep, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma readAdded (w : List Table) (g : Node) :
    (netStep w g).getD w.length zeroTable = (fun r => litVal w g.1 r && litVal w g.2 r) := by
  simp [netStep, List.getD_eq_getElem?_getD]

private lemma runFacts (P : List Node) (w : List Table) (valid : Bounds w.length P) :
    (∀ i < w.length, (P.foldl netStep w).getD i zeroTable = w.getD i zeroTable) ∧
    NetFacts (fun i => (P.foldl netStep w).getD i zeroTable) w.length P := by
  induction P generalizing w with
  | nil => exact ⟨fun _ _ => rfl, trivial⟩
  | cons g P ih =>
    obtain ⟨ordered, before, tail⟩ := tailBounds valid
    have hlen : (netStep w g).length = w.length+1 := by simp [netStep]
    obtain ⟨preserved,facts⟩ := ih (netStep w g) (hlen.symm ▸ tail)
    have old (i : ℕ) (hi : i < w.length) :
        (P.foldl netStep (netStep w g)).getD i zeroTable = w.getD i zeroTable :=
      (preserved i (by omega)).trans (earlierRead w g i hi)
    refine ⟨old, ?_, hlen ▸ facts⟩
    simp only [List.foldl_cons, old _ (lt_trans ordered before), old _ before]
    rw [preserved w.length (by omega),readAdded]
    rfl

private lemma basisLen (n : ℕ) : (basis n).length = n := by simp [basis]

private lemma basisRead {i n : ℕ} (hi : i < n) :
    (basis n).getD i zeroTable = raw i := by
  simp [basis,List.getD_eq_getElem?_getD,hi]

private lemma seed (n i : ℕ) (hi : i < n) : Encodes (basis n) [] (raw i) := by
  refine Or.inr ⟨(i,false), by simpa [runNet,basisLen] using hi, ?_⟩
  change raw i = signed false ((basis n).getD i zeroTable)
  rw [signedFalse,basisRead hi]

private def HasNet (n : ℕ) (T : Table) (budget : ℕ) : Prop :=
  ∃ P : List Node, ValidNet n P ∧ P.length ≤ budget ∧ Encodes (basis n) P T

private def Composite (n : ℕ) (T : Table) : Prop :=
  (∀ c : Bool, T ≠ fun _ => c) ∧ ∀ i < n, ∀ c : Bool, T ≠ signed c (raw i)

private lemma composite8 : Composite 8 t8 := by
  have h : (∀ c : Bool, t8 ≠ fun _ => c) ∧ ∀ i : Fin 8, ∀ c : Bool,
      t8 ≠ signed c (raw i) := by decide +kernel
  exact ⟨h.1, fun i hi => h.2 ⟨i,hi⟩⟩

private lemma composite7 : Composite 7 t7 := by
  have h : (∀ c : Bool, t7 ≠ fun _ => c) ∧ ∀ i : Fin 7, ∀ c : Bool,
      t7 ≠ signed c (raw i) := by decide +kernel
  exact ⟨h.1, fun i hi => h.2 ⟨i,hi⟩⟩

private lemma modelOfNet {n bound : ℕ} {T : Table} (hn : HasNet n T bound)
    (hc : Composite n T) :
    ∃ (P : List Node) (V : ℕ → Table) (o : ℕ) (q : Bool), Bounds n P ∧ P.length ≤ bound ∧
      n ≤ o ∧ o < n + P.length ∧ NetFacts V n P ∧
      (∀ i < n, V i = raw i) ∧ signed q (V o) = T := by
  obtain ⟨P,valid,size,enc⟩ := hn
  rcases enc with ⟨c,eq⟩ | ⟨⟨o,q⟩,ran,eq⟩
  · exact (hc.1 c eq).elim
  · let V := fun i => (runNet (basis n) P).getD i zeroTable
    obtain ⟨init,facts⟩ := runFacts P (basis n) ((basisLen n).symm ▸ valid)
    have hinit (i : ℕ) (hi : i < n) : V i = raw i :=
      (init i (by simpa [basisLen] using hi)).trans (basisRead hi)
    have eq' : signed q (V o) = T := eq.symm
    refine ⟨P,V,o,q,valid,size,?_,?_,basisLen n ▸ facts,hinit,eq'⟩
    · by_contra! bad
      exact hc.2 o bad q (by simpa [hinit o bad] using eq'.symm)
    · simpa [lengthRun,basisLen] using ran

private lemma reduceAt (n m cap save k o : ℕ) (G : List Node) (V : ℕ → Table)
    (q : Bool) (T : Table) (rho : Row → Row)
    (bounds : Bounds n G) (budget : G.length ≤ cap) (hout : o < n+G.length)
    (facts : NetFacts V n G) (oldInputs : ∀ i < n, V i = raw i)
    (init : ∀ i < n, Encodes (basis m) [] (fun x => raw i (rho x)))
    (fixed : (fun x => V k (rho x)) = fun _ => false)
    (output : (fun x => signed q (V o) (rho x)) = T)
    (pay : save ≤ uses k G) : HasNet m T (cap-save) := by
  let W : ℕ → Table := fun i x => V i (rho x)
  have initial (i : ℕ) (hi : i < n) : Encodes (basis m) [] (W i) := by
    simpa [W,oldInputs i hi] using init i hi
  have valid : ValidNet (basis m).length [] := by intro i hi; simp at hi
  obtain ⟨Q,ord,cost,all⟩ := compileFixed G [] W k n bounds (restrictFacts _ _ _ _ facts)
    valid initial false fixed
  have size := sumSpends G k
  have len : Q.length ≤ cap-save := by simp only [List.length_nil,Nat.zero_add] at cost; omega
  have out := encodeSign (all o hout) q
  exact ⟨Q,basisLen m ▸ ord,len,output ▸ out⟩

private lemma rawTwin : ∀ i : Fin 8, (fun x => raw i (removeTwin x)) = (fun _ => false) ∨
    ∃ j : Fin 7, (fun x => raw i (removeTwin x)) = raw j := by decide +kernel

private lemma rawPrivate : ∀ k : Fin 6, ∀ i : Fin 7,
    (fun x => raw i (removePrivate k x)) = (fun _ => false) ∨
    ∃ j : Fin 6, (fun x => raw i (removePrivate k x)) = raw j := by decide +kernel

private lemma chosenFixed : ∀ k : Fin 6,
    (fun x => raw k (removePrivate k x)) = (fun _ => false) := by decide +kernel

private lemma someUse {P : List Node} {V : ℕ → Table} {n o k : ℕ} (bounds : Bounds n P)
    (facts : NetFacts V n P) (hout : o < n+P.length) (different : o ≠ k)
    (r s : Row) (diff : V o r ≠ V o s)
    (base : ∀ i < n, i ≠ k → V i r = V i s) : 1 ≤ uses k P := by
  by_contra! zero
  have absent (g : Node) (hg : g ∈ P) : g.1.1 ≠ k ∧ g.2.1 ≠ k := by
    by_contra! bad
    have mem : g ∈ P.filter (fun g => decide (g.1.1 = k ∨ g.2.1 = k)) := by
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨hg,by tauto⟩
    have pos := List.length_pos_of_mem mem
    unfold uses at zero
    omega
  exact diff (unread P n k bounds facts absent r s base o hout different)

private lemma eightToSeven : HasNet 8 t8 13 → HasNet 7 t7 12 := by
  intro hn
  obtain ⟨G,V,o,q,bounds,budget,hlo,hout,facts,old,eq⟩ := modelOfNet hn composite8
  apply reduceAt 8 7 13 1 2 o G V q t7 removeTwin bounds budget hout facts old
  · intro i hi
    rcases rawTwin ⟨i,hi⟩ with h | ⟨j,h⟩
    · exact h ▸ encodesConstant [] false
    · exact h ▸ seed 7 j j.isLt
  · rw [old 2 (by decide)]
    rfl
  · funext x
    change signed q (V o) (removeTwin x) = _
    rw [eq,twinGivesSeven]
  · have sep : t8 (asRow 32) ≠ t8 (asRow 36) := by decide
    apply someUse bounds facts hout (by omega) (asRow 32) (asRow 36)
    · intro bad
      apply sep
      rw [← eq]
      simp [signed,bad]
    · have bits : ∀ i : Fin 8, i.val ≠ 2 → raw i (asRow 32) = raw i (asRow 36) := by decide
      intro i hi h2
      simpa [old i hi] using bits ⟨i,hi⟩ h2

private lemma sevenToSix : HasNet 7 t7 12 → HasNet 6 t6 10 := by
  intro hn
  obtain ⟨G,V,o,q,bounds,budget,hlo,hout,facts,old,eq⟩ := modelOfNet hn composite7
  cases G with
  | nil => simp at hout; omega
  | cons g G =>
    obtain ⟨hab,hb,_⟩ := tailBounds bounds
    have ha : g.1.1 < 6 := by omega
    let k : Fin 6 := ⟨g.1.1,ha⟩
    apply reduceAt 7 6 12 2 k o (g::G) V q t6 (removePrivate k) bounds budget hout facts old
    · intro i hi
      rcases rawPrivate k ⟨i,hi⟩ with h | ⟨j,h⟩
      · exact h ▸ encodesConstant [] false
      · exact h ▸ seed 6 j j.isLt
    · rw [old k (by omega)]
      exact chosenFixed k
    · funext x
      change signed q (V o) (removePrivate k x) = _
      rw [eq,privateGivesSix]
    · apply repeatsFirst g G 7 o k bounds facts hout (by change o ≠ g.1.1; omega)
      exact Or.inl ⟨rfl,realSensitivity V o q eq old ⟨g.1.1,by omega⟩ ⟨g.2.1,hb⟩
        (fun h => hab.ne (congrArg Fin.val h)) g.2.2⟩


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
private def primaryWires : List Table := basis 8
private def Source (gs : List Table) (v : Table) : Prop :=
  v = zeroTable ∨ v ∈ primaryWires ∨ v ∈ gs
private def Available (gs : List Table) (v : Table) : Prop :=
  Source gs v ∨ ∃ u, Source gs u ∧ v = fun r => !(u r)
private def AndLog : List Table → Prop
  | [] => True
  | v :: gs => AndLog gs ∧ ∃ a b : Table,
      Available gs a ∧ Available gs b ∧ v = fun r => a r && b r

private lemma availableZero (gs : List Table) : Available gs zeroTable :=
  Or.inl (Or.inl rfl)

private lemma availableNot {gs : List Table} {a : Table} (h : Available gs a) :
    Available gs (fun r => !(a r)) := by
  rcases h with h | ⟨b, hb, rfl⟩
  · exact Or.inr ⟨a, h, rfl⟩
  · have eq : (fun r => !(!b r)) = b := by funext r; simp
    rw [eq]
    exact Or.inl hb

private lemma availableCons {gs : List Table} {a v : Table} (h : Available gs a) :
    Available (v :: gs) a := by
  have extend : ∀ t, Source gs t → Source (v :: gs) t := by
    rintro t (h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h))
  rcases h with h | ⟨b, hb, rfl⟩
  · exact Or.inl (extend _ h)
  · exact Or.inr ⟨b, extend _ hb, rfl⟩

private def readGate (g : Gate) (w : List Table) : Table :=
  fun r => g.op.eval (g.inputs.map fun i => (w.getD i zeroTable) r)

private def binaryCost (g : Gate) : ℕ := match g.op with | .not => 0 | _ => 1

private lemma representGate {gs w : List Table} (good : AndLog gs)
    (wires : ∀ i, Available gs (w.getD i zeroTable))
    (g : Gate) (ops : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (arity : g.inputs.length ≤ 2) :
    ∃ next : List Table, AndLog next ∧ next.length ≤ gs.length + binaryCost g ∧
      (∀ v, Available gs v → Available next v) ∧ Available next (readGate g w) := by
  obtain ⟨op, ins⟩ := g
  change op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) at ops
  change ins.length ≤ 2 at arity
  rcases ops with hand | hor | hnot
  · subst op
    cases ins with
    | nil => exact ⟨gs, good, by simp [binaryCost], fun _ h => h, availableNot (availableZero gs)⟩
    | cons i tail =>
      cases tail with
      | nil =>
        have eq : readGate ⟨.and, [i]⟩ w = w.getD i zeroTable := by
          funext r
          simp [readGate, GateOp.eval]
        exact ⟨gs, good, by simp [binaryCost], fun _ h => h, eq ▸ wires i⟩
      | cons j tail =>
        cases tail with
        | cons _ _ => simp at arity
        | nil =>
          let v : Table := fun r => (w.getD i zeroTable) r && (w.getD j zeroTable) r
          refine ⟨v :: gs, ⟨good, _, _, wires i, wires j, rfl⟩, by simp [binaryCost],
            fun _ h => availableCons h, ?_⟩
          refine Or.inl (Or.inr (Or.inr (List.mem_cons.mpr (Or.inl ?_))))
          funext r
          simp [v, readGate, GateOp.eval]
  · subst op
    cases ins with
    | nil => exact ⟨gs, good, by simp [binaryCost], fun _ h => h, availableZero gs⟩
    | cons i tail =>
      cases tail with
      | nil =>
        have eq : readGate ⟨.or, [i]⟩ w = w.getD i zeroTable := by
          funext r
          simp [readGate, GateOp.eval]
        exact ⟨gs, good, by simp [binaryCost], fun _ h => h, eq ▸ wires i⟩
      | cons j tail =>
        cases tail with
        | cons _ _ => simp at arity
        | nil =>
          let v : Table := fun r => !(w.getD i zeroTable r) && !(w.getD j zeroTable r)
          refine ⟨v :: gs, ⟨good, _, _, availableNot (wires i), availableNot (wires j), rfl⟩,
            by simp [binaryCost], fun _ h => availableCons h, ?_⟩
          refine Or.inr ⟨v, Or.inr (Or.inr (by simp)), ?_⟩
          funext r
          simp [v, readGate, GateOp.eval]
  · subst op
    cases ins with
    | nil => exact ⟨gs, good, by simp [binaryCost], fun _ h => h, availableNot (availableZero gs)⟩
    | cons i _ =>
      exact ⟨gs, good, by simp [binaryCost], fun _ h => h, availableNot (wires i)⟩

private lemma availableRead {gs w : List Table} (h : ∀ v ∈ w, Available gs v) (i : ℕ) :
    Available gs (w.getD i zeroTable) := by
  by_cases hi : i < w.length
  · simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using
      h w[i] (List.getElem_mem hi)
  · simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : w.length ≤ i)] using
      availableZero gs

private def extendWires (w : List Table) (g : Gate) : List Table := w ++ [readGate g w]

private lemma representGates (gates : List Gate) (w gs : List Table) (good : AndLog gs)
    (wires : ∀ v ∈ w, Available gs v)
    (fan : ∀ g ∈ gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
      g.inputs.length ≤ 2) :
    ∃ next : List Table, AndLog next ∧ next.length ≤ gs.length + (gates.map binaryCost).sum ∧
      ∀ v ∈ gates.foldl extendWires w, Available next v := by
  induction gates generalizing gs w with
  | nil => exact ⟨gs, good, by simp, wires⟩
  | cons g tail ih =>
    obtain ⟨op, len⟩ := fan g (by simp)
    obtain ⟨mid, hmid, bound, keep, newWire⟩ := representGate good (availableRead wires) g op len
    have memMid : ∀ v ∈ extendWires w g, Available mid v := by
      intro v hv
      simp only [extendWires, List.mem_append, List.mem_singleton] at hv
      rcases hv with hv | rfl
      · exact keep _ (wires v hv)
      · exact newWire
    obtain ⟨next, valid, size, mem⟩ := ih (extendWires w g) mid hmid memMid
      (fun h hh => fan h (List.mem_cons_of_mem _ hh))
    refine ⟨next, valid, ?_, mem⟩
    simp only [List.map_cons, List.sum_cons]
    omega

private lemma binaryCostBound (gates : List Gate) : (gates.map binaryCost).sum ≤ gates.length := by
  induction gates with
  | nil => simp
  | cons g t ih =>
    have h : binaryCost g ≤ 1 := by
      unfold binaryCost
      split <;> decide
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

private lemma costWhenNot (gates : List Gate) (h : ∃ g ∈ gates, g.op = GateOp.not) :
    (gates.map binaryCost).sum < gates.length := by
  induction gates with
  | nil => simp at h
  | cons g t ih =>
    obtain ⟨a, ha, hop⟩ := h
    rcases List.mem_cons.mp ha with rfl | hin
    · have hzero : binaryCost a = 0 := by simp [binaryCost, hop]
      simpa [hzero] using Nat.lt_succ_of_le (binaryCostBound t)
    · have hcost : binaryCost g ≤ 1 := by unfold binaryCost; split <;> decide
      have ht := ih ⟨a, hin, hop⟩
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega

private lemma mapRead (w : List Table) (i : ℕ) (r : Row) :
    ((w.map fun v => v r).getD i false) = (w.getD i zeroTable) r := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[i]? <;> rfl

private lemma mapFold (gates : List Gate) (w : List Table) (r : Row) :
    ((gates.foldl extendWires w).map fun v => v r) =
      gates.foldl (fun a g => a ++ [g.op.eval (g.inputs.map fun i => a.getD i false)])
        (w.map fun v => v r) := by
  induction gates generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons, ih, extendWires, List.map_append, List.map_cons, List.map_nil,
      readGate, mapRead]

private lemma representCircuit (C : Circuit) (fan : FanInTwo C)
    (hnot : ∃ g ∈ C.gates, g.op = GateOp.not) :
    ∃ gs : List Table, AndLog gs ∧ gs.length < C.size ∧
      Available gs (fun r => C.eval (List.ofFn r)) := by
  obtain ⟨gs, valid, bound, wires⟩ := representGates C.gates primaryWires [] trivial
    (fun v hv => Or.inl (Or.inr (Or.inl hv))) fan
  have size := costWhenNot C.gates hnot
  simp only [List.length_nil, Nat.zero_add] at bound
  refine ⟨gs, valid, lt_of_le_of_lt bound size, ?_⟩
  have output := availableRead wires C.output
  convert output using 1
  funext r
  rw [← mapRead, mapFold]
  rfl

private lemma regularize (gs : List Table) (valid : AndLog gs) :
    ∃ P : List Node, ValidNet 8 P ∧ P.length ≤ gs.length ∧ ∀ v, Available gs v → Encodes (basis 8) P v := by
  have inputs {P : List Node} (a : Table) (h : a ∈ primaryWires) : Encodes (basis 8) P a := by
    obtain ⟨i,hi,eq⟩ := List.mem_map.mp h
    subst a
    have low : i < 8 := List.mem_range.mp hi
    have ex (G : List Node) (w : List Table) : ∀ i < w.length,
        (G.foldl netStep w).getD i zeroTable = w.getD i zeroTable := by
      induction G generalizing w with
      | nil => intros; rfl
      | cons g gs ih =>
        intro i hi
        exact (ih (netStep w g) i (by simp [netStep]; omega)).trans (earlierRead w g i hi)
    refine Or.inr ⟨(i,false),by simp [lengthRun,basisLen]; omega,?_⟩
    change raw i = signed false ((P.foldl netStep (basis 8)).getD i zeroTable)
    rw [signedFalse,ex _ _ i (by simpa [basisLen] using low),basisRead low]
  induction gs with
  | nil =>
    refine ⟨[], by intro i hi; simp at hi, by simp, ?_⟩
    have raw : ∀ v, Source [] v → Encodes (basis 8) [] v := by
      rintro v (rfl | h | h)
      · exact encodesConstant [] false
      · exact inputs _ h
      · simp at h
    rintro v (h | ⟨u,hu,rfl⟩)
    · exact raw _ h
    · exact encodesNeg (raw _ hu)
  | cons g gs ih =>
    obtain ⟨old, a,b,ha,hb,rfl⟩ := valid
    obtain ⟨P,hP,len,enc⟩ := ih old
    obtain ⟨Q,hQ,bound,keep,out⟩ := representAnd ((basisLen 8).symm ▸ hP) (enc _ ha) (enc _ hb)
    refine ⟨Q,(basisLen 8) ▸ hQ,by simp; omega, ?_⟩
    have raw : ∀ v, Source ((fun r => a r && b r) :: gs) v → Encodes (basis 8) Q v := by
      rintro v (h | h | h)
      · exact keep _ (enc _ (Or.inl (Or.inl h)))
      · exact keep _ (enc _ (Or.inl (Or.inr (Or.inl h))))
      · rcases List.mem_cons.mp h with rfl | h
        · exact out
        · exact keep _ (enc _ (Or.inl (Or.inr (Or.inr h))))
    rintro v (h | ⟨u,hu,rfl⟩)
    · exact raw _ h
    · exact encodesNeg (raw _ hu)

private def net : List Gate :=
  [⟨.or,[1,2]⟩, ⟨.or,[0,3]⟩, ⟨.and,[0,3]⟩, ⟨.and,[4,9]⟩,
   ⟨.or,[10,11]⟩, ⟨.or,[5,6]⟩, ⟨.and,[5,6]⟩, ⟨.and,[8,13]⟩,
   ⟨.or,[14,15]⟩, ⟨.or,[9,4]⟩, ⟨.or,[13,8]⟩, ⟨.or,[17,18]⟩,
   ⟨.and,[7,19]⟩, ⟨.or,[12,16]⟩, ⟨.or,[21,20]⟩]

private lemma netMonotone : ∀ g ∈ net,
    (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [net, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨by simp,by decide⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private lemma netCorrect : ∀ x : Fin 8 → Bool, Circuit.eval ⟨net,22⟩ (List.ofFn x) =
    decide (∃ i < ([0, 3, 0, 4, 3, 4, 1, 5, 2, 5, 1, 6, 2, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 3, 4, 1, 5, 2, 5, 1, 6, 2, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 3, 4, 1, 5, 2, 5, 1, 6, 2, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true) := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private lemma targetAgrees : ∀ x : Row, t8 x = decide (∃ i < ([0, 3, 0, 4, 3, 4, 1, 5, 2, 5, 1, 6, 2, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 3, 4, 1, 5, 2, 5, 1, 6, 2, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 3, 4, 1, 5, 2, 5, 1, 6, 2, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true) := by decide +kernel


namespace LmetaNeeded

def needed (b o : Nat) : List (Nat × Nat) → Finset Nat
  | [] => {o}
  | p :: gs =>
    let future := needed (b+1) o gs
    if b ∈ future then insert p.1 (insert p.2 (future.erase b)) else future

def dependencies {α : Type*} (u v : Nat → α) (b : Nat) : List (Nat × Nat) → Prop
  | [] => True
  | p :: gs =>
    (u p.1 = v p.1 → u p.2 = v p.2 → u b = v b) ∧ dependencies u v (b+1) gs

theorem factor {α : Type*} {u v : Nat → α} (b o : Nat) (gs : List (Nat × Nat))
    (hd : dependencies u v b gs) (h : ∀ x ∈ needed b o gs, u x = v x) :
    u o = v o := by
  induction gs generalizing b with
  | nil => exact h o (by simp [needed])
  | cons p gs ih =>
    obtain ⟨step, hd⟩ := hd
    apply ih (b+1) hd
    intro x hx
    by_cases hb : b ∈ needed (b+1) o gs
    · by_cases he : x = b
      · subst x
        apply step
        · exact h _ (by simp [needed,hb])
        · exact h _ (by simp [needed,hb])
      · exact h x (by simp [needed,hb,he,hx])
    · exact h x (by simpa [needed,hb] using hx)

theorem separates {α : Type*} {u v : Nat → α} (b o : Nat) (gs : List (Nat × Nat))
    (hd : dependencies u v b gs) (h : u o ≠ v o) :
    ∃ x ∈ needed b o gs, u x ≠ v x := by
  by_contra! hn
  exact h (factor b o gs hd hn)

def ordered (b : Nat) : List (Nat × Nat) → Prop
  | [] => True
  | p :: gs => p.1 < b ∧ p.2 < b ∧ p.1 ≠ p.2 ∧ ordered (b+1) gs

theorem needed_lt (b o : Nat) (gs : List (Nat × Nat)) (ho : ordered b gs)
    (hend : o < b+gs.length) : ∀ x ∈ needed b o gs, x < b := by
  induction gs generalizing b with
  | nil => simpa [needed] using hend
  | cons p gs ih =>
    obtain ⟨ha,hb,_,ho⟩ := ho
    have H := ih (b+1) ho (by simp at hend; omega)
    intro x hx
    by_cases hn : b ∈ needed (b+1) o gs
    · simp only [needed,hn,ite_true,Finset.mem_insert,Finset.mem_erase] at hx
      rcases hx with rfl | rfl | ⟨hne,hx⟩
      · exact ha
      · exact hb
      · have := H x hx
        omega
    · simp only [needed,hn,ite_false] at hx
      have hne : x ≠ b := fun h => hn (h ▸ hx)
      have := H x hx
      omega

def kept (b o : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | _ :: gs => (if b ∈ needed (b+1) o gs then 1 else 0) + kept (b+1) o gs

def retained (b o : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | p :: gs =>
    let future := needed (b+1) o gs
    (if b ∈ future then (({p.1,p.2} : Finset Nat) ∩ future.erase b).card else 0)
      + retained (b+1) o gs

theorem count (b o : Nat) (gs : List (Nat × Nat)) (ho : ordered b gs) :
    (needed b o gs).card + retained b o gs = 1 + kept b o gs := by
  induction gs generalizing b with
  | nil => simp [needed,retained,kept]
  | cons p gs ih =>
    obtain ⟨ha,hb,hd,ho⟩ := ho
    have h := ih (b+1) ho
    by_cases hn : b ∈ needed (b+1) o gs
    · let f := needed (b+1) o gs
      have he : (f.erase b).card + 1 = f.card := Finset.card_erase_add_one hn
      have hp : ({p.1,p.2} : Finset Nat).card = 2 := by simp [hd]
      have hc := Finset.card_union_add_card_inter ({p.1,p.2} : Finset Nat) (f.erase b)
      have heq : insert p.1 (insert p.2 (f.erase b)) =
          ({p.1,p.2} : Finset Nat) ∪ f.erase b := by ext; simp
      simp only [needed,retained,kept,hn,ite_true]
      change (insert p.1 (insert p.2 (f.erase b))).card + ((({p.1,p.2} : Finset Nat) ∩ f.erase b).card + retained (b+1) o gs) = _
      rw [heq]
      change f.card + retained (b+1) o gs = 1 + kept (b+1) o gs at h
      omega
    · simpa [needed,retained,kept,hn] using h

theorem kept_le (b o : Nat) (gs : List (Nat × Nat)) : kept b o gs ≤ gs.length := by
  induction gs generalizing b with
  | nil => simp [kept]
  | cons p gs ih =>
    have h := ih (b+1)
    simp only [kept,List.length_cons]
    split <;> omega

theorem at_most_three (o : Nat) (gs : List (Nat × Nat)) (ho : ordered 6 gs)
    (hg : gs.length ≤ 8) (hi : 6 ≤ (needed 6 o gs).card) :
    retained 6 o gs ≤ 3 := by
  have := count 6 o gs ho
  have := kept_le 6 o gs
  omega

theorem all_inputs {α : Type*} (b o : Nat) (gs : List (Nat × Nat))
    (ho : ordered b gs) (hend : o < b+gs.length)
    (hess : ∀ i < b, ∃ u v : Nat → α, dependencies u v b gs ∧ u o ≠ v o ∧
      ∀ x < b, u x ≠ v x → x = i) :
    needed b o gs = Finset.range b := by
  ext i
  constructor
  · intro hi
    exact Finset.mem_range.mpr (needed_lt b o gs ho hend i hi)
  · intro hi
    obtain ⟨u,v,hd,hn,hu⟩ := hess i (Finset.mem_range.mp hi)
    obtain ⟨x,hx,hne⟩ := separates b o gs hd hn
    exact hu x (needed_lt b o gs ho hend x hx) hne ▸ hx

theorem dependencies_drop {α : Type*} {u v : Nat → α}
    (n j : Nat) (gs : List (Nat × Nat)) (h : dependencies u v n gs) :
    dependencies u v (n+j) (gs.drop j) := by
  induction j generalizing n gs with
  | zero => simpa using h
  | succ j ih =>
    cases gs with
    | nil => trivial
    | cons p gs =>
      have H := ih (n+1) gs h.2
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using H

theorem boundary_separates {α : Type*} {u v : Nat → α}
    (n j o : Nat) (gs : List (Nat × Nat)) (h : dependencies u v n gs) (hne : u o ≠ v o) :
    ∃ i ∈ needed (n+j) o (gs.drop j), u i ≠ v i :=
  separates _ _ _ (dependencies_drop n j gs h) hne

end LmetaNeeded
namespace LmetaSearch

open LmetaNeeded

def keep (flag : Bool) (x : Nat) : List Nat := if flag then [x] else []

private theorem decompositions (f : Finset Nat) (b a c : Nat)
    (hb : b ∈ f) (ha : a ≠ b) (hc : c ≠ b) (hd : a ≠ c) :
    let r := ((f.erase b).erase a).erase c
    (insert a (insert c (f.erase b))).toList.Perm (a :: c :: r.toList) ∧
      f.toList.Perm (b :: (keep (decide (a∈f)) a ++ keep (decide (c∈f)) c ++ r.toList)) := by
  dsimp only
  let r := ((f.erase b).erase a).erase c
  have ar : a ∉ r := by simp [r]
  have cr : c ∉ r := by simp [r]
  have br : b ∉ r := by simp [r]
  have dr := r.nodup_toList
  constructor
  · apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (by simpa [r,hd] using (show (a :: c :: r.toList).Nodup by simp [hd,ar,cr,dr]))).2
    intro i
    simp [r]
    grind
  · change f.toList.Perm (b :: (keep _ a ++ keep _ c ++ r.toList))
    by_cases af : a ∈ f <;> by_cases cf : c ∈ f
    all_goals
      simp only [af,cf,decide_true,decide_false,keep,ite_true,ite_false,Bool.false_eq_true,List.cons_append,List.nil_append]
      apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (by simp [hd,Ne.symm ha,Ne.symm hc,ar,cr,br,dr])).2
      intro i
      simp [r]
      grind

def gateWords (sign : Bool → Nat → Nat) (w : Nat → Nat) (b : Nat) : List (Nat × Nat) → Prop
  | [] => True
  | p :: gs => (∃ nx ny, w b = sign nx (w p.1) &&& sign ny (w p.2)) ∧
    gateWords sign w (b+1) gs

def covers (feasible : List Nat → Bool) (w : Nat → Nat) (b o : Nat)
    (gs : List (Nat × Nat)) : Prop :=
  ∀ j ≤ gs.length, ∀ s : List Nat,
    s.Perm ((needed (b+j) o (gs.drop j)).toList.map w) → feasible s = true

theorem accept
    (feasible : List Nat → Bool) (sign : Bool → Nat → Nat)
    (step : Nat → List Nat → (List Nat → Bool) → Bool)
    (search : Nat → Nat → List Nat → Bool)
    (search0 : ∀ left s, search 0 left s = feasible s)
    (searchS : ∀ d left s, search (d+1) left s =
      (feasible s && (s.length == 1 || step left s (search d (left-1)))))
    (stepOK : ∀ {left x y : Nat} {s rest : List Nat} {p : List Nat → Bool}
      (nx ny kx ky : Bool), s.Perm (x :: y :: rest) →
      (keep kx x ++ keep ky y ++ rest).length < left →
      (∀ s', s'.Perm ((sign nx x &&& sign ny y) :: (keep kx x ++ keep ky y ++ rest)) →
        p s' = true) → step left s p = true)
    (w : Nat → Nat) (b o d left : Nat) (gs : List (Nat × Nat)) (s : List Nat)
    (order : ordered b gs) (gates : gateWords sign w b gs) (cov : covers feasible w b o gs)
    (budget : gs.length ≤ left)
    (state : s.Perm ((needed b o gs).toList.map w)) : search d left s = true := by
  induction gs generalizing b d left s with
  | nil =>
    have hf := cov 0 (by simp) s (by simpa using state)
    have hl := state.length_eq
    simp [needed] at hl
    cases d with
    | zero => simpa [search0] using hf
    | succ d => simp [searchS,hf,hl]
  | cons p gs ih =>
    obtain ⟨ha,hc,hd,ord⟩ := order
    obtain ⟨⟨nx,ny,gate⟩,gates⟩ := gates
    have hf := cov 0 (by simp) s (by simpa using state)
    have cov' : covers feasible w (b+1) o gs := by
      intro j hj t ht
      apply cov (j+1) (by simp; omega) t
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ht
    have bud : gs.length+1 ≤ left := budget
    by_cases hb : b ∈ needed (b+1) o gs
    · cases d with
      | zero => simpa [search0] using hf
      | succ d =>
        rw [searchS,hf]
        simp only [Bool.true_and, Bool.or_eq_true]
        right
        let f := needed (b+1) o gs
        let r := ((f.erase b).erase p.1).erase p.2
        let kx := decide (p.1 ∈ f)
        let ky := decide (p.2 ∈ f)
        obtain ⟨bef,aft⟩ := decompositions f b p.1 p.2 hb (by omega) (by omega) hd
        have hbefore : s.Perm (w p.1 :: w p.2 :: r.toList.map w) := by
          apply state.trans
          simpa [needed,hb,f,r] using bef.map w
        have hafter : (f.toList.map w).Perm
            (w b :: (keep kx (w p.1) ++ keep ky (w p.2) ++ r.toList.map w)) := by
          have hmap (k : Bool) (x : Nat) : (keep k x).map w = keep k (w x) := by cases k <;> simp [keep]
          simpa only [List.map_cons,List.map_append,hmap,kx,ky,r] using aft.map w
        apply stepOK nx ny kx ky hbefore
        · have h := hafter.length_eq
          have h1 := count (b+1) o gs ord
          have h2 := kept_le (b+1) o gs
          simp only [List.length_map,Finset.length_toList,List.length_cons] at h
          change f.card + _ = _ at h1
          omega
        · intro t ht
          rw [← gate] at ht
          exact ih (b+1) d (left-1) t ord gates cov' (by omega) (ht.trans hafter.symm)
    · have hs : s.Perm ((needed (b+1) o gs).toList.map w) := by
        simpa [needed,hb] using state
      exact ih (b+1) d left s ord gates cov' (by omega) hs

end LmetaSearch

private def IsConst (v : Table) : Prop := ∃ c : Bool, v = fun _ => c

private def PrefixFree (V : ℕ → Table) (b : ℕ) : Prop :=
  IsConst (V b) ∨ ∃ i < b, ∃ q : Bool, V b = signed q (V i)

private noncomputable def saving (V : ℕ → Table) (b : ℕ) : ℕ := by
  classical
  exact if PrefixFree V b then 1 else 0

private noncomputable def freeCount (V : ℕ → Table) : ℕ → List Node → ℕ
  | _, [] => 0
  | b, _ :: gs => saving V b + freeCount V (b+1) gs

private lemma savingOne {V : ℕ → Table} {b : ℕ} (h : PrefixFree V b) : saving V b = 1 := by
  classical
  simp [saving,h]

private lemma freeEncoding {P : List Node} {V : ℕ → Table} {b : ℕ}
    (prior : ∀ i < b, Encodes inputs P (V i)) (h : PrefixFree V b) :
    Encodes inputs P (V b) := by
  rcases h with ⟨c,h⟩ | ⟨i,hi,q,h⟩
  · exact h ▸ encodesConstant P c
  · exact h ▸ encodeSign (prior i hi) q

private lemma compileFree (G P : List Node) (V : ℕ → Table) (b : ℕ)
    (bounds : Bounds b G) (facts : NetFacts V b G)
    (good : ValidNet inputs.length P) (prior : ∀ i < b, Encodes inputs P (V i)) :
    ∃ Q : List Node, ValidNet inputs.length Q ∧
      Q.length + freeCount V b G ≤ P.length + G.length ∧
      ∀ i < b + G.length, Encodes inputs Q (V i) := by
  classical
  induction G generalizing b P with
  | nil => exact ⟨P,good,by simp [freeCount],by simpa using prior⟩
  | cons g G ih =>
    obtain ⟨ab,bb,tail⟩ := tailBounds bounds
    obtain ⟨eq,ft⟩ := facts
    have mid : ∃ Q : List Node, ValidNet inputs.length Q ∧ Q.length + saving V b ≤ P.length + 1 ∧
        (∀ t, Encodes inputs P t → Encodes inputs Q t) ∧ Encodes inputs Q (V b) := by
      by_cases h : PrefixFree V b
      · exact ⟨P,good,by simp [saving,h],fun _ t => t,freeEncoding prior h⟩
      · obtain ⟨Q,hQ,len,old,newWire⟩ := representAnd good (encodeSign (prior _ (ab.trans bb)) g.1.2)
          (encodeSign (prior _ bb) g.2.2)
        exact ⟨Q,hQ,by simpa [saving,h] using len,old,eq ▸ newWire⟩
    obtain ⟨M,hM,mCost,keep,out⟩ := mid
    have next (i : ℕ) (hi : i < b+1) : Encodes inputs M (V i) := by
      by_cases h : i = b
      · simpa only [h] using out
      · exact keep _ (prior _ (by omega))
    obtain ⟨Q,hQ,cost,upto⟩ := ih M (b+1) tail ft hM next
    refine ⟨Q,hQ,?_,?_⟩
    · simp only [freeCount,List.length_cons]
      omega
    · intro i hi
      exact upto i (by simp only [List.length_cons] at hi; omega)

private lemma constPort {V : ℕ → Table} {b : ℕ} {g : Node}
    (ab : g.1.1 < b) (bb : g.2.1 < b)
    (eq : V b = fun r => signed g.1.2 (V g.1.1) r && signed g.2.2 (V g.2.1) r)
    (h : IsConst (V g.1.1) ∨ IsConst (V g.2.1)) : PrefixFree V b := by
  rcases h with ⟨c,ha⟩ | ⟨c,hb⟩
  · by_cases act : xor c g.1.2 = true
    · refine Or.inr ⟨g.2.1,bb,g.2.2,?_⟩
      rw [eq,ha]
      funext r
      simp [signed,act]
    · refine Or.inl ⟨false,?_⟩
      rw [eq,ha]
      funext r
      simp [signed,Bool.eq_false_iff.mpr act]
  · by_cases act : xor c g.2.2 = true
    · refine Or.inr ⟨g.1.1,ab,g.1.2,?_⟩
      rw [eq,hb]
      funext r
      simp [signed,act]
    · refine Or.inl ⟨false,?_⟩
      rw [eq,hb]
      funext r
      simp [signed,Bool.eq_false_iff.mpr act]

private def gateRefs (g : Node) : ℕ × ℕ := (g.1.1,g.2.1)

private noncomputable def constIds (V : ℕ → Table) (s : Finset ℕ) : Finset ℕ := by
  classical
  exact s.filter (fun i => IsConst (V i))

private lemma constInsert (V : ℕ → Table) (s : Finset ℕ) (a : ℕ) :
    constIds V (insert a s) = @ite _ (IsConst (V a)) (Classical.propDecidable _) (insert a (constIds V s)) (constIds V s) := by
  classical
  by_cases h : IsConst (V a) <;> ext x <;> simp [constIds,h] <;> grind

private lemma futureFreeBound (G : List Node) (V : ℕ → Table) (b o : ℕ)
    (bounds : Bounds b G) (facts : NetFacts V b G) (fin : ¬ IsConst (V o)) :
    (constIds V (LmetaNeeded.needed b o (G.map gateRefs))).card ≤ freeCount V b G := by
  classical
  induction G generalizing b with
  | nil => simp [constIds,LmetaNeeded.needed,freeCount,fin]
  | cons g G ih =>
    obtain ⟨ab,bb,tail⟩ := tailBounds bounds
    obtain ⟨eq,ft⟩ := facts
    have rest := ih (b+1) tail ft
    let future := LmetaNeeded.needed (b+1) o (G.map gateRefs)
    change (constIds V future).card ≤ freeCount V (b+1) G at rest
    by_cases used : b ∈ future
    · have cut : constIds V (future.erase b) = (constIds V future).erase b := by
        ext x
        simp [constIds]
        tauto
      change (constIds V (if b ∈ future then insert g.1.1 (insert g.2.1 (future.erase b)) else future)).card ≤
        saving V b + freeCount V (b+1) G
      rw [if_pos used,constInsert,constInsert,cut]
      have eraseLe : ((constIds V future).erase b).card ≤ (constIds V future).card :=
        Finset.card_le_card (Finset.erase_subset _ _)
      by_cases ca : IsConst (V g.1.1) <;> by_cases cb : IsConst (V g.2.1)
      · have outConst : IsConst (V b) := by
          obtain ⟨c,ha⟩ := ca
          obtain ⟨d,hb⟩ := cb
          exact ⟨xor c g.1.2 && xor d g.2.2,by rw [eq,ha,hb]; rfl⟩
        have bmem : b ∈ constIds V future := by simp [constIds,used,outConst]
        have card := Finset.card_erase_add_one bmem
        have save := savingOne (Or.inl outConst : PrefixFree V b)
        simp only [ca,cb,ite_true]
        have lb := Finset.card_insert_le g.2.1 ((constIds V future).erase b)
        have la := Finset.card_insert_le g.1.1 (insert g.2.1 ((constIds V future).erase b))
        omega
      · have save := savingOne (constPort (ab.trans bb) bb eq (Or.inl ca))
        simp only [ca,cb,ite_true,ite_false]
        have la := Finset.card_insert_le g.1.1 ((constIds V future).erase b)
        omega
      · have save := savingOne (constPort (ab.trans bb) bb eq (Or.inr cb))
        simp only [ca,cb,ite_true,ite_false]
        have lb := Finset.card_insert_le g.2.1 ((constIds V future).erase b)
        omega
      · simp only [ca,cb,ite_false]
        omega
    · change (constIds V (if b ∈ future then insert g.1.1 (insert g.2.1 (future.erase b)) else future)).card ≤
        saving V b + freeCount V (b+1) G
      simp only [used,ite_false]
      omega

private lemma freeSplit (V : ℕ → Table) (b : ℕ) (p q : List Node) :
    freeCount V b (p++q) = freeCount V b p + freeCount V (b+p.length) q := by
  induction p generalizing b with
  | nil => simp [freeCount]
  | cons a p ih =>
    simp only [List.cons_append,freeCount,ih,List.length_cons]
    rw [show b+1+p.length = b+(p.length+1) by omega]
    omega

private lemma suffixSetup (pre suf : List Node) (V : ℕ → Table) (n : ℕ)
    (bounds : Bounds n (pre++suf)) (facts : NetFacts V n (pre++suf)) :
    Bounds (n+pre.length) suf ∧ NetFacts V (n+pre.length) suf := by
  induction pre generalizing n with
  | nil => simpa using And.intro bounds facts
  | cons g pre ih =>
    obtain ⟨_,_,tail⟩ := tailBounds bounds
    obtain ⟨_,rest⟩ := facts
    have h := ih (n+1) tail rest
    simpa only [List.length_cons,show n+1+pre.length = n+(pre.length+1) by omega] using h

private lemma prefixEliminate (pre suf : List Node) (V : ℕ → Table) (n m o E lower cap : ℕ)
    (T : Table) (p : Bool)
    (bounds : Bounds n (pre++suf)) (facts : NetFacts V n (pre++suf))
    (seeded : ∀ i < n, Encodes (basis m) [] (V i))
    (out : signed p (V o) = T) (hout : o < n + (pre++suf).length) (nonconst : ¬ IsConst (V o))
    (minCost : ∀ cost, HasNet m T cost → lower ≤ cost)
    (budget : (pre++suf).length ≤ cap) (saved : E ≤ freeCount V n pre) :
    E + (constIds V (LmetaNeeded.needed (n+pre.length) o (suf.map gateRefs))).card + lower ≤ cap := by
  have valid : ValidNet (basis m).length [] := by intro i hi; simp at hi
  obtain ⟨Q,hQ,sz,vs⟩ := compileFree (pre++suf) [] V n bounds facts valid seeded
  have generated := encodeSign (vs o hout) p
  have min := minCost Q.length ⟨Q,basisLen m ▸ hQ,le_rfl,out ▸ generated⟩
  obtain ⟨sb,sf⟩ := suffixSetup pre suf V n bounds facts
  have remain := futureFreeBound suf V (n+pre.length) o sb sf nonconst
  rw [freeSplit] at sz
  simp only [List.length_nil,Nat.zero_add] at sz
  omega

namespace FiveCuts
def low : Nat := 2^32-1
def full : Nat := 2^64-1
def diff (x : Nat) : Nat := (x ^^^ (x >>> 32)) &&& low
def cov (s : List Nat) : Nat := s.foldl (fun a x => a ||| diff x) 0
def feasible (s : List Nat) : Bool := cov s == low
def phase (neg : Bool) (x : Nat) := if neg then full ^^^ x else x
def retained (keep : Bool) (x : Nat) : List Nat := if keep then [x] else []

def picks : List Nat → List (Nat × List Nat)
  | [] => []
  | a :: as => (a, as) :: (picks as).map (fun (b, bs) => (b, a :: bs))

def pairs : List Nat → List (Nat × Nat × List Nat)
  | [] => []
  | a :: as => (picks as).map (fun (b, bs) => (a, b, bs)) ++
      (pairs as).map (fun (x, y, bs) => (x, y, a :: bs))

def outcomes (left a b : Nat) (rest : List Nat) : List (List Nat) :=
  [rest, a :: rest, b :: rest, a :: b :: rest].flatMap (fun t =>
    if t.length < left then
      [a &&& b, phase true a &&& b, a &&& phase true b, phase true a &&& phase true b].map
        (fun w => w :: t)
    else [])

def children (left : Nat) (s : List Nat) : List (List Nat) :=
  (pairs s).flatMap (fun (a, b, rest) => outcomes left a b rest)

def step (left : Nat) (s : List Nat) (p : List Nat → Bool) : Bool :=
  (children left s).any p

def search : Nat → Nat → List Nat → Bool
  | 0, _, s => feasible s
  | n+1, left, s => feasible s && (s.length == 1 || step left s (search n (left-1)))



lemma search_false_of_infeasible (n left : Nat) (s : List Nat) (h : feasible s = false) :
    search n left s = false := by
  cases n <;> simp [search,h]

lemma search_eq_any (n left : Nat) (s : List Nat) (hs : feasible s = true) (hl : s.length ≠ 1) :
    search (n+1) left s = ((children left s).filter feasible).any (search n (left-1)) := by
  have hlen : (s.length == 1) = false := by simpa using hl
  rw [search]
  simp only [hs, hlen, Bool.false_or, Bool.true_and, step]
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, List.mem_filter]
  constructor
  · rintro ⟨t, ht, h⟩
    exact ⟨t, ⟨ht, by
      cases hf : feasible t
      · rw [search_false_of_infeasible n (left-1) t hf] at h
        contradiction
      · rfl⟩, h⟩
  · rintro ⟨t, ⟨ht, _⟩, h⟩
    exact ⟨t, ht, h⟩

lemma picks_hit (x : Nat) (pre suf : List Nat) :
    (x, pre ++ suf) ∈ picks (pre ++ x :: suf) := by
  induction pre with
  | nil => simp [picks]
  | cons z pre ih =>
    simp only [List.cons_append, picks, List.mem_cons, List.mem_map]
    exact Or.inr ⟨(x, pre ++ suf), ih, rfl⟩

lemma pairs_hit (a b : Nat) (pre mid suf : List Nat) :
    (a, b, pre ++ (mid ++ suf)) ∈ pairs (pre ++ a :: (mid ++ b :: suf)) := by
  induction pre with
  | nil =>
    simp only [List.nil_append, pairs, List.mem_append, List.mem_map]
    exact Or.inl ⟨(b, mid ++ suf), picks_hit b mid suf, rfl⟩
  | cons z pre ih =>
    simp only [List.cons_append, pairs, List.mem_append, List.mem_map]
    exact Or.inr ⟨(a, b, pre ++ (mid ++ suf)), ih, rfl⟩

lemma pairs_perm (a b : Nat) (pre mid suf : List Nat) :
    (pre ++ a :: (mid ++ b :: suf)).Perm (a :: b :: (pre ++ (mid ++ suf))) := by
  apply List.Perm.trans List.perm_middle
  apply List.Perm.cons
  simpa [List.append_assoc] using
    (List.perm_middle (l₁ := pre ++ mid) (l₂ := suf) (a := b))

lemma pairs_cover {s rest : List Nat} {x y : Nat} (hs : s.Perm (x :: y :: rest)) :
    ∃ a b t, (a,b,t) ∈ pairs s ∧ t.Perm rest ∧ ((a=x ∧ b=y) ∨ (a=y ∧ b=x)) := by
  have hx : x ∈ s := hs.mem_iff.mpr (by simp)
  obtain ⟨pre, suf, rfl⟩ := List.mem_iff_append.mp hx
  have hr := (List.perm_cons x).mp (List.perm_middle.symm.trans hs)
  have hy : y ∈ pre ++ suf := hr.mem_iff.mpr (by simp)
  rcases List.mem_append.mp hy with hy | hy
  · obtain ⟨l,m,rfl⟩ := List.mem_iff_append.mp hy
    have hp : (l ++ y :: (m ++ x :: suf)).Perm (x :: y :: rest) := by
      simpa [List.append_assoc] using hs
    have hrest := (List.perm_cons x).mp ((List.perm_cons y).mp
      ((pairs_perm y x l m suf).symm.trans (hp.trans (List.Perm.swap _ _ _))))
    refine ⟨y,x,l ++ (m ++ suf),?_,hrest,Or.inr ⟨rfl,rfl⟩⟩
    simpa [List.append_assoc] using pairs_hit y x l m suf
  · obtain ⟨m,r,rfl⟩ := List.mem_iff_append.mp hy
    exact ⟨x,y,pre ++ (m ++ r),pairs_hit x y pre m r,
      (List.perm_cons y).mp ((List.perm_cons x).mp ((pairs_perm x y pre m r).symm.trans hs)),
      Or.inl ⟨rfl,rfl⟩⟩

lemma outcome_mem (x y left : Nat) (t : List Nat) (nx ny kx ky : Bool)
    (hlen : (retained kx x ++ retained ky y ++ t).length < left) :
    (phase nx x &&& phase ny y) :: (retained kx x ++ retained ky y ++ t) ∈ outcomes left x y t := by
  apply List.mem_flatMap.mpr
  refine ⟨retained kx x ++ retained ky y ++ t, ?_, ?_⟩
  · cases kx <;> cases ky <;> simp [retained]
  · simp only [if_pos hlen, List.mem_map]
    refine ⟨phase nx x &&& phase ny y, ?_, rfl⟩
    cases nx <;> cases ny <;> simp [phase]

lemma step_accepts {left x y : Nat} {s rest : List Nat} {p : List Nat → Bool}
    (nx ny kx ky : Bool) (hs : s.Perm (x :: y :: rest))
    (hlen : (retained kx x ++ retained ky y ++ rest).length < left)
    (hp : ∀ s', s'.Perm ((phase nx x &&& phase ny y) :: (retained kx x ++ retained ky y ++ rest)) →
      p s' = true) : step left s p = true := by
  obtain ⟨a,b,t,hmem,ht,hord⟩ := pairs_cover hs
  apply List.any_eq_true.mpr
  rcases hord with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have hperm := ht.append_left (retained kx a ++ retained ky b)
    have hc := outcome_mem a b left t nx ny kx ky (hperm.length_eq ▸ hlen)
    exact ⟨_,List.mem_flatMap.mpr ⟨(a,b,t),hmem,hc⟩,hp _ (hperm.cons _)⟩
  · have hperm : (retained ky a ++ retained kx b ++ t).Perm (retained kx b ++ retained ky a ++ rest) :=
      (List.perm_append_comm.append_right t).trans (ht.append_left _)
    have hc := outcome_mem a b left t ny nx ky kx (hperm.length_eq ▸ hlen)
    refine ⟨_,List.mem_flatMap.mpr ⟨(a,b,t),hmem,hc⟩,hp _ ?_⟩
    rw [Nat.and_comm (phase ny a)]
    exact hperm.cons _

private def Matches (rp : Fin 32 → Row × Row) (w : ℕ) (v : Table) : Prop := ∀ k : Fin 32,
  w.testBit k.val = v (rp k).1 ∧ w.testBit (32+k.val) = v (rp k).2



private lemma bitWordSign (b : Bool) (w i : ℕ) (hi : i < 64) :
    (phase b w).testBit i = xor (w.testBit i) b := by
  have hb : full.testBit i = true := (Nat.testBit_two_pow_sub_one 64 i).trans (by simp [hi])
  cases b <;> simp [phase, Nat.testBit_xor, hb]

private lemma covBit (s : List ℕ) (i : ℕ) :
    (cov s).testBit i = true ↔ ∃ w ∈ s, (diff w).testBit i = true := by
  have aux (s : List ℕ) (z : ℕ) :
      (s.foldl (fun a x => a ||| diff x) z).testBit i = true ↔
        z.testBit i = true ∨ ∃ w ∈ s, (diff w).testBit i = true := by
    induction s generalizing z with
    | nil => simp
    | cons w ws ih =>
      simp only [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true, List.mem_cons]
      grind
  simpa [cov] using aux s 0

private lemma coverage {s : List ℕ} (h : ∀ k : Fin 32, ∃ w ∈ s,
      w.testBit k.val ≠ w.testBit (32 + k.val)) : feasible s = true := by
  unfold feasible
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 32
  · change _ = Nat.testBit (2 ^ 32 - 1) i
    simp only [Nat.testBit_two_pow_sub_one, hi, decide_true]
    apply (covBit s i).mpr
    obtain ⟨w,hw,hne⟩ := h ⟨i,hi⟩
    refine ⟨w,hw,?_⟩
    have hl : low.testBit i = true := (Nat.testBit_two_pow_sub_one 32 i).trans (by simp [hi])
    simpa [diff, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, hl, Nat.add_comm] using hne
  · change _ = Nat.testBit (2 ^ 32 - 1) i
    simp only [Nat.testBit_two_pow_sub_one, hi, decide_false]
    by_contra hbad
    obtain ⟨w,_,bad⟩ := (covBit s i).mp (Bool.eq_true_of_not_eq_false hbad)
    have hl : low.testBit i = false := (Nat.testBit_two_pow_sub_one 32 i).trans (by simp [hi])
    simp [diff, Nat.testBit_and, hl] at bad

private def rowOfBit (rp : Fin 32 → Row × Row) (i : Fin 64) : Row :=
  if h : i.val < 32 then (rp ⟨i.val,h⟩).1 else (rp ⟨i.val-32,by omega⟩).2
private def pack (rp : Fin 32 → Row × Row) (v : Table) : ℕ :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin 64 => v (rowOfBit rp i))).toNat

private lemma bitPack (rp : Fin 32 → Row × Row) (v : Table) (i : ℕ) : (pack rp v).testBit i =
    if h : i < 64 then v (rowOfBit rp ⟨i,h⟩) else false := by
  unfold pack
  change (BitVec.ofBoolListLE _).getLsbD i = _
  rw [BitVec.getLsbD_ofBoolListLE]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split <;> rfl

private lemma packMatches (rp : Fin 32 → Row × Row) (v : Table) : Matches rp (pack rp v) v := by
  intro k
  have h1 : k.val < 64 := by omega
  have h2 : 32+k.val < 64 := by omega
  have h3 : ¬32+k.val < 32 := by omega
  simp [bitPack, h1, h2, h3, rowOfBit, k.isLt]

private lemma packGate (rp : Fin 32 → Row × Row) (a b : Table) (p q : Bool) :
    pack rp (fun r => signed p a r && signed q b r) =
    phase p (pack rp a) &&& phase q (pack rp b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < 64
  · simp [bitPack, hi, bitWordSign, signed]
  · have hf : full.testBit i = false := (Nat.testBit_two_pow_sub_one 64 i).trans (by simp [hi])
    cases p <;> cases q <;> simp [bitPack, hi, phase, Nat.testBit_xor, hf]

private def refs (g : Node) : ℕ × ℕ := (g.1.1,g.2.1)

private lemma orderedRefs (P : List Node) (b : ℕ) (hv : Bounds b P) :
    LmetaNeeded.ordered b (P.map refs) := by
  induction P generalizing b with
  | nil => trivial
  | cons g P ih =>
    obtain ⟨hab,hb,tail⟩ := tailBounds hv
    exact ⟨hab.trans hb,hb,hab.ne,ih (b+1) tail⟩

private lemma wireOps (rp : Fin 32 → Row × Row) (P : List Node) (V : ℕ → Table) (b : ℕ) (h : NetFacts V b P) :
    LmetaSearch.gateWords phase (fun i => pack rp (V i)) b (P.map refs) := by
  induction P generalizing b with
  | nil => trivial
  | cons g gs ih =>
    obtain ⟨eq, ht⟩ := h
    exact ⟨⟨g.1.2,g.2.2, (congrArg (pack rp) eq).trans (packGate rp _ _ _ _)⟩, ih (b+1) ht⟩

private lemma wireDeps (P : List Node) (V : ℕ → Table) (b : ℕ) (h : NetFacts V b P)
    (r s : Row) : LmetaNeeded.dependencies (fun i => V i r) (fun i => V i s) b
      (P.map refs) := by
  induction P generalizing b with
  | nil => trivial
  | cons g gs ih =>
    obtain ⟨eq, ht⟩ := h
    refine ⟨?_, ih (b+1) ht⟩
    change V g.1.1 r = V g.1.1 s → V g.2.1 r = V g.2.1 s → V b r = V b s
    intro ha hb
    rw [eq]
    simp [signed, ha, hb]

private lemma depsDrop (pairs : List (ℕ × ℕ)) (b j : ℕ) {u v : ℕ → Bool}
    (h : LmetaNeeded.dependencies u v b pairs) :
    LmetaNeeded.dependencies u v (b+j) (pairs.drop j) := by
  induction j generalizing b pairs with
  | zero => simpa using h
  | succ j ih =>
    cases pairs with
    | nil => trivial
    | cons p ps =>
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih ps (b+1) h.2

private lemma boundaryCoverage (rp : Fin 32 → Row × Row) (P : List Node) (V : ℕ → Table) (b o : ℕ)
    (h : NetFacts V b P) (sep : ∀ k : Fin 32, V o (rp k).1 ≠ V o (rp k).2) :
    LmetaSearch.covers feasible (fun i => pack rp (V i)) b o (P.map refs) := by
  intro j hj s perm
  apply coverage
  intro k
  obtain ⟨x,hx,hne⟩ := LmetaNeeded.separates (b+j) o ((P.map refs).drop j)
    (depsDrop _ b j (wireDeps P V b h (rp k).1 (rp k).2)) (sep k)
  refine ⟨pack rp (V x), perm.mem_iff.mpr (List.mem_map.mpr ⟨x,Finset.mem_toList.mpr hx,rfl⟩), ?_⟩
  obtain ⟨bit1,bit2⟩ := packMatches rp (V x) k
  simpa only [bit1,bit2] using hne

private lemma rejectsOnRows (n k depth : ℕ) (T : Table) (rp : Fin 32 → Row × Row)
    (start : List ℕ) (comp : Composite n T)
    (separates : ∀ i, T (rp i).1 ≠ T (rp i).2)
    (witness : ∀ i : Fin n, ∃ k : Fin 32, ∀ j : Fin n,
      raw j (rp k).1 ≠ raw j (rp k).2 → j=i)
    (hinit : start = (List.range n).map (fun i => pack rp (raw i)))
    (check : search depth k start = false) : ¬ HasNet n T k := by
  intro hn
  obtain ⟨P,V,o,q,bnd,budget,_,hout,facts,hraw,eq⟩ := modelOfNet hn comp
  have sep (i : Fin 32) : V o (rp i).1 ≠ V o (rp i).2 := by
    intro e
    apply separates i
    rw [← eq]
    change xor (V o (rp i).1) q = xor (V o (rp i).2) q
    rw [e]
  have all : LmetaNeeded.needed n o (P.map refs) = Finset.range n := by
    apply LmetaNeeded.all_inputs n o _ (orderedRefs P n bnd) (by simpa using hout)
    intro i hi
    obtain ⟨j,only⟩ := witness ⟨i,hi⟩
    refine ⟨fun z => V z (rp j).1, fun z => V z (rp j).2, wireDeps P V n facts _ _,sep j, ?_⟩
    intro z hz hne
    change V z (rp j).1 ≠ V z (rp j).2 at hne
    rw [hraw z hz] at hne
    exact congrArg Fin.val (only ⟨z,hz⟩ hne)
  have nums : (List.range n).Perm (Finset.range n).toList := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_range) (Finset.nodup_toList _)).2
    simp
  have startPerm : start.Perm ((LmetaNeeded.needed n o (P.map refs)).toList.map (fun i => pack rp (V i))) := by
    rw [all,hinit]
    apply (nums.map (fun i => pack rp (raw i))).trans
    apply List.Perm.of_eq
    apply List.map_congr_left
    intro i hi
    rw [hraw i (Finset.mem_range.mp (Finset.mem_toList.mp hi))]
  have acc := LmetaSearch.accept feasible phase step search (fun _ _ => rfl)
    (fun _ _ _ => rfl) (@step_accepts) (fun i => pack rp (V i)) n o depth k (P.map refs) start
    (orderedRefs P n bnd) (wireOps rp P V n facts) (boundaryCoverage rp P V n o facts sep)
    (by simpa using budget) startPerm
  simp [check] at acc


private def lane (m : Fin 32 → Fin 32) (i : Fin 64) : Nat :=
  if h : i.val < 32 then (m ⟨i,h⟩).val else (m ⟨i.val-32,by omega⟩).val+32

private def move (m : Fin 32 → Fin 32) (w : Nat) : Nat :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin 64 => w.testBit (lane m i))).toNat

private lemma bitMove (m : Fin 32 → Fin 32) (w i : Nat) :
    (move m w).testBit i = if h : i < 64 then w.testBit (lane m ⟨i,h⟩) else false := by
  unfold move
  change (BitVec.ofBoolListLE _).getLsbD i = _
  rw [BitVec.getLsbD_ofBoolListLE]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  split <;> rfl

private lemma moveGate (m : Fin 32 → Fin 32) (a b : Nat) (p q : Bool) :
    move m (phase p a &&& phase q b) = phase p (move m a) &&& phase q (move m b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 64
  · have hz : lane m ⟨i,hi⟩ < 64 := by unfold lane; split <;> omega
    simp [bitMove,hi,hz,bitWordSign,Nat.testBit_and]
  · have hb : full.testBit i = false := (Nat.testBit_two_pow_sub_one 64 i).trans (by simp [hi])
    cases p <;> cases q <;> simp [bitMove,hi,phase,Nat.testBit_and,Nat.testBit_xor,hb]

private lemma moveFeasible (m : Fin 32 → Fin 32) (s t : List Nat)
    (hp : t.Perm (s.map (move m))) (hf : feasible s = true) : feasible t = true := by
  apply coverage
  intro i
  let j := m i
  have hcov : cov s = low := beq_iff_eq.mp hf
  have bit : (cov s).testBit j.val = true := by
    rw [hcov]
    exact (Nat.testBit_two_pow_sub_one 32 j.val).trans (by simp)
  obtain ⟨w,hw,hbit⟩ := (covBit s j.val).mp bit
  refine ⟨move m w,hp.mem_iff.mpr (List.mem_map.mpr ⟨w,hw,rfl⟩),?_⟩
  have L : low.testBit j.val = true := (Nat.testBit_two_pow_sub_one 32 j.val).trans (by simp)
  have A : i.val < 64 := by omega
  have B : 32+i.val < 64 := by omega
  have C : ¬32+i.val < 32 := by omega
  have B2 : i.val+32 < 64 := by omega
  simp [diff,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_shiftRight,L] at hbit
  simpa [bitMove,A,B,B2,C,lane,i.isLt,Nat.add_comm,j] using hbit

private lemma pickMem {x : Nat} {r s : List Nat} (h : (x,r) ∈ picks s) : s.Perm (x :: r) := by
  induction s generalizing r with
  | nil => simp [picks] at h
  | cons z s ih =>
    simp only [picks,List.mem_cons,List.mem_map] at h
    rcases h with h | ⟨⟨y,t⟩,hy,h⟩
    · cases h; rfl
    · cases h
      exact ((ih hy).cons z).trans (List.Perm.swap _ _ _)

private lemma pairMem {a b : Nat} {r s : List Nat} (h : (a,b,r) ∈ pairs s) :
    s.Perm (a :: b :: r) := by
  induction s generalizing r with
  | nil => simp [pairs] at h
  | cons z s ih =>
    simp only [pairs,List.mem_append,List.mem_map] at h
    rcases h with ⟨⟨y,t⟩,hm,h⟩ | ⟨⟨x,y,t⟩,hm,h⟩
    · cases h
      exact (pickMem hm).cons _
    · cases h
      exact (((ih hm).cons z).trans (List.Perm.swap _ _ _)).trans ((List.Perm.swap _ _ _).cons _)

private lemma stepWitness {left : Nat} {s : List Nat} {p : List Nat → Bool}
    (hs : step left s p = true) : ∃ (a b : Nat) (r : List Nat) (nx ny kx ky : Bool),
      s.Perm (a :: b :: r) ∧ (retained kx a ++ retained ky b ++ r).length < left ∧
      p ((phase nx a &&& phase ny b) :: (retained kx a ++ retained ky b ++ r)) = true := by
  obtain ⟨child,hc,hp⟩ := List.any_eq_true.mp hs
  obtain ⟨⟨a,b,r⟩,pair,member⟩ := List.mem_flatMap.mp hc
  change child ∈ outcomes left a b r at member
  obtain ⟨t,ht,ht'⟩ := List.mem_flatMap.mp member
  split at ht'
  next hlen =>
    obtain ⟨w,hw,hchild⟩ := List.mem_map.mp ht'
    have ks : ∃ kx ky : Bool, t = retained kx a ++ retained ky b ++ r := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact ⟨false,false,rfl⟩
      · exact ⟨true,false,rfl⟩
      · exact ⟨false,true,rfl⟩
      · exact ⟨true,true,rfl⟩
    have ns : ∃ nx ny : Bool, w = phase nx a &&& phase ny b := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact ⟨false,false,rfl⟩
      · exact ⟨true,false,rfl⟩
      · exact ⟨false,true,rfl⟩
      · exact ⟨true,true,rfl⟩
    obtain ⟨kx,ky,rfl⟩ := ks
    obtain ⟨nx,ny,rfl⟩ := ns
    exact ⟨a,b,r,nx,ny,kx,ky,pairMem pair,hlen,hchild ▸ hp⟩
  next => simp at ht'

private lemma searchMoves (m : Fin 32 → Fin 32) (d left : Nat) (s t : List Nat)
    (hm : t.Perm (s.map (move m))) (h : search d left s = true) : search d left t = true := by
  induction d generalizing left s t with
  | zero => exact moveFeasible m s t hm h
  | succ d ih =>
    simp only [search,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h ⊢
    refine ⟨moveFeasible m s t hm h.1,?_⟩
    rcases h.2 with hl | hs
    · exact Or.inl (by simpa [hl] using hm.length_eq)
    · right
      obtain ⟨a,b,r,nx,ny,kx,ky,hp,hl,hc⟩ := stepWitness hs
      have rk (k : Bool) (w : Nat) : (retained k w).map (move m) = retained k (move m w) := by
        cases k <;> rfl
      apply step_accepts nx ny kx ky (hm.trans (hp.map (move m)))
      · simpa only [← rk,List.length_append,List.length_map] using hl
      · intro t' ht
        apply ih _ _ _ _ hc
        simpa only [List.map_cons,List.map_append,rk,moveGate] using ht

private lemma isoReject (m : Fin 32 → Fin 32) (d left : Nat) (s t : List Nat)
    (ht : search d left t = false) (hm : t.Perm (s.map (move m))) : search d left s = false := by
  cases hs : search d left s
  · rfl
  · have h := searchMoves m d left s t hm hs
    simp [ht] at h


namespace Xfffffff8
private def n : ℕ := 5
private def tar (x : Row) : Bool := Nat.testBit 4294967288 (∑ i : Fin 5, if raw i x then 2 ^ (i : ℕ) else 0)
private def pairs5 : List (ℕ × ℕ) := [(3, 1), (3, 2), (4, 0), (5, 1), (6, 2), (8, 0), (9, 1), (10, 2), (16, 0), (17, 1), (18, 2), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1)]
private def rp5 (k : Fin 32) : Row × Row := let p := pairs5.getD k (0,0); (asRow p.1, asRow p.2)
private def st : List ℕ := [18446737794467363403, 5029406702739, 28, 224, 1792]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma verdict : search 1 3 st = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma lower : ¬ HasNet 5 tar 3 := by
  apply rejectsOnRows 5 3 1 tar rp5 st _ _ _ _ verdict
  · have h : (∀ c : Bool, tar ≠ fun _ => c) ∧ (∀ i : Fin 5, ∀ c : Bool, tar ≠ signed c (raw i)) := by decide +kernel
    exact ⟨h.1, fun i hi => h.2 ⟨i,hi⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
end Xfffffff8

namespace Xfffffeec
private def n : ℕ := 5
private def tar (x : Row) : Bool := Nat.testBit 4294967020 (∑ i : Fin 5, if raw i x then 2 ^ (i : ℕ) else 0)
private def pairs5 : List (ℕ × ℕ) := [(2, 0), (3, 1), (5, 1), (5, 4), (6, 4), (9, 1), (9, 8), (10, 8), (12, 4), (12, 8), (16, 0), (17, 1), (20, 4), (24, 8), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0)]
private def rp5 (k : Fin 32) : Row × Row := let p := pairs5.getD k (0,0); (asRow p.1, asRow p.2)
private def st : List ℕ := [8959301781614, 4294951059, 18794776892188, 38208029074400, 15360]
private def r0 : List ℕ := [8959301781612, 4294951059, 18794776892188, 38208029074400, 15360]
private def r1 : List ℕ := [18446735110112818944, 4294951059, 18794776892188, 38208029074400, 15360]
private def r2 : List ℕ := [8959301779566, 15360, 4294951059, 18794776892188, 38208029074400]
private def r3 : List ℕ := [18446735114407756689, 15360, 4294951059, 18794776892188, 38208029074400]
private def r4 : List ℕ := [18794776892172, 4294951059, 8959301781614, 38208029074400, 15360]
private def r5 : List ℕ := [18446725274637708384, 4294951059, 8959301781614, 38208029074400, 15360]
private def r6 : List ℕ := [38208029074272, 4294951059, 8959301781614, 18794776892188, 15360]
private def r7 : List ℕ := [18446705861385526284, 4294951059, 8959301781614, 18794776892188, 15360]
private def r8 : List ℕ := [18446744069414585196, 8959301781614, 18794776892188, 38208029074400]
private def r9 : List ℕ := [15360, 4294951059, 8959301781614, 18794776892188, 38208029074400]
private def r10 : List ℕ := [18446744069414585196, 4294951059, 8959301781614, 18794776892188, 38208029074400]
private def r11 : List ℕ := [4294951059, 15360, 8959301781614, 18794776892188, 38208029074400]
private def r12 : List ℕ := [18446744069414585196, 15360, 8959301781614, 18794776892188, 38208029074400]
private def r13 : List ℕ := [18794776888092, 15360, 8959301781614, 4294951059, 38208029074400]
private def r14 : List ℕ := [18446725278932648163, 15360, 8959301781614, 4294951059, 38208029074400]
private def r15 : List ℕ := [38208029066208, 15360, 8959301781614, 4294951059, 18794776892188]
private def r16 : List ℕ := [18446705865680470047, 15360, 8959301781614, 4294951059, 18794776892188]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma frontier : (children 5 st).filter feasible = [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass0 : search 3 4 r0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass1 : search 3 4 r1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass2 : search 3 4 r2 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass3 : search 3 4 r3 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass4 : search 3 4 r4 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass5 : search 3 4 r5 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass6 : search 3 4 r6 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass7 : search 3 4 r7 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass8 : search 3 4 r8 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass9 : search 3 4 r9 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass10 : search 3 4 r10 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass11 : search 3 4 r11 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass12 : search 3 4 r12 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass13 : search 3 4 r13 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass14 : search 3 4 r14 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass15 : search 3 4 r15 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass16 : search 3 4 r16 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma verdict : search 4 5 st = false := by
  rw [search_eq_any 3 5 st (by decide +kernel) (by decide +kernel), frontier]
  change [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16].any (search 3 4) = false
  simp only [List.any_cons,List.any_nil,Bool.false_or,pass0,pass1,pass2,pass3,pass4,pass5,pass6,pass7,pass8,pass9,pass10,pass11,pass12,pass13,pass14,pass15,pass16]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma lower : ¬ HasNet 5 tar 5 := by
  apply rejectsOnRows 5 5 4 tar rp5 st _ _ _ _ verdict
  · have h : (∀ c : Bool, tar ≠ fun _ => c) ∧ (∀ i : Fin 5, ∀ c : Bool, tar ≠ signed c (raw i)) := by decide +kernel
    exact ⟨h.1, fun i hi => h.2 ⟨i,hi⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
end Xfffffeec

namespace Xffeaeac0
private def n : ℕ := 5
private def tar (x : Row) : Bool := Nat.testBit 4293585600 (∑ i : Fin 5, if raw i x then 2 ^ (i : ℕ) else 0)
private def pairs5 : List (ℕ × ℕ) := [(6, 2), (6, 4), (7, 3), (7, 5), (9, 1), (9, 8), (11, 3), (11, 10), (13, 5), (13, 12), (14, 10), (14, 12), (17, 1), (17, 16), (19, 3), (19, 18), (21, 5), (21, 20), (22, 18), (22, 20), (24, 8), (24, 16), (26, 10), (26, 18), (28, 12), (28, 20), (6, 2), (6, 2), (6, 2), (6, 2), (6, 2), (6, 2)]
private def rp5 (k : Fin 32) : Row × Row := let p := pairs5.getD k (0,0); (asRow p.1, asRow p.2)
private def st : List ℕ := [370930555810812, 18213899147622010063, 219281148714356495, 94591672598401008, 193267755951058944]
private def r0 : List ℕ := [4228647951, 370930555810812, 94591672598401008, 193267755951058944]
private def r1 : List ℕ := [4228647951, 18213899147622010063, 370930555810812, 94591672598401008, 193267755951058944]
private def r2 : List ℕ := [18213899143393362112, 18213899147622010063, 370930555810812, 94591672598401008, 193267755951058944]
private def r3 : List ℕ := [4228647951, 219281148714356495, 370930555810812, 94591672598401008, 193267755951058944]
private def r4 : List ℕ := [219281144485708544, 219281148714356495, 370930555810812, 94591672598401008, 193267755951058944]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma frontier : (children 5 st).filter feasible = [r0,r1,r2,r3,r4] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass0 : search 3 4 r0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass1 : search 3 4 r1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass2 : search 3 4 r2 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass3 : search 3 4 r3 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass4 : search 3 4 r4 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma verdict : search 4 5 st = false := by
  rw [search_eq_any 3 5 st (by decide +kernel) (by decide +kernel), frontier]
  change [r0,r1,r2,r3,r4].any (search 3 4) = false
  simp only [List.any_cons,List.any_nil,Bool.false_or,pass0,pass1,pass2,pass3,pass4]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma lower : ¬ HasNet 5 tar 5 := by
  apply rejectsOnRows 5 5 4 tar rp5 st _ _ _ _ verdict
  · have h : (∀ c : Bool, tar ≠ fun _ => c) ∧ (∀ i : Fin 5, ∀ c : Bool, tar ≠ signed c (raw i)) := by decide +kernel
    exact ⟨h.1, fun i hi => h.2 ⟨i,hi⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
end Xffeaeac0

namespace Xfffffffe
private def n : ℕ := 5
private def tar (x : Row) : Bool := Nat.testBit 4294967294 (∑ i : Fin 5, if raw i x then 2 ^ (i : ℕ) else 0)
private def pairs5 : List (ℕ × ℕ) := [(1, 0), (2, 0), (4, 0), (8, 0), (16, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]
private def rp5 (k : Fin 32) : Row × Row := let p := pairs5.getD k (0,0); (asRow p.1, asRow p.2)
private def st : List ℕ := [4294967265, 2, 4, 8, 16]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma verdict : search 1 3 st = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma lower : ¬ HasNet 5 tar 3 := by
  apply rejectsOnRows 5 3 1 tar rp5 st _ _ _ _ verdict
  · have h : (∀ c : Bool, tar ≠ fun _ => c) ∧ (∀ i : Fin 5, ∀ c : Bool, tar ≠ signed c (raw i)) := by decide +kernel
    exact ⟨h.1, fun i hi => h.2 ⟨i,hi⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
end Xfffffffe

namespace Xfee8
private def n : ℕ := 4
private def tar (x : Row) : Bool := Nat.testBit 65256 (∑ i : Fin 4, if raw i x then 2 ^ (i : ℕ) else 0)
private def pairs5 : List (ℕ × ℕ) := [(3, 1), (3, 2), (5, 1), (5, 4), (6, 2), (6, 4), (9, 1), (9, 8), (10, 2), (10, 8), (12, 4), (12, 8), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1)]
private def rp5 (k : Fin 32) : Row × Row := let p := pairs5.getD k (0,0); (asRow p.1, asRow p.2)
private def st : List ℕ := [18446726782171214031, 1181116003123, 4569845206076, 11544872095680]
private def r0 : List ℕ := [4294963203, 18446726782171214031, 1181116003123, 4569845206076, 11544872095680]
private def r1 : List ℕ := [1176821039920, 18446726782171214031, 1181116003123, 4569845206076, 11544872095680]
private def r2 : List ℕ := [18446726777876250828, 18446726782171214031, 1181116003123, 4569845206076, 11544872095680]
private def r3 : List ℕ := [16114717297664, 18446726782171214031, 1181116003123, 4569845206076, 11544872095680]
private def r4 : List ℕ := [12, 18446726782171214031, 4569845206076, 1181116003123, 11544872095680]
private def r5 : List ℕ := [4569845206064, 18446726782171214031, 4569845206076, 1181116003123, 11544872095680]
private def r6 : List ℕ := [18446726782171214019, 18446726782171214031, 4569845206076, 1181116003123, 11544872095680]
private def r7 : List ℕ := [12721693131520, 18446726782171214031, 4569845206076, 1181116003123, 11544872095680]
private def r8 : List ℕ := [192, 18446726782171214031, 11544872095680, 1181116003123, 4569845206076]
private def r9 : List ℕ := [11544872095488, 18446726782171214031, 11544872095680, 1181116003123, 4569845206076]
private def r10 : List ℕ := [18446726782171213839, 18446726782171214031, 11544872095680, 1181116003123, 4569845206076]
private def r11 : List ℕ := [5746666242096, 18446726782171214031, 11544872095680, 1181116003123, 4569845206076]
private def r12 : List ℕ := [48, 1181116003123, 4569845206076, 18446726782171214031, 11544872095680]
private def r13 : List ℕ := [4569845206028, 1181116003123, 4569845206076, 18446726782171214031, 11544872095680]
private def r14 : List ℕ := [1181116003075, 1181116003123, 4569845206076, 18446726782171214031, 11544872095680]
private def r15 : List ℕ := [18446738322748342464, 1181116003123, 4569845206076, 18446726782171214031, 11544872095680]
private def r16 : List ℕ := [768, 1181116003123, 11544872095680, 18446726782171214031, 4569845206076]
private def r17 : List ℕ := [11544872094912, 1181116003123, 11544872095680, 18446726782171214031, 4569845206076]
private def r18 : List ℕ := [1181116002355, 1181116003123, 11544872095680, 18446726782171214031, 4569845206076]
private def r19 : List ℕ := [18446731347721453580, 1181116003123, 11544872095680, 18446726782171214031, 4569845206076]
private def r20 : List ℕ := [3072, 4569845206076, 11544872095680, 18446726782171214031, 1181116003123]
private def r21 : List ℕ := [11544872092608, 4569845206076, 11544872095680, 18446726782171214031, 1181116003123]
private def r22 : List ℕ := [4569845203004, 4569845206076, 11544872095680, 18446726782171214031, 1181116003123]
private def r23 : List ℕ := [18446727958992252931, 4569845206076, 11544872095680, 18446726782171214031, 1181116003123]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma frontier : (children 6 st).filter feasible = [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23] := by decide +kernel
private def L0 := (children 5 r0).filter feasible
private def m0 (j : Fin 32) : Fin 32 := ⟨(([1, 0, 4, 5, 2, 3, 8, 9, 6, 7, 10, 11, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] : List ℕ).getD j 0)%32,by omega⟩
private def m1 (j : Fin 32) : Fin 32 := ⟨(([2, 3, 0, 1, 5, 4, 6, 7, 10, 11, 8, 9, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] : List ℕ).getD j 0)%32,by omega⟩
private def m2 (j : Fin 32) : Fin 32 := ⟨(([3, 2, 5, 4, 0, 1, 10, 11, 6, 7, 8, 9, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ).getD j 0)%32,by omega⟩
private def m3 (j : Fin 32) : Fin 32 := ⟨(([6, 7, 0, 1, 9, 8, 2, 3, 11, 10, 4, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6] : List ℕ).getD j 0)%32,by omega⟩
private def m4 (j : Fin 32) : Fin 32 := ⟨(([7, 6, 9, 8, 0, 1, 11, 10, 2, 3, 4, 5, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7] : List ℕ).getD j 0)%32,by omega⟩
private def m5 (j : Fin 32) : Fin 32 := ⟨(([4, 5, 1, 0, 3, 2, 8, 9, 10, 11, 6, 7, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] : List ℕ).getD j 0)%32,by omega⟩
private def m6 (j : Fin 32) : Fin 32 := ⟨(([5, 4, 3, 2, 1, 0, 10, 11, 8, 9, 6, 7, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ).getD j 0)%32,by omega⟩
private def m7 (j : Fin 32) : Fin 32 := ⟨(([8, 9, 1, 0, 7, 6, 4, 5, 11, 10, 2, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8] : List ℕ).getD j 0)%32,by omega⟩
private def m8 (j : Fin 32) : Fin 32 := ⟨(([9, 8, 7, 6, 1, 0, 11, 10, 4, 5, 2, 3, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9] : List ℕ).getD j 0)%32,by omega⟩
private def m9 (j : Fin 32) : Fin 32 := ⟨(([10, 11, 3, 2, 7, 6, 5, 4, 9, 8, 0, 1, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10] : List ℕ).getD j 0)%32,by omega⟩
private def m10 (j : Fin 32) : Fin 32 := ⟨(([11, 10, 7, 6, 3, 2, 9, 8, 5, 4, 0, 1, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] : List ℕ).getD j 0)%32,by omega⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma p0_0 : ((L0.drop 0).take 12).any (search 3 4) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma p0_1 : ((L0.drop 12).take 12).any (search 3 4) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma p0_2 : ((L0.drop 24)).any (search 3 4) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass0 : search 4 5 r0 = false := by
  rw [search_eq_any 3 5 r0 (by decide +kernel) (by decide +kernel)]
  change L0.any (search 3 4) = false
  change (L0.drop 0).any (search 3 4) = false
  rw [← List.take_append_drop 12 (L0.drop 0), List.any_append, p0_0, Bool.false_or, List.drop_drop]
  rw [← List.take_append_drop 12 (L0.drop 12), List.any_append, p0_1, Bool.false_or, List.drop_drop]
  exact p0_2
private def L1 := (children 5 r1).filter feasible
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma p1_0 : ((L1.drop 0).take 12).any (search 3 4) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma p1_1 : ((L1.drop 12).take 12).any (search 3 4) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma p1_2 : ((L1.drop 24)).any (search 3 4) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass1 : search 4 5 r1 = false := by
  rw [search_eq_any 3 5 r1 (by decide +kernel) (by decide +kernel)]
  change L1.any (search 3 4) = false
  change (L1.drop 0).any (search 3 4) = false
  rw [← List.take_append_drop 12 (L1.drop 0), List.any_append, p1_0, Bool.false_or, List.drop_drop]
  rw [← List.take_append_drop 12 (L1.drop 12), List.any_append, p1_1, Bool.false_or, List.drop_drop]
  exact p1_2
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma pass2 : search 4 5 r2 = false := isoReject m0 _ _ r2 r1 pass1 (by decide +kernel)
private def L3 := (children 5 r3).filter feasible
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma p3_0 : ((L3.drop 0).take 12).any (search 3 4) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma p3_1 : ((L3.drop 12).take 12).any (search 3 4) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma p3_2 : ((L3.drop 24)).any (search 3 4) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass3 : search 4 5 r3 = false := by
  rw [search_eq_any 3 5 r3 (by decide +kernel) (by decide +kernel)]
  change L3.any (search 3 4) = false
  change (L3.drop 0).any (search 3 4) = false
  rw [← List.take_append_drop 12 (L3.drop 0), List.any_append, p3_0, Bool.false_or, List.drop_drop]
  rw [← List.take_append_drop 12 (L3.drop 12), List.any_append, p3_1, Bool.false_or, List.drop_drop]
  exact p3_2
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma pass4 : search 4 5 r4 = false := isoReject m1 _ _ r4 r0 pass0 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma pass5 : search 4 5 r5 = false := isoReject m1 _ _ r5 r1 pass1 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma pass6 : search 4 5 r6 = false := isoReject m2 _ _ r6 r1 pass1 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma pass7 : search 4 5 r7 = false := isoReject m1 _ _ r7 r3 pass3 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma pass8 : search 4 5 r8 = false := isoReject m3 _ _ r8 r0 pass0 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma pass9 : search 4 5 r9 = false := isoReject m3 _ _ r9 r1 pass1 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma pass10 : search 4 5 r10 = false := isoReject m4 _ _ r10 r1 pass1 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma pass11 : search 4 5 r11 = false := isoReject m3 _ _ r11 r3 pass3 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma pass12 : search 4 5 r12 = false := isoReject m5 _ _ r12 r0 pass0 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma pass13 : search 4 5 r13 = false := isoReject m5 _ _ r13 r1 pass1 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma pass14 : search 4 5 r14 = false := isoReject m6 _ _ r14 r1 pass1 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma pass15 : search 4 5 r15 = false := isoReject m5 _ _ r15 r3 pass3 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma pass16 : search 4 5 r16 = false := isoReject m7 _ _ r16 r0 pass0 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma pass17 : search 4 5 r17 = false := isoReject m7 _ _ r17 r1 pass1 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma pass18 : search 4 5 r18 = false := isoReject m8 _ _ r18 r1 pass1 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma pass19 : search 4 5 r19 = false := isoReject m7 _ _ r19 r3 pass3 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma pass20 : search 4 5 r20 = false := isoReject m9 _ _ r20 r0 pass0 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma pass21 : search 4 5 r21 = false := isoReject m9 _ _ r21 r1 pass1 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma pass22 : search 4 5 r22 = false := isoReject m10 _ _ r22 r1 pass1 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma pass23 : search 4 5 r23 = false := isoReject m9 _ _ r23 r3 pass3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma verdict : search 5 6 st = false := by
  rw [search_eq_any 4 6 st (by decide +kernel) (by decide +kernel), frontier]
  change [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23].any (search 4 5) = false
  simp only [List.any_cons,List.any_nil,Bool.false_or,pass0,pass1,pass2,pass3,pass4,pass5,pass6,pass7,pass8,pass9,pass10,pass11,pass12,pass13,pass14,pass15,pass16,pass17,pass18,pass19,pass20,pass21,pass22,pass23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma lower : ¬ HasNet 4 tar 6 := by
  apply rejectsOnRows 4 6 5 tar rp5 st _ _ _ _ verdict
  · have h : (∀ c : Bool, tar ≠ fun _ => c) ∧ (∀ i : Fin 4, ∀ c : Bool, tar ≠ signed c (raw i)) := by decide +kernel
    exact ⟨h.1, fun i hi => h.2 ⟨i,hi⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
end Xfee8

namespace Xfec0
private def n : ℕ := 4
private def tar (x : Row) : Bool := Nat.testBit 65216 (∑ i : Fin 4, if raw i x then 2 ^ (i : ℕ) else 0)
private def pairs5 : List (ℕ × ℕ) := [(6, 2), (6, 4), (7, 3), (7, 5), (9, 1), (9, 8), (10, 2), (10, 8), (11, 3), (12, 4), (12, 8), (13, 5), (6, 2), (6, 2), (6, 2), (6, 2), (6, 2), (6, 2), (6, 2), (6, 2), (6, 2), (6, 2), (6, 2), (6, 2), (6, 2), (6, 2), (6, 2), (6, 2), (6, 2), (6, 2), (6, 2), (6, 2)]
private def rp5 (k : Fin 32) : Row × Row := let p := pairs5.getD k (0,0); (asRow p.1, asRow p.2)
private def st : List ℕ := [10015863736636, 18446727881682842063, 11042360917519, 5085241282544]
private def r0 : List ℕ := [8899172239408, 18446727881682842063, 11042360917519, 5085241282544]
private def r1 : List ℕ := [7292854470144, 18446727881682842063, 11042360917519, 5085241282544]
private def r2 : List ℕ := [1185410974000, 11042360917519, 18446727881682842063, 5085241282544]
private def r3 : List ℕ := [18446731845937660096, 11042360917519, 18446727881682842063, 5085241282544]
private def r4 : List ℕ := [2352, 5085241282544, 18446727881682842063, 11042360917519]
private def r5 : List ℕ := [5085241280192, 5085241282544, 18446727881682842063, 11042360917519]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma frontier : (children 4 st).filter feasible = [r0,r1,r2,r3,r4,r5] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass0 : search 2 3 r0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass1 : search 2 3 r1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass2 : search 2 3 r2 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass3 : search 2 3 r3 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass4 : search 2 3 r4 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass5 : search 2 3 r5 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma verdict : search 3 4 st = false := by
  rw [search_eq_any 2 4 st (by decide +kernel) (by decide +kernel), frontier]
  change [r0,r1,r2,r3,r4,r5].any (search 2 3) = false
  simp only [List.any_cons,List.any_nil,Bool.false_or,pass0,pass1,pass2,pass3,pass4,pass5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma lower : ¬ HasNet 4 tar 4 := by
  apply rejectsOnRows 4 4 3 tar rp5 st _ _ _ _ verdict
  · have h : (∀ c : Bool, tar ≠ fun _ => c) ∧ (∀ i : Fin 4, ∀ c : Bool, tar ≠ signed c (raw i)) := by decide +kernel
    exact ⟨h.1, fun i hi => h.2 ⟨i,hi⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
end Xfec0

namespace Xfe88
private def n : ℕ := 4
private def tar (x : Row) : Bool := Nat.testBit 65160 (∑ i : Fin 4, if raw i x then 2 ^ (i : ℕ) else 0)
private def pairs5 : List (ℕ × ℕ) := [(3, 1), (3, 2), (7, 5), (7, 6), (9, 1), (9, 8), (10, 2), (10, 8), (12, 4), (12, 8), (13, 5), (14, 6), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1)]
private def rp5 (k : Fin 32) : Row × Row := let p := pairs5.getD k (0,0); (asRow p.1, asRow p.2)
private def st : List ℕ := [18446730974059295807, 9118215567567, 14345190772492, 2886218026992]
private def r0 : List ℕ := [9929964391168, 18446730974059295807, 9118215567567, 2886218026992]
private def r1 : List ℕ := [3169685864640, 18446730974059295807, 9118215567567, 2886218026992]
private def r2 : List ℕ := [5514738009856, 9118215567567, 18446730974059295807, 2886218026992]
private def r3 : List ℕ := [18446729440755974192, 9118215567567, 18446730974059295807, 2886218026992]
private def r4 : List ℕ := [3840, 2886218026992, 18446730974059295807, 9118215567567]
private def r5 : List ℕ := [2886218023152, 2886218026992, 18446730974059295807, 9118215567567]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma frontier : (children 4 st).filter feasible = [r0,r1,r2,r3,r4,r5] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass0 : search 2 3 r0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass1 : search 2 3 r1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass2 : search 2 3 r2 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass3 : search 2 3 r3 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass4 : search 2 3 r4 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass5 : search 2 3 r5 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma verdict : search 3 4 st = false := by
  rw [search_eq_any 2 4 st (by decide +kernel) (by decide +kernel), frontier]
  change [r0,r1,r2,r3,r4,r5].any (search 2 3) = false
  simp only [List.any_cons,List.any_nil,Bool.false_or,pass0,pass1,pass2,pass3,pass4,pass5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma lower : ¬ HasNet 4 tar 4 := by
  apply rejectsOnRows 4 4 3 tar rp5 st _ _ _ _ verdict
  · have h : (∀ c : Bool, tar ≠ fun _ => c) ∧ (∀ i : Fin 4, ∀ c : Bool, tar ≠ signed c (raw i)) := by decide +kernel
    exact ⟨h.1, fun i hi => h.2 ⟨i,hi⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
end Xfe88

namespace Xffe8
private def n : ℕ := 4
private def tar (x : Row) : Bool := Nat.testBit 65512 (∑ i : Fin 4, if raw i x then 2 ^ (i : ℕ) else 0)
private def pairs5 : List (ℕ × ℕ) := [(3, 1), (3, 2), (5, 1), (5, 4), (6, 2), (6, 4), (8, 0), (9, 1), (10, 2), (12, 4), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1)]
private def rp5 (k : Fin 32) : Row × Row := let p := pairs5.getD k (0,0); (asRow p.1, asRow p.2)
private def st : List ℕ := [18446740251188657295, 1181116005683, 2370821947964, 960]
private def r0 : List ℕ := [18446740251188657167, 960, 1181116005683, 2370821947964]
private def r1 : List ℕ := [3822520893488, 960, 1181116005683, 2370821947964]
private def r2 : List ℕ := [1181116005427, 960, 18446740251188657295, 2370821947964]
private def r3 : List ℕ := [18446742892593545228, 960, 18446740251188657295, 2370821947964]
private def r4 : List ℕ := [2370821947452, 960, 18446740251188657295, 1181116005683]
private def r5 : List ℕ := [18446741702887603203, 960, 18446740251188657295, 1181116005683]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma frontier : (children 4 st).filter feasible = [r0,r1,r2,r3,r4,r5] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass0 : search 2 3 r0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass1 : search 2 3 r1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass2 : search 2 3 r2 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass3 : search 2 3 r3 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass4 : search 2 3 r4 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass5 : search 2 3 r5 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma verdict : search 3 4 st = false := by
  rw [search_eq_any 2 4 st (by decide +kernel) (by decide +kernel), frontier]
  change [r0,r1,r2,r3,r4,r5].any (search 2 3) = false
  simp only [List.any_cons,List.any_nil,Bool.false_or,pass0,pass1,pass2,pass3,pass4,pass5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma lower : ¬ HasNet 4 tar 4 := by
  apply rejectsOnRows 4 4 3 tar rp5 st _ _ _ _ verdict
  · have h : (∀ c : Bool, tar ≠ fun _ => c) ∧ (∀ i : Fin 4, ∀ c : Bool, tar ≠ signed c (raw i)) := by decide +kernel
    exact ⟨h.1, fun i hi => h.2 ⟨i,hi⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
end Xffe8

namespace Xfea0
private def n : ℕ := 4
private def tar (x : Row) : Bool := Nat.testBit 65184 (∑ i : Fin 4, if raw i x then 2 ^ (i : ℕ) else 0)
private def pairs5 : List (ℕ × ℕ) := [(5, 1), (5, 4), (7, 3), (7, 6), (9, 1), (9, 8), (10, 2), (10, 8), (11, 3), (12, 4), (12, 8), (14, 6), (5, 1), (5, 1), (5, 1), (5, 1), (5, 1), (5, 1), (5, 1), (5, 1), (5, 1), (5, 1), (5, 1), (5, 1), (5, 1), (5, 1), (5, 1), (5, 1), (5, 1), (5, 1), (5, 1), (5, 1)]
private def rp5 (k : Fin 32) : Row × Row := let p := pairs5.getD k (0,0); (asRow p.1, asRow p.2)
private def st : List ℕ := [18446727675524411711, 10222022166988, 11042360917519, 5085241282544]
private def r0 : List ℕ := [9105330669760, 18446727675524411711, 11042360917519, 5085241282544]
private def r1 : List ℕ := [7292854470144, 18446727675524411711, 11042360917519, 5085241282544]
private def r2 : List ℕ := [1391569404352, 11042360917519, 18446727675524411711, 5085241282544]
private def r3 : List ℕ := [18446731639779229744, 11042360917519, 18446727675524411711, 5085241282544]
private def r4 : List ℕ := [2496, 5085241282544, 18446727675524411711, 11042360917519]
private def r5 : List ℕ := [5085241280048, 5085241282544, 18446727675524411711, 11042360917519]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma frontier : (children 4 st).filter feasible = [r0,r1,r2,r3,r4,r5] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass0 : search 2 3 r0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass1 : search 2 3 r1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass2 : search 2 3 r2 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass3 : search 2 3 r3 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass4 : search 2 3 r4 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass5 : search 2 3 r5 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma verdict : search 3 4 st = false := by
  rw [search_eq_any 2 4 st (by decide +kernel) (by decide +kernel), frontier]
  change [r0,r1,r2,r3,r4,r5].any (search 2 3) = false
  simp only [List.any_cons,List.any_nil,Bool.false_or,pass0,pass1,pass2,pass3,pass4,pass5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma lower : ¬ HasNet 4 tar 4 := by
  apply rejectsOnRows 4 4 3 tar rp5 st _ _ _ _ verdict
  · have h : (∀ c : Bool, tar ≠ fun _ => c) ∧ (∀ i : Fin 4, ∀ c : Bool, tar ≠ signed c (raw i)) := by decide +kernel
    exact ⟨h.1, fun i hi => h.2 ⟨i,hi⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
end Xfea0

namespace Xfeec
private def n : ℕ := 4
private def tar (x : Row) : Bool := Nat.testBit 65260 (∑ i : Fin 4, if raw i x then 2 ^ (i : ℕ) else 0)
private def pairs5 : List (ℕ × ℕ) := [(2, 0), (3, 1), (5, 1), (5, 4), (6, 4), (9, 1), (9, 8), (10, 8), (12, 4), (12, 8), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0)]
private def rp5 (k : Fin 32) : Row × Row := let p := pairs5.getD k (0,0); (asRow p.1, asRow p.2)
private def st : List ℕ := [163208757358, 4294966419, 1202590843676, 3023656977376]
private def r0 : List ℕ := [163208757356, 4294966419, 1202590843676, 3023656977376]
private def r1 : List ℕ := [18446743906205827840, 4294966419, 1202590843676, 3023656977376]
private def r2 : List ℕ := [1202590843660, 4294966419, 163208757358, 3023656977376]
private def r3 : List ℕ := [18446742866823741536, 4294966419, 163208757358, 3023656977376]
private def r4 : List ℕ := [3023656977248, 4294966419, 163208757358, 1202590843676]
private def r5 : List ℕ := [18446741045757607948, 4294966419, 163208757358, 1202590843676]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma frontier : (children 4 st).filter feasible = [r0,r1,r2,r3,r4,r5] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass0 : search 2 3 r0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass1 : search 2 3 r1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass2 : search 2 3 r2 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass3 : search 2 3 r3 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass4 : search 2 3 r4 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass5 : search 2 3 r5 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma verdict : search 3 4 st = false := by
  rw [search_eq_any 2 4 st (by decide +kernel) (by decide +kernel), frontier]
  change [r0,r1,r2,r3,r4,r5].any (search 2 3) = false
  simp only [List.any_cons,List.any_nil,Bool.false_or,pass0,pass1,pass2,pass3,pass4,pass5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma lower : ¬ HasNet 4 tar 4 := by
  apply rejectsOnRows 4 4 3 tar rp5 st _ _ _ _ verdict
  · have h : (∀ c : Bool, tar ≠ fun _ => c) ∧ (∀ i : Fin 4, ∀ c : Bool, tar ≠ signed c (raw i)) := by decide +kernel
    exact ⟨h.1, fun i hi => h.2 ⟨i,hi⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
end Xfeec
namespace Xfffefaa0

private def tar (x : Row) : Bool :=
  Nat.testBit 4294900384 (∑ i : Fin 5, if raw i x then 2 ^ (i : ℕ) else 0)

private def noEdge (x : Row) : Row := ![x 0,false,x 1,x 2,x 3,false,false,false]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private lemma lower : ¬ HasNet 5 tar 7 := by
  intro hn
  have comp : Composite 5 tar := by
    have h : (∀ c : Bool, tar ≠ fun _ => c) ∧
        (∀ i : Fin 5, ∀ c : Bool, tar ≠ signed c (raw i)) := by decide +kernel
    exact ⟨h.1,fun i hi => h.2 ⟨i,hi⟩⟩
  obtain ⟨G,V,o,q,bounds,budget,hlo,hout,facts,old,eq⟩ := modelOfNet hn comp
  apply Xfee8.lower
  apply reduceAt 5 4 7 1 1 o G V q Xfee8.tar noEdge bounds budget hout facts old
  · have inp : ∀ i : Fin 5, (fun x => raw i (noEdge x)) = (fun _ => false) ∨
        ∃ j : Fin 4, (fun x => raw i (noEdge x)) = raw j := by decide +kernel
    intro i hi
    rcases inp ⟨i,hi⟩ with h | ⟨j,h⟩
    · exact h ▸ encodesConstant [] false
    · exact h ▸ seed 4 j j.isLt
  · rw [old 1 (by decide)]
    rfl
  · have h : ∀ x, tar (noEdge x) = Xfee8.tar x := by decide +kernel
    funext x
    change signed q (V o) (noEdge x) = _
    rw [eq,h]
  · have sep : tar (asRow 16) ≠ tar (asRow 18) := by decide +kernel
    apply someUse bounds facts hout (by omega) (asRow 16) (asRow 18)
    · intro bad
      apply sep
      rw [← eq]
      simp [signed,bad]
    · have same : ∀ i : Fin 5, i.val ≠ 1 → raw i (asRow 16) = raw i (asRow 18) := by decide
      intro i hi ine
      rw [old i hi]
      exact same ⟨i,hi⟩ ine

end Xfffefaa0

namespace Xfffef888
private def n : ℕ := 5
private def tar (x : Row) : Bool := Nat.testBit 4294899848 (∑ i : Fin 5, if raw i x then 2 ^ (i : ℕ) else 0)
private def pairs5 : List (ℕ × ℕ) := [(3, 1), (3, 2), (7, 5), (7, 6), (11, 9), (11, 10), (12, 4), (12, 8), (13, 5), (13, 9), (14, 6), (14, 10), (17, 1), (17, 16), (18, 2), (18, 16), (20, 4), (20, 16), (21, 5), (22, 6), (24, 8), (24, 16), (25, 9), (26, 10), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1)]
private def rp5 (k : Fin 32) : Row × Row := let p := pairs5.getD k (0,0); (asRow p.1, asRow p.2)
private def st : List ℕ := [18393847763285848895, 38364344392141887, 3664998673878988, 58558546202071024, 9746071085379584]
private def r0 : List ℕ := [4278190143, 18393847763285848895, 38364344392141887, 3664998673878988, 58558546202071024, 9746071085379584]
private def r1 : List ℕ := [38364340113951744, 18393847763285848895, 38364344392141887, 3664998673878988, 58558546202071024, 9746071085379584]
private def r2 : List ℕ := [18393847759007658752, 18393847763285848895, 38364344392141887, 3664998673878988, 58558546202071024, 9746071085379584]
private def r3 : List ℕ := [14531970309750976, 18393847763285848895, 38364344392141887, 3664998673878988, 58558546202071024, 9746071085379584]
private def r4 : List ℕ := [1127016598602508, 18393847763285848895, 3664998673878988, 38364344392141887, 58558546202071024, 9746071085379584]
private def r5 : List ℕ := [2537982075276480, 18393847763285848895, 3664998673878988, 38364344392141887, 58558546202071024, 9746071085379584]
private def r6 : List ℕ := [18392720746687246387, 18393847763285848895, 3664998673878988, 38364344392141887, 58558546202071024, 9746071085379584]
private def r7 : List ℕ := [50358328348426240, 18393847763285848895, 3664998673878988, 38364344392141887, 58558546202071024, 9746071085379584]
private def r8 : List ℕ := [18016666256409392, 18393847763285848895, 58558546202071024, 38364344392141887, 3664998673878988, 9746071085379584]
private def r9 : List ℕ := [40541879945661632, 18393847763285848895, 58558546202071024, 38364344392141887, 3664998673878988, 9746071085379584]
private def r10 : List ℕ := [18375831097029439503, 18393847763285848895, 58558546202071024, 38364344392141887, 3664998673878988, 9746071085379584]
private def r11 : List ℕ := [12354430478041088, 18393847763285848895, 58558546202071024, 38364344392141887, 3664998673878988, 9746071085379584]
private def r12 : List ℕ := [4468736, 18393847763285848895, 9746071085379584, 38364344392141887, 3664998673878988, 58558546202071024]
private def r13 : List ℕ := [9746071080910848, 18393847763285848895, 9746071085379584, 38364344392141887, 3664998673878988, 58558546202071024]
private def r14 : List ℕ := [18393847763281380159, 18393847763285848895, 9746071085379584, 38364344392141887, 3664998673878988, 58558546202071024]
private def r15 : List ℕ := [43150239342791872, 18393847763285848895, 9746071085379584, 38364344392141887, 3664998673878988, 58558546202071024]
private def r16 : List ℕ := [2256232220462092, 38364344392141887, 3664998673878988, 18393847763285848895, 58558546202071024, 9746071085379584]
private def r17 : List ℕ := [1408766453416896, 38364344392141887, 3664998673878988, 18393847763285848895, 58558546202071024, 9746071085379584]
private def r18 : List ℕ := [36108112171679795, 38364344392141887, 3664998673878988, 18393847763285848895, 58558546202071024, 9746071085379584]
private def r19 : List ℕ := [18406970962863992832, 38364344392141887, 3664998673878988, 18393847763285848895, 58558546202071024, 9746071085379584]
private def r20 : List ℕ := [36037730559331376, 38364344392141887, 58558546202071024, 18393847763285848895, 3664998673878988, 9746071085379584]
private def r21 : List ℕ := [22520815642739648, 38364344392141887, 58558546202071024, 18393847763285848895, 3664998673878988, 9746071085379584]
private def r22 : List ℕ := [2326613832810511, 38364344392141887, 58558546202071024, 18393847763285848895, 3664998673878988, 9746071085379584]
private def r23 : List ℕ := [18385858913674670080, 38364344392141887, 58558546202071024, 18393847763285848895, 3664998673878988, 9746071085379584]
private def r24 : List ℕ := [8962048, 38364344392141887, 9746071085379584, 18393847763285848895, 3664998673878988, 58558546202071024]
private def r25 : List ℕ := [9746071076417536, 38364344392141887, 9746071085379584, 18393847763285848895, 3664998673878988, 58558546202071024]
private def r26 : List ℕ := [38364344383179839, 38364344392141887, 9746071085379584, 18393847763285848895, 3664998673878988, 58558546202071024]
private def r27 : List ℕ := [18398633658240992192, 38364344392141887, 9746071085379584, 18393847763285848895, 3664998673878988, 58558546202071024]
private def r28 : List ℕ := [4032, 3664998673878988, 58558546202071024, 18393847763285848895, 38364344392141887, 9746071085379584]
private def r29 : List ℕ := [58558546202066992, 3664998673878988, 58558546202071024, 18393847763285848895, 38364344392141887, 9746071085379584]
private def r30 : List ℕ := [3664998673874956, 3664998673878988, 58558546202071024, 18393847763285848895, 38364344392141887, 9746071085379584]
private def r31 : List ℕ := [18384520528833605635, 3664998673878988, 58558546202071024, 18393847763285848895, 38364344392141887, 9746071085379584]
private def r32 : List ℕ := [983040, 3664998673878988, 9746071085379584, 18393847763285848895, 38364344392141887, 58558546202071024]
private def r33 : List ℕ := [9746071084396544, 3664998673878988, 9746071085379584, 18393847763285848895, 38364344392141887, 58558546202071024]
private def r34 : List ℕ := [3664998672895948, 3664998673878988, 9746071085379584, 18393847763285848895, 38364344392141887, 58558546202071024]
private def r35 : List ℕ := [18433333003951276083, 3664998673878988, 9746071085379584, 18393847763285848895, 38364344392141887, 58558546202071024]
private def r36 : List ℕ := [15728640, 58558546202071024, 9746071085379584, 18393847763285848895, 38364344392141887, 3664998673878988]
private def r37 : List ℕ := [9746071069650944, 58558546202071024, 9746071085379584, 18393847763285848895, 38364344392141887, 3664998673878988]
private def r38 : List ℕ := [58558546186342384, 58558546202071024, 9746071085379584, 18393847763285848895, 38364344392141887, 3664998673878988]
private def r39 : List ℕ := [18378439456437829647, 58558546202071024, 9746071085379584, 18393847763285848895, 38364344392141887, 3664998673878988]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma frontier : (children 7 st).filter feasible = [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39] := by decide +kernel
private def L0 := (children 6 r0).filter feasible
private def m0 (j : Fin 32) : Fin 32 := ⟨(([1, 0, 3, 2, 5, 4, 6, 7, 10, 11, 8, 9, 14, 15, 12, 13, 16, 17, 19, 18, 20, 21, 23, 22, 1, 1, 1, 1, 1, 1, 1, 1] : List ℕ).getD j 0)%32,by omega⟩
private def m1 (j : Fin 32) : Fin 32 := ⟨(([6, 7, 8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 16, 17, 20, 21, 12, 13, 18, 22, 14, 15, 19, 23, 6, 6, 6, 6, 6, 6, 6, 6] : List ℕ).getD j 0)%32,by omega⟩
private def m2 (j : Fin 32) : Fin 32 := ⟨(([0, 1, 4, 5, 2, 3, 7, 6, 9, 8, 11, 10, 12, 13, 14, 15, 20, 21, 22, 23, 16, 17, 18, 19, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD j 0)%32,by omega⟩
private def m3 (j : Fin 32) : Fin 32 := ⟨(([7, 6, 9, 8, 11, 10, 0, 1, 4, 5, 2, 3, 20, 21, 16, 17, 12, 13, 22, 18, 14, 15, 23, 19, 7, 7, 7, 7, 7, 7, 7, 7] : List ℕ).getD j 0)%32,by omega⟩
private def m4 (j : Fin 32) : Fin 32 := ⟨(([6, 7, 10, 11, 8, 9, 1, 0, 3, 2, 5, 4, 16, 17, 20, 21, 14, 15, 19, 23, 12, 13, 18, 22, 6, 6, 6, 6, 6, 6, 6, 6] : List ℕ).getD j 0)%32,by omega⟩
private def m5 (j : Fin 32) : Fin 32 := ⟨(([1, 0, 5, 4, 3, 2, 7, 6, 11, 10, 9, 8, 14, 15, 12, 13, 20, 21, 23, 22, 16, 17, 19, 18, 1, 1, 1, 1, 1, 1, 1, 1] : List ℕ).getD j 0)%32,by omega⟩
private def m6 (j : Fin 32) : Fin 32 := ⟨(([7, 6, 11, 10, 9, 8, 1, 0, 5, 4, 3, 2, 20, 21, 16, 17, 14, 15, 23, 19, 12, 13, 22, 18, 7, 7, 7, 7, 7, 7, 7, 7] : List ℕ).getD j 0)%32,by omega⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma p0_0 : ((L0.drop 0).take 12).any (search 4 5) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma p0_1 : ((L0.drop 12).take 12).any (search 4 5) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma p0_2 : ((L0.drop 24).take 12).any (search 4 5) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma p0_3 : ((L0.drop 36).take 12).any (search 4 5) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma p0_4 : ((L0.drop 48)).any (search 4 5) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass0 : search 5 6 r0 = false := by
  rw [search_eq_any 4 6 r0 (by decide +kernel) (by decide +kernel)]
  change L0.any (search 4 5) = false
  change (L0.drop 0).any (search 4 5) = false
  rw [← List.take_append_drop 12 (L0.drop 0), List.any_append, p0_0, Bool.false_or, List.drop_drop]
  rw [← List.take_append_drop 12 (L0.drop 12), List.any_append, p0_1, Bool.false_or, List.drop_drop]
  rw [← List.take_append_drop 12 (L0.drop 24), List.any_append, p0_2, Bool.false_or, List.drop_drop]
  rw [← List.take_append_drop 12 (L0.drop 36), List.any_append, p0_3, Bool.false_or, List.drop_drop]
  exact p0_4
private def L1 := (children 6 r1).filter feasible
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma p1_0 : ((L1.drop 0).take 12).any (search 4 5) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma p1_1 : ((L1.drop 12).take 12).any (search 4 5) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma p1_2 : ((L1.drop 24).take 12).any (search 4 5) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma p1_3 : ((L1.drop 36)).any (search 4 5) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass1 : search 5 6 r1 = false := by
  rw [search_eq_any 4 6 r1 (by decide +kernel) (by decide +kernel)]
  change L1.any (search 4 5) = false
  change (L1.drop 0).any (search 4 5) = false
  rw [← List.take_append_drop 12 (L1.drop 0), List.any_append, p1_0, Bool.false_or, List.drop_drop]
  rw [← List.take_append_drop 12 (L1.drop 12), List.any_append, p1_1, Bool.false_or, List.drop_drop]
  rw [← List.take_append_drop 12 (L1.drop 24), List.any_append, p1_2, Bool.false_or, List.drop_drop]
  exact p1_3
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma pass2 : search 5 6 r2 = false := isoReject m0 _ _ r2 r1 pass1 (by decide +kernel)
private def L3 := (children 6 r3).filter feasible
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma p3_0 : ((L3.drop 0).take 12).any (search 4 5) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma p3_1 : ((L3.drop 12).take 12).any (search 4 5) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma p3_2 : ((L3.drop 24)).any (search 4 5) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass3 : search 5 6 r3 = false := by
  rw [search_eq_any 4 6 r3 (by decide +kernel) (by decide +kernel)]
  change L3.any (search 4 5) = false
  change (L3.drop 0).any (search 4 5) = false
  rw [← List.take_append_drop 12 (L3.drop 0), List.any_append, p3_0, Bool.false_or, List.drop_drop]
  rw [← List.take_append_drop 12 (L3.drop 12), List.any_append, p3_1, Bool.false_or, List.drop_drop]
  exact p3_2
private def L4 := (children 6 r4).filter feasible
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma p4_0 : ((L4.drop 0).take 12).any (search 4 5) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma p4_1 : ((L4.drop 12).take 12).any (search 4 5) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma p4_2 : ((L4.drop 24)).any (search 4 5) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass4 : search 5 6 r4 = false := by
  rw [search_eq_any 4 6 r4 (by decide +kernel) (by decide +kernel)]
  change L4.any (search 4 5) = false
  change (L4.drop 0).any (search 4 5) = false
  rw [← List.take_append_drop 12 (L4.drop 0), List.any_append, p4_0, Bool.false_or, List.drop_drop]
  rw [← List.take_append_drop 12 (L4.drop 12), List.any_append, p4_1, Bool.false_or, List.drop_drop]
  exact p4_2
private def L5 := (children 6 r5).filter feasible
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma p5_0 : ((L5.drop 0).take 12).any (search 4 5) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma p5_1 : ((L5.drop 12).take 12).any (search 4 5) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma p5_2 : ((L5.drop 24).take 12).any (search 4 5) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma p5_3 : ((L5.drop 36)).any (search 4 5) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass5 : search 5 6 r5 = false := by
  rw [search_eq_any 4 6 r5 (by decide +kernel) (by decide +kernel)]
  change L5.any (search 4 5) = false
  change (L5.drop 0).any (search 4 5) = false
  rw [← List.take_append_drop 12 (L5.drop 0), List.any_append, p5_0, Bool.false_or, List.drop_drop]
  rw [← List.take_append_drop 12 (L5.drop 12), List.any_append, p5_1, Bool.false_or, List.drop_drop]
  rw [← List.take_append_drop 12 (L5.drop 24), List.any_append, p5_2, Bool.false_or, List.drop_drop]
  exact p5_3
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma pass6 : search 5 6 r6 = false := isoReject m1 _ _ r6 r5 pass5 (by decide +kernel)
private def L7 := (children 6 r7).filter feasible
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma p7_0 : ((L7.drop 0).take 12).any (search 4 5) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma p7_1 : ((L7.drop 12).take 12).any (search 4 5) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma p7_2 : ((L7.drop 24).take 12).any (search 4 5) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma p7_3 : ((L7.drop 36)).any (search 4 5) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass7 : search 5 6 r7 = false := by
  rw [search_eq_any 4 6 r7 (by decide +kernel) (by decide +kernel)]
  change L7.any (search 4 5) = false
  change (L7.drop 0).any (search 4 5) = false
  rw [← List.take_append_drop 12 (L7.drop 0), List.any_append, p7_0, Bool.false_or, List.drop_drop]
  rw [← List.take_append_drop 12 (L7.drop 12), List.any_append, p7_1, Bool.false_or, List.drop_drop]
  rw [← List.take_append_drop 12 (L7.drop 24), List.any_append, p7_2, Bool.false_or, List.drop_drop]
  exact p7_3
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma pass8 : search 5 6 r8 = false := isoReject m2 _ _ r8 r4 pass4 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma pass9 : search 5 6 r9 = false := isoReject m2 _ _ r9 r5 pass5 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma pass10 : search 5 6 r10 = false := isoReject m3 _ _ r10 r5 pass5 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma pass11 : search 5 6 r11 = false := isoReject m2 _ _ r11 r7 pass7 (by decide +kernel)
private def L12 := (children 6 r12).filter feasible
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma p12_0 : ((L12.drop 0).take 12).any (search 4 5) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma p12_1 : ((L12.drop 12).take 12).any (search 4 5) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma p12_2 : ((L12.drop 24).take 12).any (search 4 5) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma p12_3 : ((L12.drop 36)).any (search 4 5) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass12 : search 5 6 r12 = false := by
  rw [search_eq_any 4 6 r12 (by decide +kernel) (by decide +kernel)]
  change L12.any (search 4 5) = false
  change (L12.drop 0).any (search 4 5) = false
  rw [← List.take_append_drop 12 (L12.drop 0), List.any_append, p12_0, Bool.false_or, List.drop_drop]
  rw [← List.take_append_drop 12 (L12.drop 12), List.any_append, p12_1, Bool.false_or, List.drop_drop]
  rw [← List.take_append_drop 12 (L12.drop 24), List.any_append, p12_2, Bool.false_or, List.drop_drop]
  exact p12_3
private def L13 := (children 6 r13).filter feasible
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma p13_0 : ((L13.drop 0).take 12).any (search 4 5) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma p13_1 : ((L13.drop 12).take 12).any (search 4 5) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma p13_2 : ((L13.drop 24)).any (search 4 5) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass13 : search 5 6 r13 = false := by
  rw [search_eq_any 4 6 r13 (by decide +kernel) (by decide +kernel)]
  change L13.any (search 4 5) = false
  change (L13.drop 0).any (search 4 5) = false
  rw [← List.take_append_drop 12 (L13.drop 0), List.any_append, p13_0, Bool.false_or, List.drop_drop]
  rw [← List.take_append_drop 12 (L13.drop 12), List.any_append, p13_1, Bool.false_or, List.drop_drop]
  exact p13_2
private def L14 := (children 6 r14).filter feasible
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma p14_0 : ((L14.drop 0).take 12).any (search 4 5) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma p14_1 : ((L14.drop 12).take 12).any (search 4 5) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma p14_2 : ((L14.drop 24).take 12).any (search 4 5) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma p14_3 : ((L14.drop 36)).any (search 4 5) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass14 : search 5 6 r14 = false := by
  rw [search_eq_any 4 6 r14 (by decide +kernel) (by decide +kernel)]
  change L14.any (search 4 5) = false
  change (L14.drop 0).any (search 4 5) = false
  rw [← List.take_append_drop 12 (L14.drop 0), List.any_append, p14_0, Bool.false_or, List.drop_drop]
  rw [← List.take_append_drop 12 (L14.drop 12), List.any_append, p14_1, Bool.false_or, List.drop_drop]
  rw [← List.take_append_drop 12 (L14.drop 24), List.any_append, p14_2, Bool.false_or, List.drop_drop]
  exact p14_3
private def L15 := (children 6 r15).filter feasible
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma p15_0 : ((L15.drop 0).take 12).any (search 4 5) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma p15_1 : ((L15.drop 12).take 12).any (search 4 5) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma p15_2 : ((L15.drop 24).take 12).any (search 4 5) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma p15_3 : ((L15.drop 36)).any (search 4 5) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma pass15 : search 5 6 r15 = false := by
  rw [search_eq_any 4 6 r15 (by decide +kernel) (by decide +kernel)]
  change L15.any (search 4 5) = false
  change (L15.drop 0).any (search 4 5) = false
  rw [← List.take_append_drop 12 (L15.drop 0), List.any_append, p15_0, Bool.false_or, List.drop_drop]
  rw [← List.take_append_drop 12 (L15.drop 12), List.any_append, p15_1, Bool.false_or, List.drop_drop]
  rw [← List.take_append_drop 12 (L15.drop 24), List.any_append, p15_2, Bool.false_or, List.drop_drop]
  exact p15_3
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma pass16 : search 5 6 r16 = false := isoReject m0 _ _ r16 r4 pass4 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma pass17 : search 5 6 r17 = false := isoReject m0 _ _ r17 r5 pass5 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma pass18 : search 5 6 r18 = false := isoReject m4 _ _ r18 r5 pass5 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma pass19 : search 5 6 r19 = false := isoReject m0 _ _ r19 r7 pass7 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma pass20 : search 5 6 r20 = false := isoReject m5 _ _ r20 r4 pass4 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma pass21 : search 5 6 r21 = false := isoReject m5 _ _ r21 r5 pass5 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma pass22 : search 5 6 r22 = false := isoReject m6 _ _ r22 r5 pass5 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma pass23 : search 5 6 r23 = false := isoReject m5 _ _ r23 r7 pass7 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma pass24 : search 5 6 r24 = false := isoReject m0 _ _ r24 r12 pass12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma pass25 : search 5 6 r25 = false := isoReject m0 _ _ r25 r13 pass13 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma pass26 : search 5 6 r26 = false := isoReject m0 _ _ r26 r14 pass14 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma pass27 : search 5 6 r27 = false := isoReject m0 _ _ r27 r15 pass15 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma pass28 : search 5 6 r28 = false := isoReject m1 _ _ r28 r0 pass0 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma pass29 : search 5 6 r29 = false := isoReject m1 _ _ r29 r1 pass1 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma pass30 : search 5 6 r30 = false := isoReject m3 _ _ r30 r1 pass1 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma pass31 : search 5 6 r31 = false := isoReject m1 _ _ r31 r3 pass3 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma pass32 : search 5 6 r32 = false := isoReject m1 _ _ r32 r12 pass12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma pass33 : search 5 6 r33 = false := isoReject m1 _ _ r33 r13 pass13 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma pass34 : search 5 6 r34 = false := isoReject m1 _ _ r34 r14 pass14 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma pass35 : search 5 6 r35 = false := isoReject m1 _ _ r35 r15 pass15 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma pass36 : search 5 6 r36 = false := isoReject m3 _ _ r36 r12 pass12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma pass37 : search 5 6 r37 = false := isoReject m3 _ _ r37 r13 pass13 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma pass38 : search 5 6 r38 = false := isoReject m3 _ _ r38 r14 pass14 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma pass39 : search 5 6 r39 = false := isoReject m3 _ _ r39 r15 pass15 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma verdict : search 6 7 st = false := by
  rw [search_eq_any 5 7 st (by decide +kernel) (by decide +kernel), frontier]
  change [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39].any (search 5 6) = false
  simp only [List.any_cons,List.any_nil,Bool.false_or,pass0,pass1,pass2,pass3,pass4,pass5,pass6,pass7,pass8,pass9,pass10,pass11,pass12,pass13,pass14,pass15,pass16,pass17,pass18,pass19,pass20,pass21,pass22,pass23,pass24,pass25,pass26,pass27,pass28,pass29,pass30,pass31,pass32,pass33,pass34,pass35,pass36,pass37,pass38,pass39]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma lower : ¬ HasNet 5 tar 7 := by
  apply rejectsOnRows 5 7 6 tar rp5 st _ _ _ _ verdict
  · have h : (∀ c : Bool, tar ≠ fun _ => c) ∧ (∀ i : Fin 5, ∀ c : Bool, tar ≠ signed c (raw i)) := by decide +kernel
    exact ⟨h.1, fun i hi => h.2 ⟨i,hi⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
end Xfffef888
private lemma aboveFail {n k : Nat} {T : Table} (no : ¬ HasNet n T k) (c : Nat)
    (yes : HasNet n T c) : k+1 ≤ c := by
  by_contra! bad
  obtain ⟨P,ord,le,out⟩ := yes
  exact no ⟨P,ord,by omega,out⟩

private lemma reindex (n c : ℕ) (T U : Table) (rho : Row → Row) (hn : HasNet n T c)
    (comp : Composite n T) (eq : (fun x => T (rho x)) = U)
    (repl : ∀ i < n, ∃ j < n, (fun x => raw i (rho x)) = raw j) : HasNet n U c := by
  obtain ⟨G,V,o,q,bounds,budget,_,hout,facts,old,out⟩ := modelOfNet hn comp
  let W : ℕ → Table := fun i x => V i (rho x)
  have good : ValidNet (basis n).length [] := by intro i hi; simp at hi
  have prior (i : ℕ) (hi : i < n) : Encodes (basis n) [] (W i) := by
    obtain ⟨j,hj,rel⟩ := repl i hi
    change Encodes (basis n) [] (fun x => V i (rho x))
    rw [old i hi,rel]
    exact seed n j hj
  obtain ⟨Q,ord,cost,all⟩ := compileFree G [] W n bounds (restrictFacts G V n rho facts) good prior
  have e := encodeSign (all o hout) q
  have h : signed q (W o) = U := by
    rw [← eq]
    funext x
    exact congrFun out (rho x)
  exact ⟨Q,basisLen n ▸ ord,by simp only [List.length_nil,Nat.zero_add] at cost; omega,h ▸ e⟩

private def arity (h : Fin 26) : ℕ := if h.val < 12 then 5 else 4
private def minimum (h : Fin 26) : ℕ := ([8, 4, 8, 6, 8, 6, 8, 4, 8, 4, 6, 4, 5, 5, 5, 5, 7, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ).getD h 0
private def masks (h : Fin 26) : ℕ := ([4294899848, 4294967288, 4294900384, 4294967020, 4294900384, 4294967020, 4294896320, 4294967274, 4294896320, 4294967274, 4293585600, 4294967294, 65216, 65216, 65160, 65160, 65256, 65512, 65512, 65184, 65184, 65260, 65184, 65184, 65260, 65216] : List ℕ).getD h 0
private def naturalTarget (h : Fin 26) (x : Row) : Bool :=
  (masks h).testBit (∑ i : Fin (arity h), if raw i x then 2 ^ (i : ℕ) else 0)
private def mapping (h : Fin 26) : List ℕ := ([[0, 1, 2, 3, 4], [0, 1, 2, 3, 4], [0, 1, 2, 3, 4], [0, 1, 2, 3, 4], [0, 1, 2, 3, 4], [0, 1, 2, 3, 4], [0, 2, 3, 1, 4], [2, 0, 1, 3, 4], [0, 2, 3, 1, 4], [2, 0, 1, 3, 4], [0, 1, 2, 3, 4], [0, 1, 2, 3, 4], [0, 1, 2, 3], [0, 1, 2, 3], [0, 1, 2, 3], [0, 1, 2, 3], [0, 1, 2, 3], [0, 1, 2, 3], [0, 1, 2, 3], [0, 1, 2, 3], [0, 1, 2, 3], [0, 1, 2, 3], [0, 1, 2, 3], [0, 1, 2, 3], [0, 1, 2, 3], [0, 1, 2, 3]] : List (List ℕ)).getD h []
private def rho (h : Fin 26) (x : Row) : Row := fun j => raw ((mapping h).getD j 0) x
private def canonical (h : Fin 26) : Table := ([Xfffef888.tar,Xfffffff8.tar,Xfffefaa0.tar,Xfffffeec.tar,Xfffefaa0.tar,Xfffffeec.tar,Xfffef888.tar,Xfffffff8.tar,Xfffef888.tar,Xfffffff8.tar,Xffeaeac0.tar,Xfffffffe.tar,Xfec0.tar,Xfec0.tar,Xfe88.tar,Xfe88.tar,Xfee8.tar,Xffe8.tar,Xffe8.tar,Xfea0.tar,Xfea0.tar,Xfeec.tar,Xfea0.tar,Xfea0.tar,Xfeec.tar,Xfec0.tar] : List Table).getD h zeroTable
set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private lemma laneCost (h : Fin 26) (c : ℕ) (hn : HasNet (arity h) (naturalTarget h) c) :
    minimum h ≤ c := by
  have H : ∀ (h : Fin 26), (∀ v : Bool, naturalTarget h ≠ fun _ => v) ∧
          (∀ i : Fin (arity h), ∀ v : Bool, naturalTarget h ≠ signed v (raw i)) := by decide +kernel
  have E : ∀ h : Fin 26, (fun x => naturalTarget h (rho h x)) = canonical h := by decide +kernel
  have R : ∀ h : Fin 26, ∀ i : Fin (arity h), ∃ j : Fin (arity h),
      (fun x => raw i (rho h x)) = raw j := by decide +kernel
  have yes := reindex (arity h) c (naturalTarget h) (canonical h) (rho h) hn
    ⟨(H h).1,fun i hi => (H h).2 ⟨i,hi⟩⟩ (E h)
    (fun i hi => by obtain ⟨j,hj⟩ := R h ⟨i,hi⟩; exact ⟨j,j.isLt,hj⟩)
  have all : ∀ h : Fin 26, ¬ HasNet (arity h) (canonical h) (minimum h - 1) := by
    intro h
    fin_cases h
    · exact Xfffef888.lower
    · exact Xfffffff8.lower
    · exact Xfffefaa0.lower
    · exact Xfffffeec.lower
    · exact Xfffefaa0.lower
    · exact Xfffffeec.lower
    · exact Xfffef888.lower
    · exact Xfffffff8.lower
    · exact Xfffef888.lower
    · exact Xfffffff8.lower
    · exact Xffeaeac0.lower
    · exact Xfffffffe.lower
    · exact Xfec0.lower
    · exact Xfec0.lower
    · exact Xfe88.lower
    · exact Xfe88.lower
    · exact Xfee8.lower
    · exact Xffe8.lower
    · exact Xffe8.lower
    · exact Xfea0.lower
    · exact Xfea0.lower
    · exact Xfeec.lower
    · exact Xfea0.lower
    · exact Xfea0.lower
    · exact Xfeec.lower
    · exact Xfec0.lower
  have hp : ∀ j : Fin 26, 1 ≤ minimum j := by decide
  have bound := aboveFail (all h) c yes
  have hm := hp h
  omega

end FiveCuts

namespace L122232Numeric

def big (ds : List Nat) : Nat := ds.foldr (fun d r => d + (r <<< 60)) 0
def allBits : Nat := 0xfffffffffffffffffffff000000ff000000ff00000000f0f0f0f000000f0f00000f0f000f000f000f000f00000000cccccccc000033330000333300330033003300330c0c0c0c0c0c0c0c303030303030303003030303030303030000555500005555005500550055005505050505050505051111111111111111ffffffff0000000000000000ffffffffffff0000ffff00000000ffff0000ffffff00ff00ff00ff0000ff00ff00ff00fff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fcccccccccccccccc3333333333333333aaaaaaaaaaaaaaaa5555555555555555
def lanes : Nat := 0x10000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001
def bias : Nat := 0x1a000000000000001a000000000000001a000000000000001a000000000000001a000000000000001a000000000000001a000000000000001a000000000000001a000000000000001c000000000000001a000000000000001a000000000000001a000000000000001a0000000000000019000000000000001b0000000000000019000000000000001d0000000000000019000000000000001d000000000000001b000000000000001d000000000000001b000000000000001d0000000000000019000000000000001d
def flags : Nat := 0x200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020
def pairMask : Nat := 4398046511103

def spread (x : Nat) : Nat :=
  let x := x ||| (x >>> 1)
  let x := x ||| (x >>> 2)
  let x := x ||| (x >>> 4)
  let x := x ||| (x >>> 8)
  let x := x ||| (x >>> 16)
  (x ||| (x >>> 32)) &&& lanes

def red (x y : Nat) : Nat :=
  let d := x ^^^ y
  lanes ^^^ (spread d &&& spread (d ^^^ allBits))

abbrev Wire := Nat × Nat × Nat
def mk (x : Nat) : Wire := (x, red x 0, ((x >>> 1664) ^^^ (x >>> 1706)) &&& pairMask)
def prim : List Nat := [0x9200a8ab0024c03f3fc000000aa000000aa00000000a0a0a0a000000a0a00000a0a000a000a000a000a0000000088888888000022220000222200220022002200220808080808080808202020202020202002020202020202020000000000000000000000000000000000000000000000000000000000000000aaaaaaaa0000000000000000aaaaaaaaaaaa0000aaaa00000000aaaa0000aaaaaa00aa00aa00aa0000aa00aa00aa00aaa0a0a0a0a0a0a0a00a0a0a0a0a0a0a0a88888888888888882222222222222222aaaaaaaaaaaaaaaa0000000000000000, 0x441832323291070cccccf000000cc000000cc00000000c0c0c0c000000c0c00000c0c000c000c000c000c00000000cccccccc000000000000000000000000000000000c0c0c0c0c0c0c0c000000000000000000000000000000000000444400004444004400440044004404040404040404040000000000000000cccccccc0000000000000000cccccccccccc0000cccc00000000cccc0000cccccc00cc00cc00cc0000cc00cc00cc00ccc0c0c0c0c0c0c0c00c0c0c0c0c0c0c0ccccccccccccccccc000000000000000088888888888888884444444444444444, 0x88c0c1c1c1623830f0f0f000000f0000000f000000000f0f0f0f00000000000000000000000000000000000000000c0c0c0c0000030300000303000300030003000300000000000000000303030303030303000000000000000000000505000005050005000500050005000000000000000001010101010101010f0f0f0f00000000000000000f0f0f0f0f0f00000f0f000000000f0f00000f0f0f000f000f000f00000f000f000f000f0f0f0f0f0f0f0f0f00000000000000000c0c0c0c0c0c0c0c03030303030303030a0a0a0a0a0a0a0a05050505050505050, 0xe00a8035403c03f00ff0000000000000000000000000f000f00000000f0000000f00000000000000000000000000cc00cc00000033000000330000000000000000000c000c000c000c00300030003000300003000300030003000000550000005500000000000000000005000500050005001100110011001100ff00ff000000000000000000ff00ff00ff000000ff0000000000ff000000ff00ff00ff00ff00ff000000000000000000f000f000f000f0000f000f000f000f00cc00cc00cc00cc003300330033003300aa00aa00aa00aa005500550055005500, 0xe0005754003c003fff000000000000000000000000000f0f000000000000000000000000f0000000f000000000000cccc0000000000000000000000330000003300000c0c00000c0c0000303000003030000003030000030300000000000000000000005500000055000005050000050500001111000011110000ffff00000000000000000000ffff0000ffff0000ffff00000000000000000000ff000000ff00000000ff000000ff0000f0f00000f0f000000f0f00000f0f0000cccc0000cccc00003333000033330000aaaa0000aaaa00005555000055550000, 0x11250000003fffc000000000000ff00000000000000000000000000000f0f00000000000f000f000000000000000000000000000033330000000000330033000000000c0c0c0c00000000303030300000000003030303000000000000555500000000005500550000000005050505000000001111111100000000ffffffff000000000000000000000000ffff0000000000000000ffff00000000ff00ff000000000000ff00ff00000000f0f0f0f0000000000f0f0f0f00000000cccccccc000000003333333300000000aaaaaaaa000000005555555500000000]
def start : List Wire := prim.map mk

def picks : List Wire → List (Wire × List Wire)
  | [] => []
  | a :: xs => (a,xs) :: (picks xs).map (fun (b,bs) => (b,a::bs))

def pairs : List Wire → List (Wire × Wire × List Wire)
  | [] => []
  | a :: xs => (picks xs).map (fun (b,bs) => (a,b,bs)) ++
      (pairs xs).map (fun (b,c,bs) => (b,c,a::bs))

def inv (n : Bool) (w : Wire) : Nat := if n then w.1 ^^^ allBits else w.1
def keep (k : Bool) (w : Wire) : List Wire := if k then [w] else []
def consts (s : List Wire) : Nat := s.foldr (fun w a => w.2.1 + a) 0
def covered (s : List Wire) : Nat := s.foldr (fun w a => w.2.2 ||| a) 0
def credit (x a b : Nat) := red x 0 ||| red x a ||| red x b
def newE (x : Nat) (a b : Wire) (e : Nat) := e + credit x a.1 b.1
def valid (left : Nat) (w : Wire) (t : List Wire) (c v e : Nat) : Bool :=
  t.length < left && (v ||| w.2.2) == pairMask && ((e+c+w.2.1+bias) &&& flags) == 0

def optsList (left : Nat) (a b : Wire) (rest : List Wire) (e : Nat) : List (List Wire × Nat) :=
  let c := consts rest
  let v := covered rest
  [a.1 &&& b.1, inv true a &&& b.1, a.1 &&& inv true b, inv true a &&& inv true b].flatMap (fun x =>
    let w := mk x
    let e' := newE x a b e
    let k := fun t c v => if valid left w t c v e' then [(w::t,e')] else []
    k rest c v ++ k (a::rest) (c+a.2.1) (v ||| a.2.2) ++
      k (b::rest) (c+b.2.1) (v ||| b.2.2) ++
      k (a::b::rest) (c+a.2.1+b.2.1) (v ||| a.2.2 ||| b.2.2))

def children (left : Nat) (s : List Wire) (e : Nat) : List (List Wire × Nat) :=
  (pairs s).flatMap fun (a,b,r) => optsList left a b r e

def search : Nat → Nat → List Wire → Nat → Bool
  | 0, _, _, _ => true
  | fuel+1, left, s, e => s.length == 1 ||
      (children left s e).any (fun z => search fuel (left-1) z.1 z.2)

lemma picks_hit (x : Wire) (pre suf : List Wire) :
    (x, pre ++ suf) ∈ picks (pre ++ x :: suf) := by
  induction pre with
  | nil => simp [picks]
  | cons z pre ih =>
    simp only [List.cons_append, picks, List.mem_cons, List.mem_map]
    exact Or.inr ⟨(x, pre ++ suf), ih, rfl⟩

lemma pairs_hit (a b : Wire) (pre mid suf : List Wire) :
    (a, b, pre ++ (mid ++ suf)) ∈ pairs (pre ++ a :: (mid ++ b :: suf)) := by
  induction pre with
  | nil =>
    simp only [List.nil_append, pairs, List.mem_append, List.mem_map]
    exact Or.inl ⟨(b, mid ++ suf), picks_hit b mid suf, rfl⟩
  | cons z pre ih =>
    simp only [List.cons_append, pairs, List.mem_append, List.mem_map]
    exact Or.inr ⟨(a, b, pre ++ (mid ++ suf)), ih, rfl⟩

lemma pairs_perm (a b : Wire) (pre mid suf : List Wire) :
    (pre ++ a :: (mid ++ b :: suf)).Perm (a :: b :: (pre ++ (mid ++ suf))) := by
  apply List.Perm.trans List.perm_middle
  apply List.Perm.cons
  simpa [List.append_assoc] using
    (List.perm_middle (l₁ := pre ++ mid) (l₂ := suf) (a := b))

lemma pairs_cover {s rest : List Wire} {x y : Wire} (hs : s.Perm (x :: y :: rest)) :
    ∃ a b t, (a,b,t) ∈ pairs s ∧ t.Perm rest ∧ ((a=x ∧ b=y) ∨ (a=y ∧ b=x)) := by
  have hx : x ∈ s := hs.mem_iff.mpr (by simp)
  obtain ⟨pre, suf, rfl⟩ := List.mem_iff_append.mp hx
  have hr := (List.perm_cons x).mp (List.perm_middle.symm.trans hs)
  have hy : y ∈ pre ++ suf := hr.mem_iff.mpr (by simp)
  rcases List.mem_append.mp hy with hy | hy
  · obtain ⟨l,m,rfl⟩ := List.mem_iff_append.mp hy
    have hp : (l ++ y :: (m ++ x :: suf)).Perm (x :: y :: rest) := by
      simpa [List.append_assoc] using hs
    have hrest := (List.perm_cons x).mp ((List.perm_cons y).mp
      ((pairs_perm y x l m suf).symm.trans (hp.trans (List.Perm.swap _ _ _))))
    refine ⟨y,x,l ++ (m ++ suf),?_,hrest,Or.inr ⟨rfl,rfl⟩⟩
    simpa [List.append_assoc] using pairs_hit y x l m suf
  · obtain ⟨m,r,rfl⟩ := List.mem_iff_append.mp hy
    exact ⟨x,y,pre ++ (m ++ r),pairs_hit x y pre m r,
      (List.perm_cons y).mp ((List.perm_cons x).mp ((pairs_perm x y pre m r).symm.trans hs)),
      Or.inl ⟨rfl,rfl⟩⟩

lemma consts_cons (a : Wire) (s : List Wire) : consts (a::s) = a.2.1 + consts s := rfl
lemma covered_cons (a : Wire) (s : List Wire) : covered (a::s) = a.2.2 ||| covered s := rfl
lemma perm_consts {s t : List Wire} (h : s.Perm t) : consts s = consts t := by
  induction h with
  | nil => rfl
  | cons a h ih => simp only [consts_cons,ih]
  | swap a b l => simp only [consts_cons,Nat.add_left_comm]
  | trans h g ih ig => exact ih.trans ig
lemma perm_covered {s t : List Wire} (h : s.Perm t) : covered s = covered t := by
  induction h with
  | nil => rfl
  | cons a h ih => simp only [covered_cons,ih]
  | swap a b l => simp only [covered_cons,Nat.or_left_comm]
  | trans h g ih ig => exact ih.trans ig

lemma valid_of {left : Nat} {w : Wire} {t : List Wire} {c v e : Nat}
    (hc : c = consts t) (hv : v = covered t) (hl : (w::t).length ≤ left)
    (hcov : covered (w::t) = pairMask)
    (hflag : ((e + consts (w::t) + bias) &&& flags) = 0) :
    valid left w t c v e = true := by
  have ht : t.length < left := by simpa [Nat.succ_le_iff] using hl
  rw [covered_cons, Nat.or_comm] at hcov
  rw [consts_cons] at hflag
  simpa [valid, hc, hv, ht, hcov, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hflag

lemma optsList_hit (left : Nat) (a b : Wire) (rest : List Wire) (e : Nat)
    (nx ny kx ky : Bool)
    (x : Nat := inv nx a &&& inv ny b) (hx : x = inv nx a &&& inv ny b := by rfl)
    (t : List Wire := keep kx a ++ keep ky b ++ rest)
    (ht : t = keep kx a ++ keep ky b ++ rest := by rfl)
    (en : Nat := newE x a b e) (he : en = newE x a b e := by rfl)
    (hl : (mk x :: t).length ≤ left)
    (hcov : covered (mk x :: t) = pairMask)
    (hflag : ((en + consts (mk x :: t) + bias) &&& flags) = 0) :
    (mk x :: t,en) ∈ optsList left a b rest e := by
  subst t
  subst en
  apply List.mem_flatMap.mpr
  refine ⟨x,?_,?_⟩
  · cases nx <;> cases ny <;> simp [hx,inv]
  · cases kx <;> cases ky <;> simp only [keep, Bool.false_eq_true, ↓reduceIte,
      List.nil_append, List.cons_append] at *
    · have h := valid_of (c:=consts rest) (v:=covered rest) rfl rfl hl hcov hflag
      simp [h]
    · have h := valid_of (c:=consts rest + b.2.1) (v:=covered rest ||| b.2.2)
        (by simp [consts_cons,Nat.add_comm]) (by simp [covered_cons,Nat.or_comm]) hl hcov hflag
      simp [h]
    · have h := valid_of (c:=consts rest + a.2.1) (v:=covered rest ||| a.2.2)
        (by simp [consts_cons,Nat.add_comm]) (by simp [covered_cons,Nat.or_comm]) hl hcov hflag
      simp [h]
    · have h := valid_of (c:=consts rest + a.2.1 + b.2.1) (v:=covered rest ||| a.2.2 ||| b.2.2)
        (by simp [consts_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm])
        (by simp [covered_cons,Nat.or_assoc,Nat.or_comm,Nat.or_left_comm]) hl hcov hflag
      simp [h]
lemma step_accepts {s r : List Wire} {a b : Wire} {e fuel left : Nat}
    (nx ny kx ky : Bool) (hperm : s.Perm (a::b::r))
    (x : Nat := inv nx a &&& inv ny b) (hx : x = inv nx a &&& inv ny b := by rfl)
    (t : List Wire := mk x :: (keep kx a ++ keep ky b ++ r))
    (ht : t = mk x :: (keep kx a ++ keep ky b ++ r) := by rfl)
    (en : Nat := newE x a b e) (he : en = newE x a b e := by rfl)
    (hl : t.length ≤ left) (hc : covered t = pairMask) (hf : ((en + consts t + bias) &&& flags) = 0)
    (hk : ∀ s', s'.Perm t → search fuel (left-1) s' en = true) :
    search (fuel+1) left s e = true := by
  obtain ⟨a',b',rs,hm,hr,hab⟩ := pairs_cover hperm
  apply Bool.or_eq_true_iff.mpr
  right
  apply List.any_eq_true.mpr
  subst t
  rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have hp := (hr.append_left (keep kx a' ++ keep ky b')).cons (mk x)
    have hm' := optsList_hit left a' b' rs e nx ny kx ky x hx _ rfl en he
      (hp.length_eq ▸ hl) ((perm_covered hp).trans hc) (by simpa only [perm_consts hp] using hf)
    exact ⟨_,List.mem_flatMap.mpr ⟨(a',b',rs),hm,hm'⟩, hk _ hp⟩
  · have hr' : (keep ky a' ++ keep kx b' ++ rs).Perm (keep kx b' ++ keep ky a' ++ r) :=
      (List.perm_append_comm.append_right rs).trans (hr.append_left _)
    have hp := hr'.cons (mk x)
    have hx' : x = inv ny a' &&& inv nx b' := hx.trans (Nat.and_comm _ _)
    have he' : en = newE x a' b' e := by simpa [newE,credit,Nat.or_assoc,Nat.or_left_comm,Nat.or_comm] using he
    have hm' := optsList_hit left a' b' rs e ny nx ky kx x hx' _ rfl en he'
      (hp.length_eq ▸ hl) ((perm_covered hp).trans hc) (by simpa only [perm_consts hp] using hf)
    exact ⟨_,List.mem_flatMap.mpr ⟨(a',b',rs),hm,hm'⟩, hk _ hp⟩

lemma picks_sound {x : Wire} {s t : List Wire} (hm : (x,t) ∈ picks s) : s.Perm (x::t) := by
  induction s generalizing t with
  | nil => simp [picks] at hm
  | cons a as ih =>
    simp only [picks,List.mem_cons,List.mem_map] at hm
    rcases hm with eq | ⟨⟨b,bs⟩,hb,eq⟩
    · cases eq
      exact List.Perm.refl _
    · cases eq
      exact ((ih hb).cons a).trans (List.Perm.swap _ _ _)
lemma pairs_sound {x y : Wire} {s t : List Wire} (hm : (x,y,t) ∈ pairs s) : s.Perm (x::y::t) := by
  induction s generalizing t with
  | nil => simp [pairs] at hm
  | cons a as ih =>
    simp only [pairs,List.mem_append,List.mem_map] at hm
    rcases hm with ⟨⟨b,bs⟩,hb,eq⟩ | ⟨⟨b,c,bs⟩,hb,eq⟩
    · cases eq
      exact (picks_sound hb).cons _
    · cases eq
      exact (((ih hb).cons a).trans (List.Perm.swap _ _ _)).trans ((List.Perm.swap _ _ _).cons _)

lemma valid_to {left : Nat} {w : Wire} {t : List Wire} {c v e : Nat}
    (hc : c = consts t) (hv : v = covered t) (ok : valid left w t c v e = true) :
    (w::t).length ≤ left ∧ covered (w::t) = pairMask ∧ ((e+consts (w::t)+bias) &&& flags) = 0 := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨hl, hcov⟩, hfl⟩ := ok
  exact ⟨by simpa using hl, by simpa [covered_cons,hv,Nat.or_comm] using hcov,
    by simpa [consts_cons,hc,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hfl⟩

lemma keep_sound {left : Nat} {w : Wire} {t : List Wire} {c v e : Nat} {z : List Wire × Nat}
    (hc : c = consts t) (hv : v = covered t)
    (hm : z ∈ (if valid left w t c v e then [(w::t,e)] else [])) :
    z = (w::t,e) ∧ (w::t).length ≤ left ∧ covered (w::t) = pairMask ∧
      ((e+consts (w::t)+bias) &&& flags) = 0 := by
  split at hm
  · rename_i h
    exact ⟨List.mem_singleton.mp hm, valid_to hc hv h⟩
  · simp at hm

lemma opts_sound {left : Nat} {a b : Wire} {r : List Wire} {e : Nat} {z : List Wire × Nat}
    (hm : z ∈ optsList left a b r e) :
    ∃ nx ny kx ky : Bool,
      let x := inv nx a &&& inv ny b
      let t := mk x :: (keep kx a ++ keep ky b ++ r)
      let en := newE x a b e
      z = (t,en) ∧ t.length ≤ left ∧ covered t = pairMask ∧ ((en+consts t+bias) &&& flags) = 0 := by
  obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp hm
  have hs : ∃ nx ny, inv nx a &&& inv ny b = x := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with hx|hx|hx|hx
    · exact ⟨false,false,hx.symm⟩
    · exact ⟨true,false,hx.symm⟩
    · exact ⟨false,true,hx.symm⟩
    · exact ⟨true,true,hx.symm⟩
  obtain ⟨nx,ny,rfl⟩ := hs
  refine ⟨nx,ny,?_⟩
  simp only [List.mem_append] at h
  rcases h with ((h|h)|h)|h
  · exact ⟨false,false,keep_sound rfl rfl h⟩
  · exact ⟨true,false,keep_sound (by simp [keep,consts_cons,Nat.add_comm])
      (by simp [keep,covered_cons,Nat.or_comm]) h⟩
  · exact ⟨false,true,keep_sound (by simp [keep,consts_cons,Nat.add_comm])
      (by simp [keep,covered_cons,Nat.or_comm]) h⟩
  · exact ⟨true,true,keep_sound (by simp [keep,consts_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm])
      (by simp [keep,covered_cons,Nat.or_assoc,Nat.or_comm,Nat.or_left_comm]) h⟩

lemma search_move (n left : Nat) {s t : List Wire} {e : Nat} (hp : s.Perm t)
    (yes : search n left s e = true) : search n left t e = true := by
  induction n generalizing left s t e with
  | zero => rfl
  | succ n ih =>
    rw [search] at yes
    rcases Bool.or_eq_true_iff.mp yes with one | use
    · rw [search]
      exact Bool.or_eq_true_iff.mpr (.inl (hp.length_eq ▸ one))
    · obtain ⟨z,hz,hyes⟩ := List.any_eq_true.mp use
      obtain ⟨⟨a,b,r⟩,hpair,hm⟩ := List.mem_flatMap.mp hz
      obtain ⟨nx,ny,kx,ky,hz,hl,hc,hf⟩ := opts_sound hm
      subst z
      apply step_accepts nx ny kx ky (hp.symm.trans (pairs_sound hpair)) _ rfl _ rfl _ rfl hl hc hf
      intro t ht
      exact ih _ ht.symm hyes

lemma search_perm (n left : Nat) {s t : List Wire} {e : Nat} (hp : s.Perm t) :
    search n left s e = search n left t e := Bool.eq_iff_iff.mpr
      ⟨search_move n left hp,search_move n left hp.symm⟩
def wide (k x : Nat) : Nat := x ||| (x >>> k)
lemma wide_or (k a b : Nat) : wide k (a ||| b) = wide k a ||| wide k b := by
  unfold wide
  rw [Nat.shiftRight_or_distrib]
  ac_rfl
lemma spread_or (a b : Nat) : spread (a ||| b) = spread a ||| spread b := by
  change (wide 32 (wide 16 (wide 8 (wide 4 (wide 2 (wide 1 (a ||| b)))))) &&& lanes) = _
  repeat' rw [wide_or]
  exact Nat.and_or_distrib_right _ _ _

def neg (x : Nat) := x ^^^ allBits
def legal (x : Nat) : Prop := x &&& allBits = x
lemma neg_legal {u : Nat} (h : legal u) : legal (neg u) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h' := congrArg (fun n : Nat => n.testBit i) h
  simp only [neg,Nat.testBit_and,Nat.testBit_xor] at *
  cases hu0 : u.testBit i <;> cases hF : allBits.testBit i <;> simp_all

lemma quad_ident {a b : Nat} (ha : legal a) (hb : legal b) :
    ((a &&& b) ^^^ allBits = neg a &&& neg b ||| neg a &&& b ||| a &&& neg b) ∧
    ((a &&& b) ^^^ a = a &&& neg b) ∧
    ((a &&& neg b) ^^^ allBits = neg a &&& neg b ||| neg a &&& b ||| a &&& b) ∧
    ((a &&& b) ^^^ b = neg a &&& b) ∧
    ((neg a &&& b) ^^^ allBits = neg a &&& neg b ||| a &&& neg b ||| a &&& b) := by
  repeat' apply And.intro
  all_goals
    apply Nat.eq_of_testBit_eq
    intro i
    have ha' := congrArg (fun n : Nat => n.testBit i) ha
    have hb' := congrArg (fun n : Nat => n.testBit i) hb
    simp only [neg,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or] at *
    cases hA : a.testBit i <;> cases hB : b.testBit i <;> cases hF : allBits.testBit i <;> simp_all

lemma red_neg (x a : Nat) : red x (neg a) = red x a := by
  simp only [red,neg,← Nat.xor_assoc,Nat.xor_xor_cancel_right]
  rw [Nat.and_comm]
lemma qcredit {a b : Nat} (ha : legal a) (hb : legal b) :
    credit (a &&& b) a b =
      lanes ^^^ (spread (a &&& b) &&& spread (a &&& neg b) &&& spread (neg a &&& b)) := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := quad_ident ha hb
  simp only [credit,red,Nat.xor_zero,h1,h2,h3,h4,h5,spread_or]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor]
  by_cases hl : lanes.testBit i = true
  · simp only [hl]
    cases (spread (a &&& b)).testBit i <;>
      cases (spread (neg a &&& neg b)).testBit i <;>
      cases (spread (neg a &&& b)).testBit i <;>
      cases (spread (a &&& neg b)).testBit i <;> rfl
  · have hh : lanes.testBit i = false := by simpa using hl
    simp [spread,Nat.testBit_and,hh]


def fastEntry (w q o1 o2 diag : Nat) : Wire × Nat :=
  let c := lanes ^^^ (q &&& (o1 ||| o2 ||| diag))
  let cred := lanes ^^^ (q &&& o1 &&& o2)
  ((w,c,((w >>> 1664) ^^^ (w >>> 1706)) &&& pairMask),cred)

def fastPairs (a b : Wire) : List (Wire × Nat) :=
  let w00 := a.1 &&& b.1
  let w10 := inv true a &&& b.1
  let w01 := a.1 &&& inv true b
  let w11 := inv true a &&& inv true b
  let p00 := spread w00
  let p10 := spread w10
  let p01 := spread w01
  let p11 := spread w11
  if (a.1 &&& allBits) = a.1 ∧ (b.1 &&& allBits) = b.1 then
    [fastEntry w00 p00 p10 p01 p11, fastEntry w10 p10 p00 p11 p01,
     fastEntry w01 p01 p11 p00 p10, fastEntry w11 p11 p01 p10 p00]
  else
    [w00,w10,w01,w11].map (fun w => (mk w,credit w a.1 b.1))


lemma neg_neg (x : Nat) : neg (neg x) = x := by simp [neg, Nat.xor_xor_cancel_right]
lemma credit_neg_left (x a b : Nat) : credit x (neg a) b = credit x a b := by simp only [credit,red_neg]
lemma credit_neg_right (x a b : Nat) : credit x a (neg b) = credit x a b := by simp only [credit,red_neg]
lemma entry_ok {a b : Nat} (ha : legal a) (hb : legal b) :
    fastEntry (a &&& b) (spread (a &&& b)) (spread (neg a &&& b))
        (spread (a &&& neg b)) (spread (neg a &&& neg b)) =
    (mk (a &&& b),credit (a &&& b) a b) := by
  have h := (quad_ident ha hb).1
  unfold fastEntry mk
  rw [qcredit ha hb]
  simp only [red,Nat.xor_zero,h,spread_or]
  simp only [Nat.or_assoc,Nat.or_comm,Nat.or_left_comm,Nat.and_assoc,Nat.and_left_comm,Nat.and_comm]
lemma fastPairs_ok (a b : Wire) : fastPairs a b =
    [a.1 &&& b.1, inv true a &&& b.1, a.1 &&& inv true b, inv true a &&& inv true b].map
      (fun w => (mk w,credit w a.1 b.1)) := by
  unfold fastPairs
  split
  · rename_i hh
    obtain ⟨ha,hb⟩ := hh
    have h0 := entry_ok ha hb
    have h1 := entry_ok (neg_legal ha) hb
    have h2 := entry_ok ha (neg_legal hb)
    have h3 := entry_ok (neg_legal ha) (neg_legal hb)
    simp only [neg_neg,credit_neg_left,credit_neg_right] at h1 h2 h3
    change [_,_,_,_] = [_,_,_,_]
    change [fastEntry (a.1 &&& b.1) _ _ _ _,
      fastEntry (neg a.1 &&& b.1) _ _ _ _,fastEntry (a.1 &&& neg b.1) _ _ _ _,
      fastEntry (neg a.1 &&& neg b.1) _ _ _ _] = _
    simp only [show inv true a = neg a.1 from rfl, show inv true b = neg b.1 from rfl]
    rw [h0,h1,h2,h3]
  · rfl

def optsFast (left : Nat) (a b : Wire) (rest : List Wire) (e : Nat) : List (List Wire × Nat) :=
  let c := consts rest
  let v := covered rest
  (fastPairs a b).flatMap (fun pair =>
    let w := pair.1
    let en := e + pair.2
    let k := fun t c v => if valid left w t c v en then [(w::t,en)] else []
    k rest c v ++ k (a::rest) (c+a.2.1) (v ||| a.2.2) ++
      k (b::rest) (c+b.2.1) (v ||| b.2.2) ++
      k (a::b::rest) (c+a.2.1+b.2.1) (v ||| a.2.2 ||| b.2.2))
lemma optsFast_eq (left : Nat) (a b : Wire) (rest : List Wire) (e : Nat) :
    optsFast left a b rest e = optsList left a b rest e := by
  unfold optsFast
  rw [fastPairs_ok]
  rfl

def childrenFast (left : Nat) (s : List Wire) (e : Nat) : List (List Wire × Nat) :=
  (pairs s).flatMap fun (a,b,r) => optsFast left a b r e
lemma childrenFast_eq (left : Nat) (s : List Wire) (e : Nat) :
    childrenFast left s e = children left s e := by simp only [childrenFast,children,optsFast_eq]

def searchFast : Nat → Nat → List Wire → Nat → Bool
  | 0, _, _, _ => true
  | fuel+1, left, s, e => s.length == 1 ||
      (childrenFast left s e).any (fun z => searchFast fuel (left-1) z.1 z.2)
lemma searchFast_eq (fuel left : Nat) (s : List Wire) (e : Nat) : searchFast fuel left s e = search fuel left s e := by
  induction fuel generalizing left s e with
  | zero => rfl
  | succ n ih => simp only [searchFast,search,childrenFast_eq,ih]

def arrange (left : Nat) (s : List Wire) : List Wire :=
  if left = 8 then s.insertionSort (fun a b => a.1 ≤ b.1) else s
lemma arrange_perm (left : Nat) (s : List Wire) : (arrange left s).Perm s := by
  unfold arrange
  split
  · exact List.perm_insertionSort _ _
  · exact List.Perm.refl _
def scheduled (left : Nat) (s : List Wire) (e : Nat) : List (List Wire × Nat) :=
  (childrenFast left s e).map (fun z => (arrange left z.1,z.2))
def searchShared : Nat → Nat → List Wire → Nat → Bool
  | 0, _, _, _ => true
  | n+1, left, s, e => s.length == 1 ||
      (scheduled left s e).any (fun z => searchShared n (left-1) z.1 z.2)

lemma searchShared_eq (n left : Nat) (s : List Wire) (e : Nat) : searchShared n left s e = search n left s e := by
  induction n generalizing left s e with
  | zero => rfl
  | succ n ih =>
    simp only [searchShared,search,scheduled,List.any_map,childrenFast_eq,ih,Function.comp_def,
      search_perm _ _ (arrange_perm _ _)]


def mw0 := mk (prim[0]!)
def mw1 := mk (prim[1]!)
def mw2 := mk (prim[2]!)
def mw3 := mk (prim[3]!)
def mw4 := mk (prim[4]!)
def mw5 := mk (prim[5]!)
def mw6 := mk ((mw0.1 ^^^ allBits) &&& (mw1.1 ^^^ allBits))
def mw7 := mk ((mw0.1 ^^^ allBits) &&& (mw2.1 ^^^ allBits))
def mw8 := mk ((mw0.1 ^^^ allBits) &&& (mw3.1 ^^^ allBits))
def mw9 := mk ((mw0.1 ^^^ allBits) &&& (mw4.1 ^^^ allBits))
def mw10 := mk ((mw0.1 ^^^ allBits) &&& mw5.1)
def mw11 := mk ((mw0.1 ^^^ allBits) &&& (mw5.1 ^^^ allBits))
def mw12 := mk ((mw1.1 ^^^ allBits) &&& (mw3.1 ^^^ allBits))
def mw13 := mk ((mw1.1 ^^^ allBits) &&& (mw4.1 ^^^ allBits))
def mw14 := mk ((mw1.1 ^^^ allBits) &&& mw5.1)
def mw15 := mk ((mw1.1 ^^^ allBits) &&& (mw5.1 ^^^ allBits))
def mw16 := mk ((mw2.1 ^^^ allBits) &&& (mw3.1 ^^^ allBits))
def mw17 := mk ((mw2.1 ^^^ allBits) &&& (mw4.1 ^^^ allBits))
def mw18 := mk ((mw2.1 ^^^ allBits) &&& mw5.1)
def mw19 := mk ((mw2.1 ^^^ allBits) &&& (mw5.1 ^^^ allBits))
def mw20 := mk ((mw3.1 ^^^ allBits) &&& (mw4.1 ^^^ allBits))
def mw21 := mk ((mw3.1 ^^^ allBits) &&& mw5.1)
def mw22 := mk ((mw3.1 ^^^ allBits) &&& (mw5.1 ^^^ allBits))
def mw23 := mk ((mw4.1 ^^^ allBits) &&& mw5.1)
def mw24 := mk ((mw4.1 ^^^ allBits) &&& (mw5.1 ^^^ allBits))
def mw25 := mk (mw6.1 &&& (mw3.1 ^^^ allBits))
def mw26 := mk ((mw6.1 ^^^ allBits) &&& (mw3.1 ^^^ allBits))
def mw27 := mk (mw6.1 &&& (mw4.1 ^^^ allBits))
def mw28 := mk ((mw6.1 ^^^ allBits) &&& (mw4.1 ^^^ allBits))
def mw29 := mk (mw6.1 &&& mw5.1)
def mw30 := mk ((mw6.1 ^^^ allBits) &&& mw5.1)
def mw31 := mk (mw6.1 &&& (mw5.1 ^^^ allBits))
def mw32 := mk ((mw6.1 ^^^ allBits) &&& (mw5.1 ^^^ allBits))
def mw33 := mk (mw7.1 &&& (mw3.1 ^^^ allBits))
def mw34 := mk ((mw7.1 ^^^ allBits) &&& (mw3.1 ^^^ allBits))
def mw35 := mk (mw7.1 &&& (mw4.1 ^^^ allBits))
def mw36 := mk ((mw7.1 ^^^ allBits) &&& (mw4.1 ^^^ allBits))
def mw37 := mk (mw7.1 &&& mw5.1)
def mw38 := mk ((mw7.1 ^^^ allBits) &&& mw5.1)
def mw39 := mk (mw7.1 &&& (mw5.1 ^^^ allBits))
def mw40 := mk ((mw8.1 ^^^ allBits) &&& (mw1.1 ^^^ allBits))
def mw41 := mk ((mw8.1 ^^^ allBits) &&& (mw2.1 ^^^ allBits))
def mw42 := mk (mw8.1 &&& (mw4.1 ^^^ allBits))
def mw43 := mk ((mw8.1 ^^^ allBits) &&& (mw4.1 ^^^ allBits))
def mw44 := mk (mw8.1 &&& mw5.1)
def mw45 := mk ((mw8.1 ^^^ allBits) &&& mw5.1)
def mw46 := mk (mw8.1 &&& (mw5.1 ^^^ allBits))
def mw47 := mk ((mw8.1 ^^^ allBits) &&& (mw5.1 ^^^ allBits))
def mw48 := mk ((mw9.1 ^^^ allBits) &&& (mw1.1 ^^^ allBits))
def mw49 := mk ((mw9.1 ^^^ allBits) &&& (mw2.1 ^^^ allBits))
def mw50 := mk ((mw9.1 ^^^ allBits) &&& (mw3.1 ^^^ allBits))
def mw51 := mk (mw9.1 &&& mw5.1)
def mw52 := mk ((mw9.1 ^^^ allBits) &&& mw5.1)
def mw53 := mk (mw9.1 &&& (mw5.1 ^^^ allBits))
def mw54 := mk ((mw9.1 ^^^ allBits) &&& (mw5.1 ^^^ allBits))
def mw55 := mk ((mw10.1 ^^^ allBits) &&& (mw1.1 ^^^ allBits))
def mw56 := mk ((mw10.1 ^^^ allBits) &&& (mw2.1 ^^^ allBits))
def mw57 := mk ((mw10.1 ^^^ allBits) &&& (mw3.1 ^^^ allBits))
def mw58 := mk ((mw10.1 ^^^ allBits) &&& (mw4.1 ^^^ allBits))
def mw59 := mk ((mw11.1 ^^^ allBits) &&& (mw1.1 ^^^ allBits))
def mw60 := mk ((mw11.1 ^^^ allBits) &&& (mw2.1 ^^^ allBits))
def mw61 := mk ((mw11.1 ^^^ allBits) &&& (mw3.1 ^^^ allBits))
def mw62 := mk ((mw11.1 ^^^ allBits) &&& (mw4.1 ^^^ allBits))
def mw63 := mk ((mw12.1 ^^^ allBits) &&& (mw0.1 ^^^ allBits))
def mw64 := mk (mw12.1 &&& (mw4.1 ^^^ allBits))
def mw65 := mk ((mw12.1 ^^^ allBits) &&& (mw4.1 ^^^ allBits))
def mw66 := mk (mw12.1 &&& mw5.1)
def mw67 := mk ((mw12.1 ^^^ allBits) &&& mw5.1)
def mw68 := mk (mw12.1 &&& (mw5.1 ^^^ allBits))
def mw69 := mk ((mw13.1 ^^^ allBits) &&& (mw0.1 ^^^ allBits))
def mw70 := mk ((mw13.1 ^^^ allBits) &&& (mw3.1 ^^^ allBits))
def mw71 := mk (mw13.1 &&& mw5.1)
def mw72 := mk ((mw13.1 ^^^ allBits) &&& mw5.1)
def mw73 := mk (mw13.1 &&& (mw5.1 ^^^ allBits))
def mw74 := mk ((mw13.1 ^^^ allBits) &&& (mw5.1 ^^^ allBits))
def mw75 := mk ((mw14.1 ^^^ allBits) &&& (mw0.1 ^^^ allBits))
def mw76 := mk ((mw14.1 ^^^ allBits) &&& (mw3.1 ^^^ allBits))
def mw77 := mk ((mw14.1 ^^^ allBits) &&& (mw4.1 ^^^ allBits))
def mw78 := mk ((mw15.1 ^^^ allBits) &&& (mw0.1 ^^^ allBits))
def mw79 := mk ((mw15.1 ^^^ allBits) &&& (mw2.1 ^^^ allBits))
def mw80 := mk ((mw15.1 ^^^ allBits) &&& (mw3.1 ^^^ allBits))
def mw81 := mk ((mw15.1 ^^^ allBits) &&& (mw4.1 ^^^ allBits))
def mw82 := mk (mw16.1 &&& (mw4.1 ^^^ allBits))
def mw83 := mk ((mw16.1 ^^^ allBits) &&& (mw4.1 ^^^ allBits))
def mw84 := mk (mw16.1 &&& (mw5.1 ^^^ allBits))
def mw85 := mk ((mw17.1 ^^^ allBits) &&& (mw3.1 ^^^ allBits))
def mw86 := mk (mw17.1 &&& mw5.1)
def mw87 := mk ((mw17.1 ^^^ allBits) &&& mw5.1)
def mw88 := mk (mw17.1 &&& (mw5.1 ^^^ allBits))
def mw89 := mk ((mw17.1 ^^^ allBits) &&& (mw5.1 ^^^ allBits))
def mw90 := mk ((mw18.1 ^^^ allBits) &&& (mw0.1 ^^^ allBits))
def mw91 := mk ((mw18.1 ^^^ allBits) &&& (mw3.1 ^^^ allBits))
def mw92 := mk ((mw18.1 ^^^ allBits) &&& (mw4.1 ^^^ allBits))
def mw93 := mk ((mw19.1 ^^^ allBits) &&& (mw0.1 ^^^ allBits))
def mw94 := mk ((mw19.1 ^^^ allBits) &&& (mw1.1 ^^^ allBits))
def mw95 := mk ((mw19.1 ^^^ allBits) &&& (mw3.1 ^^^ allBits))
def mw96 := mk ((mw19.1 ^^^ allBits) &&& (mw4.1 ^^^ allBits))
def mw97 := mk ((mw20.1 ^^^ allBits) &&& (mw0.1 ^^^ allBits))
def mw98 := mk ((mw20.1 ^^^ allBits) &&& (mw1.1 ^^^ allBits))
def mw99 := mk ((mw20.1 ^^^ allBits) &&& (mw2.1 ^^^ allBits))
def mw100 := mk (mw20.1 &&& mw5.1)
def mw101 := mk ((mw20.1 ^^^ allBits) &&& mw5.1)
def mw102 := mk (mw20.1 &&& (mw5.1 ^^^ allBits))
def mw103 := mk ((mw20.1 ^^^ allBits) &&& (mw5.1 ^^^ allBits))
def mw104 := mk ((mw21.1 ^^^ allBits) &&& (mw0.1 ^^^ allBits))
def mw105 := mk ((mw21.1 ^^^ allBits) &&& (mw4.1 ^^^ allBits))
def mw106 := mk ((mw22.1 ^^^ allBits) &&& (mw0.1 ^^^ allBits))
def mw107 := mk ((mw22.1 ^^^ allBits) &&& (mw1.1 ^^^ allBits))
def mw108 := mk ((mw22.1 ^^^ allBits) &&& (mw2.1 ^^^ allBits))
def mw109 := mk ((mw22.1 ^^^ allBits) &&& (mw4.1 ^^^ allBits))
def mw110 := mk ((mw23.1 ^^^ allBits) &&& (mw0.1 ^^^ allBits))
def mw111 := mk ((mw23.1 ^^^ allBits) &&& (mw1.1 ^^^ allBits))
def mw112 := mk ((mw23.1 ^^^ allBits) &&& (mw2.1 ^^^ allBits))
def mw113 := mk ((mw23.1 ^^^ allBits) &&& (mw3.1 ^^^ allBits))
def mw114 := mk ((mw24.1 ^^^ allBits) &&& (mw0.1 ^^^ allBits))
def mw115 := mk ((mw24.1 ^^^ allBits) &&& (mw1.1 ^^^ allBits))
def mw116 := mk ((mw24.1 ^^^ allBits) &&& (mw2.1 ^^^ allBits))
def mw117 := mk ((mw24.1 ^^^ allBits) &&& (mw3.1 ^^^ allBits))
def mw118 := mk (mw25.1 &&& (mw4.1 ^^^ allBits))
def mw119 := mk ((mw25.1 ^^^ allBits) &&& (mw4.1 ^^^ allBits))
def mw120 := mk (mw25.1 &&& mw5.1)
def mw121 := mk ((mw25.1 ^^^ allBits) &&& mw5.1)
def mw122 := mk (mw25.1 &&& (mw5.1 ^^^ allBits))
def mw123 := mk ((mw25.1 ^^^ allBits) &&& (mw5.1 ^^^ allBits))
def mw124 := mk (mw26.1 &&& (mw4.1 ^^^ allBits))
def mw125 := mk ((mw26.1 ^^^ allBits) &&& (mw4.1 ^^^ allBits))
def mw126 := mk (mw26.1 &&& (mw5.1 ^^^ allBits))
def mw127 := mk ((mw26.1 ^^^ allBits) &&& (mw5.1 ^^^ allBits))
def mw128 := mk ((mw27.1 ^^^ allBits) &&& (mw3.1 ^^^ allBits))
def mw129 := mk (mw27.1 &&& mw5.1)
def mw130 := mk (mw27.1 &&& (mw5.1 ^^^ allBits))
def mw131 := mk ((mw28.1 ^^^ allBits) &&& (mw3.1 ^^^ allBits))
def mw132 := mk (mw28.1 &&& (mw5.1 ^^^ allBits))
def mw133 := mk ((mw28.1 ^^^ allBits) &&& (mw5.1 ^^^ allBits))
def mw134 := mk ((mw29.1 ^^^ allBits) &&& (mw3.1 ^^^ allBits))
def mw135 := mk ((mw29.1 ^^^ allBits) &&& (mw4.1 ^^^ allBits))
def mw136 := mk ((mw30.1 ^^^ allBits) &&& (mw2.1 ^^^ allBits))
def mw137 := mk ((mw30.1 ^^^ allBits) &&& mw3.1)
def mw138 := mk ((mw30.1 ^^^ allBits) &&& (mw3.1 ^^^ allBits))
def mw139 := mk ((mw30.1 ^^^ allBits) &&& mw4.1)
def mw140 := mk ((mw30.1 ^^^ allBits) &&& (mw4.1 ^^^ allBits))
def mw141 := mk ((mw31.1 ^^^ allBits) &&& (mw2.1 ^^^ allBits))
def mw142 := mk ((mw31.1 ^^^ allBits) &&& (mw3.1 ^^^ allBits))
def mw143 := mk ((mw31.1 ^^^ allBits) &&& (mw4.1 ^^^ allBits))
def mw144 := mk ((mw20.1 ^^^ allBits) &&& mw6.1)
def mw145 := mk ((mw20.1 ^^^ allBits) &&& (mw6.1 ^^^ allBits))
def mw146 := mk ((mw22.1 ^^^ allBits) &&& (mw6.1 ^^^ allBits))
def mw147 := mk ((mw24.1 ^^^ allBits) &&& (mw6.1 ^^^ allBits))
def mw148 := mk ((mw40.1 ^^^ allBits) &&& (mw2.1 ^^^ allBits))
def mw149 := mk (mw40.1 &&& (mw4.1 ^^^ allBits))
def mw150 := mk ((mw40.1 ^^^ allBits) &&& (mw4.1 ^^^ allBits))
def mw151 := mk (mw40.1 &&& mw5.1)
def mw152 := mk ((mw40.1 ^^^ allBits) &&& mw5.1)
def mw153 := mk (mw40.1 &&& (mw5.1 ^^^ allBits))
def mw154 := mk ((mw40.1 ^^^ allBits) &&& (mw5.1 ^^^ allBits))
def mw155 := mk (mw33.1 &&& (mw4.1 ^^^ allBits))
def mw156 := mk ((mw33.1 ^^^ allBits) &&& (mw4.1 ^^^ allBits))
def mw157 := mk (mw33.1 &&& mw5.1)
def mw158 := mk ((mw33.1 ^^^ allBits) &&& mw5.1)
def mw159 := mk (mw33.1 &&& (mw5.1 ^^^ allBits))
def mw160 := mk ((mw33.1 ^^^ allBits) &&& (mw5.1 ^^^ allBits))
def mw161 := mk ((mw41.1 ^^^ allBits) &&& (mw1.1 ^^^ allBits))
def mw162 := mk (mw41.1 &&& (mw4.1 ^^^ allBits))
def mw163 := mk ((mw41.1 ^^^ allBits) &&& (mw4.1 ^^^ allBits))
def mw164 := mk (mw41.1 &&& mw5.1)
def mw165 := mk ((mw41.1 ^^^ allBits) &&& mw5.1)
def mw166 := mk (mw41.1 &&& (mw5.1 ^^^ allBits))
def mw167 := mk ((mw41.1 ^^^ allBits) &&& (mw5.1 ^^^ allBits))
def mw168 := mk ((mw42.1 ^^^ allBits) &&& (mw1.1 ^^^ allBits))
def mw169 := mk ((mw42.1 ^^^ allBits) &&& (mw2.1 ^^^ allBits))
def mw170 := mk (mw42.1 &&& mw5.1)
def mw171 := mk ((mw42.1 ^^^ allBits) &&& mw5.1)
def mw172 := mk (mw42.1 &&& (mw5.1 ^^^ allBits))
def mw173 := mk ((mw42.1 ^^^ allBits) &&& (mw5.1 ^^^ allBits))
def mw174 := mk ((mw43.1 ^^^ allBits) &&& (mw1.1 ^^^ allBits))
def mw175 := mk ((mw43.1 ^^^ allBits) &&& (mw2.1 ^^^ allBits))
def mw176 := mk (mw43.1 &&& mw5.1)
def mw177 := mk ((mw43.1 ^^^ allBits) &&& mw5.1)
def mw178 := mk (mw43.1 &&& (mw5.1 ^^^ allBits))
def mw179 := mk ((mw43.1 ^^^ allBits) &&& (mw5.1 ^^^ allBits))
def mw180 := mk ((mw44.1 ^^^ allBits) &&& (mw1.1 ^^^ allBits))
def mw181 := mk ((mw44.1 ^^^ allBits) &&& (mw2.1 ^^^ allBits))
def mw182 := mk ((mw44.1 ^^^ allBits) &&& (mw4.1 ^^^ allBits))
def mw183 := mk ((mw45.1 ^^^ allBits) &&& mw1.1)
def mw184 := mk ((mw45.1 ^^^ allBits) &&& (mw1.1 ^^^ allBits))
def mw185 := mk ((mw45.1 ^^^ allBits) &&& mw2.1)
def mw186 := mk ((mw45.1 ^^^ allBits) &&& (mw2.1 ^^^ allBits))
def mw187 := mk ((mw45.1 ^^^ allBits) &&& mw4.1)
def mw188 := mk ((mw45.1 ^^^ allBits) &&& (mw4.1 ^^^ allBits))
def mw189 := mk ((mw46.1 ^^^ allBits) &&& (mw1.1 ^^^ allBits))
def mw190 := mk ((mw46.1 ^^^ allBits) &&& (mw2.1 ^^^ allBits))
def mw191 := mk ((mw46.1 ^^^ allBits) &&& mw4.1)
def mw192 := mk ((mw46.1 ^^^ allBits) &&& (mw4.1 ^^^ allBits))
def mw193 := mk ((mw47.1 ^^^ allBits) &&& (mw1.1 ^^^ allBits))
def mw194 := mk ((mw47.1 ^^^ allBits) &&& (mw2.1 ^^^ allBits))
def mw195 := mk ((mw47.1 ^^^ allBits) &&& (mw4.1 ^^^ allBits))
def mw196 := mk ((mw13.1 ^^^ allBits) &&& mw8.1)
def mw197 := mk ((mw13.1 ^^^ allBits) &&& (mw8.1 ^^^ allBits))
def mw198 := mk ((mw14.1 ^^^ allBits) &&& mw8.1)
def mw199 := mk ((mw14.1 ^^^ allBits) &&& (mw8.1 ^^^ allBits))
def mw200 := mk ((mw15.1 ^^^ allBits) &&& mw8.1)
def mw201 := mk ((mw15.1 ^^^ allBits) &&& (mw8.1 ^^^ allBits))
def mw202 := mk ((mw17.1 ^^^ allBits) &&& mw8.1)
def mw203 := mk ((mw17.1 ^^^ allBits) &&& (mw8.1 ^^^ allBits))
def mw204 := mk ((mw18.1 ^^^ allBits) &&& mw8.1)
def mw205 := mk ((mw18.1 ^^^ allBits) &&& (mw8.1 ^^^ allBits))
def mw206 := mk ((mw19.1 ^^^ allBits) &&& mw8.1)
def mw207 := mk ((mw19.1 ^^^ allBits) &&& (mw8.1 ^^^ allBits))
def mw208 := mk ((mw23.1 ^^^ allBits) &&& mw8.1)
def mw209 := mk ((mw23.1 ^^^ allBits) &&& (mw8.1 ^^^ allBits))
def mw210 := mk ((mw24.1 ^^^ allBits) &&& mw8.1)
def mw211 := mk ((mw24.1 ^^^ allBits) &&& (mw8.1 ^^^ allBits))
def mw212 := mk ((mw55.1 ^^^ allBits) &&& (mw2.1 ^^^ allBits))
def mw213 := mk ((mw55.1 ^^^ allBits) &&& (mw3.1 ^^^ allBits))
def mw214 := mk ((mw55.1 ^^^ allBits) &&& (mw4.1 ^^^ allBits))
def mw215 := mk ((mw37.1 ^^^ allBits) &&& (mw3.1 ^^^ allBits))
def mw216 := mk ((mw37.1 ^^^ allBits) &&& (mw4.1 ^^^ allBits))
def mw217 := mk ((mw56.1 ^^^ allBits) &&& (mw1.1 ^^^ allBits))
def mw218 := mk ((mw56.1 ^^^ allBits) &&& (mw3.1 ^^^ allBits))
def mw219 := mk ((mw56.1 ^^^ allBits) &&& (mw4.1 ^^^ allBits))
def mw220 := mk (mw57.1 &&& (mw4.1 ^^^ allBits))
def mw221 := mk ((mw57.1 ^^^ allBits) &&& (mw4.1 ^^^ allBits))
def mw222 := mk ((mw51.1 ^^^ allBits) &&& (mw3.1 ^^^ allBits))
def mw223 := mk ((mw58.1 ^^^ allBits) &&& (mw3.1 ^^^ allBits))
def mw224 := mk ((mw20.1 ^^^ allBits) &&& mw10.1)
def mw225 := mk ((mw20.1 ^^^ allBits) &&& (mw10.1 ^^^ allBits))
def mw226 := mk (mw59.1 &&& (mw3.1 ^^^ allBits))
def mw227 := mk ((mw59.1 ^^^ allBits) &&& (mw3.1 ^^^ allBits))
def mw228 := mk (mw59.1 &&& (mw4.1 ^^^ allBits))
def mw229 := mk ((mw59.1 ^^^ allBits) &&& (mw4.1 ^^^ allBits))
def mw230 := mk ((mw39.1 ^^^ allBits) &&& (mw1.1 ^^^ allBits))
def mw231 := mk ((mw39.1 ^^^ allBits) &&& (mw3.1 ^^^ allBits))
def mw232 := mk (mw39.1 &&& (mw4.1 ^^^ allBits))
def mw233 := mk ((mw39.1 ^^^ allBits) &&& (mw4.1 ^^^ allBits))
def mw234 := mk (mw60.1 &&& (mw3.1 ^^^ allBits))
def mw235 := mk ((mw60.1 ^^^ allBits) &&& (mw3.1 ^^^ allBits))
def mw236 := mk (mw60.1 &&& (mw4.1 ^^^ allBits))
def mw237 := mk ((mw60.1 ^^^ allBits) &&& (mw4.1 ^^^ allBits))
def mw238 := mk ((mw61.1 ^^^ allBits) &&& (mw1.1 ^^^ allBits))
def mw239 := mk ((mw61.1 ^^^ allBits) &&& (mw2.1 ^^^ allBits))
def mw240 := mk (mw61.1 &&& (mw4.1 ^^^ allBits))
def mw241 := mk ((mw61.1 ^^^ allBits) &&& (mw4.1 ^^^ allBits))
def mw242 := mk ((mw53.1 ^^^ allBits) &&& (mw1.1 ^^^ allBits))
def mw243 := mk ((mw53.1 ^^^ allBits) &&& (mw2.1 ^^^ allBits))
def mw244 := mk ((mw53.1 ^^^ allBits) &&& mw3.1)
def mw245 := mk ((mw53.1 ^^^ allBits) &&& (mw3.1 ^^^ allBits))
def mw246 := mk ((mw62.1 ^^^ allBits) &&& (mw1.1 ^^^ allBits))
def mw247 := mk ((mw62.1 ^^^ allBits) &&& (mw2.1 ^^^ allBits))
def mw248 := mk ((mw62.1 ^^^ allBits) &&& (mw3.1 ^^^ allBits))
def mw249 := mk ((mw12.1 ^^^ allBits) &&& mw11.1)
def mw250 := mk ((mw12.1 ^^^ allBits) &&& (mw11.1 ^^^ allBits))
def mw251 := mk ((mw13.1 ^^^ allBits) &&& mw11.1)
def mw252 := mk ((mw13.1 ^^^ allBits) &&& (mw11.1 ^^^ allBits))
def mw253 := mk ((mw16.1 ^^^ allBits) &&& mw11.1)
def mw254 := mk ((mw16.1 ^^^ allBits) &&& (mw11.1 ^^^ allBits))
def mw255 := mk ((mw17.1 ^^^ allBits) &&& mw11.1)
def mw256 := mk ((mw17.1 ^^^ allBits) &&& (mw11.1 ^^^ allBits))
def mw257 := mk ((mw20.1 ^^^ allBits) &&& mw11.1)
def mw258 := mk ((mw20.1 ^^^ allBits) &&& (mw11.1 ^^^ allBits))
def mw259 := mk ((mw75.1 ^^^ allBits) &&& (mw3.1 ^^^ allBits))
def mw260 := mk (mw75.1 &&& (mw4.1 ^^^ allBits))
def mw261 := mk ((mw75.1 ^^^ allBits) &&& (mw4.1 ^^^ allBits))
def mw262 := mk ((mw66.1 ^^^ allBits) &&& (mw0.1 ^^^ allBits))
def mw263 := mk (mw66.1 &&& (mw4.1 ^^^ allBits))
def mw264 := mk ((mw66.1 ^^^ allBits) &&& (mw4.1 ^^^ allBits))
def mw265 := mk ((mw76.1 ^^^ allBits) &&& (mw0.1 ^^^ allBits))
def mw266 := mk (mw76.1 &&& (mw4.1 ^^^ allBits))
def mw267 := mk ((mw76.1 ^^^ allBits) &&& (mw4.1 ^^^ allBits))
def mw268 := mk ((mw71.1 ^^^ allBits) &&& (mw0.1 ^^^ allBits))
def mw269 := mk ((mw71.1 ^^^ allBits) &&& (mw3.1 ^^^ allBits))
def mw270 := mk ((mw77.1 ^^^ allBits) &&& (mw0.1 ^^^ allBits))
def mw271 := mk ((mw77.1 ^^^ allBits) &&& (mw3.1 ^^^ allBits))
def mw272 := mk ((mw9.1 ^^^ allBits) &&& mw14.1)
def mw273 := mk ((mw9.1 ^^^ allBits) &&& (mw14.1 ^^^ allBits))
def mw274 := mk ((mw20.1 ^^^ allBits) &&& mw14.1)
def mw275 := mk ((mw20.1 ^^^ allBits) &&& (mw14.1 ^^^ allBits))
def mw276 := mk ((mw78.1 ^^^ allBits) &&& (mw3.1 ^^^ allBits))
def mw277 := mk (mw78.1 &&& (mw4.1 ^^^ allBits))
def mw278 := mk ((mw78.1 ^^^ allBits) &&& (mw4.1 ^^^ allBits))
def mw279 := mk ((mw68.1 ^^^ allBits) &&& (mw0.1 ^^^ allBits))
def mw280 := mk ((mw68.1 ^^^ allBits) &&& (mw2.1 ^^^ allBits))
def mw281 := mk (mw68.1 &&& (mw4.1 ^^^ allBits))
def mw282 := mk ((mw68.1 ^^^ allBits) &&& (mw4.1 ^^^ allBits))
def mw283 := mk ((mw80.1 ^^^ allBits) &&& (mw0.1 ^^^ allBits))
def mw284 := mk (mw80.1 &&& (mw4.1 ^^^ allBits))
def mw285 := mk ((mw80.1 ^^^ allBits) &&& (mw4.1 ^^^ allBits))
def mw286 := mk ((mw73.1 ^^^ allBits) &&& (mw0.1 ^^^ allBits))
def mw287 := mk ((mw73.1 ^^^ allBits) &&& (mw2.1 ^^^ allBits))
def mw288 := mk ((mw73.1 ^^^ allBits) &&& (mw3.1 ^^^ allBits))
def mw289 := mk ((mw81.1 ^^^ allBits) &&& (mw0.1 ^^^ allBits))
def mw290 := mk ((mw81.1 ^^^ allBits) &&& (mw3.1 ^^^ allBits))
def mw291 := mk ((mw9.1 ^^^ allBits) &&& mw15.1)
def mw292 := mk ((mw9.1 ^^^ allBits) &&& (mw15.1 ^^^ allBits))
def mw293 := mk ((mw20.1 ^^^ allBits) &&& mw15.1)
def mw294 := mk ((mw20.1 ^^^ allBits) &&& (mw15.1 ^^^ allBits))
def expandCredit (ds : List Nat) : Nat := ds.foldr (fun d r => d + (r <<< 64)) 0
def me0 := expandCredit [1,1,1,1,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,0,0,0,0]
def me1 := expandCredit [1,1,0,0,1,1,0,0,0,0,0,0,1,1,1,1,1,1,1,0,0,0,1,1,1,0]
def me2 := expandCredit [1,1,0,0,0,0,1,1,0,0,0,0,1,1,1,1,0,0,0,1,0,0,1,0,0,1]
def me3 := expandCredit [1,1,0,0,0,0,0,0,1,1,0,0,1,1,1,1,0,0,0,0,1,0,0,1,0,1]
def me4 := expandCredit [1,1,0,0,0,0,0,0,0,0,1,1,1,1,1,1,0,0,0,0,0,1,0,0,1,0]
def me5 := expandCredit [0,0,1,1,0,0,1,1,0,0,0,0,1,0,1,0,1,1,1,1,1,1,1,0,0,1]
def me6 := expandCredit [0,0,1,1,0,0,0,0,1,1,0,0,1,0,0,1,1,1,1,1,1,1,0,1,0,1]
def me7 := expandCredit [0,0,1,1,0,0,0,0,0,0,1,1,1,0,0,0,1,1,1,1,1,1,0,0,1,0]
def me8 := expandCredit [0,0,0,0,1,1,1,1,0,0,0,0,0,1,1,0,1,1,1,1,0,0,1,1,1,1]
def me9 := expandCredit [0,0,0,0,1,1,0,0,1,1,0,0,0,1,0,1,1,1,1,0,1,0,1,1,1,1]
def me10 := expandCredit [0,0,0,0,1,1,0,0,0,0,1,1,0,1,0,0,1,1,1,0,0,1,1,1,1,0]
def me11 := expandCredit [0,0,0,0,0,0,1,1,1,1,0,0,0,0,1,1,0,0,0,1,1,0,1,1,0,1]
def me12 := expandCredit [0,0,0,0,0,0,1,1,0,0,1,1,0,0,1,0,0,0,0,1,0,1,1,0,1,1]
def me13 := expandCredit [0,0,0,0,0,0,0,0,1,1,1,1,0,0,0,1,0,0,0,0,1,1,0,1,1,1]
def me14 := expandCredit [1,2,1,2,0,0,1,1,0,0,0,0,2,1,2,1,1,1,2,2,1,2,1,0,0,1]
def me15 := expandCredit [1,2,1,2,0,0,0,0,1,1,0,0,2,1,1,2,1,1,2,1,2,2,0,1,0,1]
def me16 := expandCredit [1,2,1,2,0,0,0,0,0,0,1,1,2,1,1,1,1,1,2,1,1,2,0,0,1,0]
def me17 := expandCredit [2,2,1,1,0,0,0,0,0,0,1,1,2,2,2,2,1,1,1,1,1,2,0,0,1,0]
def me18 := expandCredit [1,1,2,2,0,0,1,1,0,0,0,0,2,1,2,1,2,2,2,2,2,2,1,0,0,1]
def me19 := expandCredit [1,1,2,2,0,0,0,0,1,1,0,0,2,1,1,2,2,2,2,2,2,2,0,1,0,1]
def me20 := expandCredit [1,1,2,2,0,0,0,0,0,0,1,1,2,1,1,1,2,2,2,2,2,2,0,0,1,0]
def me21 := expandCredit [1,1,1,1,0,0,1,1,1,1,0,0,1,1,2,2,1,1,1,2,2,1,1,1,0,1]
def me22 := expandCredit [1,1,1,1,0,0,1,1,0,0,1,1,1,1,2,1,1,1,1,2,1,2,1,0,1,1]
def me23 := expandCredit [1,1,1,1,0,0,0,0,1,1,1,1,1,1,1,2,1,1,1,1,2,2,0,1,1,1]
def me24 := expandCredit [1,2,1,1,0,0,1,2,0,0,0,0,2,1,2,1,1,1,1,2,1,1,1,0,0,1]
def me25 := expandCredit [1,2,0,0,1,1,1,2,0,0,0,0,1,2,2,1,1,1,1,1,0,0,2,1,1,1]
def me26 := expandCredit [1,2,0,0,0,0,1,2,1,1,0,0,1,1,2,2,0,0,0,1,1,0,1,1,0,2]
def me27 := expandCredit [1,2,0,0,0,0,1,2,0,0,1,1,1,1,2,1,0,0,0,1,0,1,1,0,1,1]
def me28 := expandCredit [2,2,0,0,0,0,1,1,1,1,0,0,2,2,2,2,0,0,0,1,1,0,1,1,0,2]
def me29 := expandCredit [2,2,0,0,0,0,1,1,0,0,1,1,2,2,2,2,0,0,0,1,0,1,1,0,1,1]
def me30 := expandCredit [1,1,0,0,0,0,2,2,1,1,0,0,1,1,2,2,0,0,0,2,1,0,2,1,0,2]
def me31 := expandCredit [1,1,0,0,0,0,2,2,0,0,1,1,1,1,2,1,0,0,0,2,0,1,2,0,1,2]
def me32 := expandCredit [1,1,1,1,0,0,1,1,1,1,0,0,2,1,1,2,1,1,1,2,1,1,1,1,0,2]
def me33 := expandCredit [1,1,1,1,0,0,1,1,0,0,1,1,2,1,1,1,1,1,1,2,1,1,1,0,1,1]
def me34 := expandCredit [1,1,0,0,1,1,1,1,1,1,0,0,1,2,1,2,1,1,1,1,1,0,2,1,1,2]
def me35 := expandCredit [1,1,0,0,1,1,1,1,0,0,1,1,1,2,1,1,1,1,1,1,0,1,2,1,1,1]
def me36 := expandCredit [1,1,0,0,0,0,1,1,1,1,1,1,1,1,1,2,0,0,0,1,1,1,1,1,1,2]
def me37 := expandCredit [2,2,0,0,0,0,0,0,0,0,2,2,2,2,2,2,0,0,0,0,0,2,0,0,2,0]
def me38 := expandCredit [1,2,1,1,0,0,0,0,0,0,2,1,2,1,1,1,1,1,1,1,1,2,0,0,2,0]
def me39 := expandCredit [1,2,0,0,1,1,0,0,0,0,2,1,1,2,1,1,1,1,1,0,0,2,1,1,2,0]
def me40 := expandCredit [1,2,0,0,0,0,1,1,0,0,2,1,1,1,2,1,0,0,0,1,0,2,1,0,2,1]
def me41 := expandCredit [1,2,0,0,0,0,0,0,1,1,2,1,1,1,1,2,0,0,0,0,1,2,0,1,2,1]
def me42 := expandCredit [1,1,0,0,0,0,1,1,0,0,2,2,1,1,2,1,0,0,0,1,0,2,1,0,2,1]
def me43 := expandCredit [1,1,0,0,0,0,0,0,1,1,2,2,1,1,1,2,0,0,0,0,1,2,0,1,2,1]
def me44 := expandCredit [1,1,0,0,0,0,1,1,1,1,1,1,1,1,2,2,0,0,0,1,1,1,1,1,1,1]
def me45 := expandCredit [1,2,1,1,0,0,0,0,0,0,1,2,2,1,1,1,1,1,1,1,1,2,0,0,1,0]
def me46 := expandCredit [1,2,0,0,1,1,0,0,0,0,1,2,1,2,1,1,1,1,1,0,0,1,1,1,2,0]
def me47 := expandCredit [1,2,0,0,0,0,1,1,0,0,1,2,1,1,2,1,0,0,0,1,0,1,1,0,1,1]
def me48 := expandCredit [1,2,0,0,0,0,0,0,1,1,1,2,1,1,1,2,0,0,0,0,1,1,0,1,1,1]
def me49 := expandCredit [2,2,0,0,1,1,0,0,0,0,1,1,2,2,2,2,1,1,1,0,0,1,1,1,2,0]
def me50 := expandCredit [2,2,0,0,0,0,0,0,1,1,1,1,2,2,2,2,0,0,0,0,1,1,0,1,1,1]
def me51 := expandCredit [1,1,1,1,0,0,0,0,0,0,2,2,2,1,1,1,1,1,1,1,1,2,0,0,2,0]
def me52 := expandCredit [1,1,0,0,1,1,0,0,0,0,2,2,1,2,1,1,1,1,1,0,0,2,1,1,2,0]
def me53 := expandCredit [1,1,1,1,0,0,1,1,0,0,1,1,2,1,2,1,1,1,1,1,1,2,1,0,1,1]
def me54 := expandCredit [1,1,1,1,0,0,0,0,1,1,1,1,2,1,1,2,1,1,1,1,1,2,0,1,1,1]
def me55 := expandCredit [1,1,0,0,1,1,1,1,0,0,1,1,1,2,2,1,1,1,1,1,0,1,1,1,2,1]
def me56 := expandCredit [1,1,0,0,1,1,0,0,1,1,1,1,1,2,1,2,1,1,1,0,1,1,1,1,2,1]
def me57 := expandCredit [0,0,2,2,0,0,0,0,0,0,2,2,2,0,0,0,2,2,2,2,2,2,0,0,2,0]
def me58 := expandCredit [1,1,1,2,0,0,0,0,0,0,2,1,2,1,1,1,1,1,2,1,1,2,0,0,2,0]
def me59 := expandCredit [0,0,1,2,0,0,1,1,0,0,2,1,1,0,1,0,1,1,2,2,1,2,1,0,2,1]
def me60 := expandCredit [0,0,1,2,0,0,0,0,1,1,2,1,1,0,0,1,1,1,2,1,2,2,0,1,2,1]
def me61 := expandCredit [0,0,1,1,0,0,1,1,0,0,2,2,1,0,1,0,1,1,1,2,1,2,1,0,2,1]
def me62 := expandCredit [0,0,1,1,0,0,0,0,1,1,2,2,1,0,0,1,1,1,1,1,2,2,0,1,2,1]
def me63 := expandCredit [1,1,1,1,0,0,0,0,1,1,1,1,2,1,1,1,1,1,1,1,2,1,0,1,1,1]
def me64 := expandCredit [0,0,1,1,0,0,1,1,1,1,1,1,1,0,1,1,1,1,1,2,2,1,1,1,1,1]
def me65 := expandCredit [1,1,1,2,0,0,0,0,0,0,1,2,2,1,1,1,1,1,2,1,1,2,0,0,1,0]
def me66 := expandCredit [0,0,1,2,1,1,0,0,0,0,1,2,1,1,0,0,2,2,2,1,1,2,1,1,2,0]
def me67 := expandCredit [0,0,1,2,0,0,1,1,0,0,1,2,1,0,1,0,1,1,2,2,1,2,1,0,1,1]
def me68 := expandCredit [0,0,1,2,0,0,0,0,1,1,1,2,1,0,0,1,1,1,2,1,2,2,0,1,1,1]
def me69 := expandCredit [0,0,2,2,0,0,1,1,0,0,1,1,2,0,1,0,2,2,2,2,2,2,1,0,1,1]
def me70 := expandCredit [0,0,2,2,0,0,0,0,1,1,1,1,2,0,0,1,2,2,2,2,2,2,0,1,1,1]
def me71 := expandCredit [1,3,1,3,0,0,1,2,1,1,0,0,2,1,2,2,1,1,3,2,2,3,1,1,0,2]
def me72 := expandCredit [1,2,1,2,0,0,1,2,1,1,0,0,3,1,2,2,1,1,2,2,2,2,1,1,0,2]
def me73 := expandCredit [1,2,1,2,0,0,1,2,0,0,1,1,3,1,2,1,1,1,2,2,1,3,1,0,1,1]
def me74 := expandCredit [2,3,1,2,0,0,1,1,0,0,1,1,3,2,3,2,1,1,2,2,1,3,1,0,1,1]
def me75 := expandCredit [1,2,2,3,0,0,1,1,1,1,0,0,3,1,2,2,2,2,3,3,2,3,1,1,0,2]
def me76 := expandCredit [1,2,2,3,0,0,1,1,0,0,1,1,3,1,2,1,2,2,3,3,2,3,1,0,1,1]
def me77 := expandCredit [1,2,1,2,0,0,1,1,1,1,1,1,2,1,2,2,1,1,2,2,2,3,1,1,1,2]
def me78 := expandCredit [1,3,1,3,0,0,1,1,1,2,0,0,2,1,2,2,1,1,3,2,2,3,1,1,0,2]
def me79 := expandCredit [1,2,1,2,0,0,1,1,1,2,0,0,3,1,2,2,1,1,2,2,2,2,1,1,0,2]
def me80 := expandCredit [1,2,1,2,0,0,0,0,1,2,1,1,3,1,1,2,1,1,2,1,2,3,0,1,1,1]
def me81 := expandCredit [2,3,1,2,0,0,0,0,1,1,1,1,3,2,2,3,1,1,2,1,2,3,0,1,1,1]
def me82 := expandCredit [1,2,2,3,0,0,1,1,1,1,0,0,3,1,2,2,2,2,3,2,3,3,1,1,0,2]
def me83 := expandCredit [1,2,2,3,0,0,0,0,1,1,1,1,3,1,1,2,2,2,3,2,3,3,0,1,1,1]
def me84 := expandCredit [1,3,1,3,0,0,1,1,0,0,2,1,2,1,2,1,1,1,3,2,1,3,1,0,2,1]
def me85 := expandCredit [1,3,1,3,0,0,0,0,1,1,2,1,2,1,1,2,1,1,3,1,2,3,0,1,2,1]
def me86 := expandCredit [1,2,1,2,0,0,1,1,1,1,1,1,2,1,2,2,1,1,2,2,2,2,1,1,1,1]
def me87 := expandCredit [1,2,1,2,1,1,0,0,0,0,2,1,3,2,1,1,2,2,3,1,1,3,1,1,2,0]
def me88 := expandCredit [1,2,1,2,0,0,1,1,0,0,2,1,3,1,2,1,1,1,2,2,1,3,1,0,2,1]
def me89 := expandCredit [1,2,1,2,0,0,0,0,1,1,2,1,3,1,1,2,1,1,2,1,2,3,0,1,2,1]
def me90 := expandCredit [2,3,1,2,0,0,0,0,0,0,2,2,3,2,2,2,1,1,2,1,1,3,0,0,2,0]
def me91 := expandCredit [1,2,2,3,0,0,0,0,0,0,2,2,3,1,1,1,2,2,3,2,2,3,0,0,2,0]
def me92 := expandCredit [1,3,1,3,1,1,0,0,0,0,1,2,2,2,1,1,2,2,3,1,1,3,1,1,2,0]
def me93 := expandCredit [1,3,1,3,0,0,1,1,0,0,1,2,2,1,2,1,1,1,3,2,1,3,1,0,1,1]
def me94 := expandCredit [1,3,1,3,0,0,0,0,1,1,1,2,2,1,1,2,1,1,3,1,2,3,0,1,1,1]
def me95 := expandCredit [2,3,1,1,0,0,1,1,0,0,1,2,2,2,3,2,1,1,1,2,1,2,1,0,1,1]
def me96 := expandCredit [2,3,1,1,0,0,0,0,1,1,1,2,2,2,2,3,1,1,1,1,2,2,0,1,1,1]
def me97 := expandCredit [2,2,1,1,0,0,1,1,0,0,2,2,2,2,3,2,1,1,1,2,1,3,1,0,2,1]
def me98 := expandCredit [2,2,1,1,0,0,0,0,1,1,2,2,2,2,2,3,1,1,1,1,2,3,0,1,2,1]
def me99 := expandCredit [2,2,1,1,0,0,1,1,1,1,1,1,2,2,3,3,1,1,1,2,2,2,1,1,1,1]
def me100 := expandCredit [1,1,2,3,0,0,1,2,1,1,0,0,2,1,2,2,2,2,3,3,3,3,1,1,0,2]
def me101 := expandCredit [1,1,2,3,0,0,1,1,1,2,0,0,2,1,2,2,2,2,3,3,3,3,1,1,0,2]
def me102 := expandCredit [1,1,2,3,0,0,1,1,0,0,1,2,2,1,2,1,2,2,3,3,2,3,1,0,1,1]
def me103 := expandCredit [1,1,2,3,0,0,0,0,1,1,1,2,2,1,1,2,2,2,3,2,3,3,0,1,1,1]
def me104 := expandCredit [1,1,2,2,0,0,1,1,1,1,1,1,2,1,2,2,2,2,2,3,3,2,1,1,1,1]
def me105 := expandCredit [1,2,1,2,0,0,1,2,1,2,0,0,2,1,2,2,1,1,2,2,2,2,1,1,0,2]
def me106 := expandCredit [2,2,1,1,0,0,1,2,1,2,0,0,2,2,3,3,1,1,1,2,2,1,1,1,0,2]
def me107 := expandCredit [1,1,2,2,0,0,1,2,1,2,0,0,2,1,2,2,2,2,2,3,3,2,1,1,0,2]
def me108 := expandCredit [1,1,1,1,0,0,1,2,1,2,1,1,1,1,2,2,1,1,1,2,2,2,1,1,1,2]
def me109 := expandCredit [1,1,1,1,0,0,2,2,1,1,1,1,1,1,3,2,1,1,1,3,2,2,2,1,1,2]
def me110 := expandCredit [1,1,1,1,0,0,1,1,2,2,1,1,1,1,2,3,1,1,1,2,3,2,1,2,1,2]
def me111 := expandCredit [1,2,1,2,0,0,1,2,0,0,1,2,2,1,2,1,1,1,2,2,1,3,1,0,1,1]
def me112 := expandCredit [1,1,1,1,0,0,1,2,1,1,1,2,1,1,2,2,1,1,1,2,2,2,1,1,1,2]
def me113 := expandCredit [1,1,1,1,0,0,1,1,1,1,2,2,1,1,2,2,1,1,1,2,2,3,1,1,2,2]
def me114 := expandCredit [1,2,1,2,0,0,0,0,1,2,1,2,2,1,1,2,1,1,2,1,2,3,0,1,1,1]
def me115 := expandCredit [1,1,1,1,0,0,1,1,1,2,1,2,1,1,2,2,1,1,1,2,2,2,1,1,1,2]
def me116 := expandCredit [1,3,1,2,0,0,1,3,1,1,0,0,2,1,2,2,1,1,2,2,2,2,1,1,0,2]
def me117 := expandCredit [1,3,1,2,0,0,1,3,0,0,1,1,2,1,2,1,1,1,2,2,1,2,1,0,1,1]
def me118 := expandCredit [1,2,2,2,0,0,1,2,1,1,0,0,3,1,2,2,2,2,2,3,2,2,1,1,0,2]
def me119 := expandCredit [1,2,2,2,0,0,1,2,0,0,1,1,3,1,2,1,2,2,2,3,2,2,1,0,1,1]
def me120 := expandCredit [2,3,1,1,0,0,1,2,0,0,1,1,3,2,3,2,1,1,1,2,1,2,1,0,1,1]
def me121 := expandCredit [1,2,1,1,0,0,2,3,0,0,1,1,2,1,3,1,1,1,1,3,1,2,2,0,1,2]
def me122 := expandCredit [1,2,1,1,0,0,1,2,1,1,1,1,2,1,2,2,1,1,1,2,2,2,1,1,1,2]
def me123 := expandCredit [1,3,1,1,0,0,1,3,1,1,0,0,2,1,3,2,1,1,1,2,2,1,1,1,0,2]
def me124 := expandCredit [1,3,1,1,0,0,1,3,0,0,1,1,2,1,3,1,1,1,1,2,1,2,1,0,1,1]
def me125 := expandCredit [2,3,1,1,0,0,1,2,1,1,0,0,3,2,3,2,1,1,1,2,2,1,1,1,0,2]
def me126 := expandCredit [1,2,1,1,0,0,2,3,1,1,0,0,2,1,3,2,1,1,1,3,2,1,2,1,0,2]
def me127 := expandCredit [1,2,1,2,1,1,1,2,0,0,0,0,2,2,3,1,2,2,2,2,1,2,2,1,1,1]
def me128 := expandCredit [1,2,1,2,0,0,1,2,1,1,0,0,2,1,3,2,1,1,2,2,2,2,1,1,0,2]
def me129 := expandCredit [1,2,1,2,0,0,1,2,0,0,1,1,2,1,3,1,1,1,2,2,1,2,1,0,1,1]
def me130 := expandCredit [1,3,0,0,1,2,1,3,1,1,0,0,1,2,2,2,1,2,1,1,1,0,2,2,2,2]
def me131 := expandCredit [1,3,0,0,1,2,1,3,0,0,1,1,1,2,2,1,1,2,1,1,0,1,2,1,2,1]
def me132 := expandCredit [1,2,0,0,2,2,1,2,1,1,0,0,1,3,2,2,2,2,2,1,1,0,3,2,2,2]
def me133 := expandCredit [1,2,0,0,2,2,1,2,0,0,1,1,1,3,2,1,2,2,2,1,0,1,3,2,2,1]
def me134 := expandCredit [2,3,0,0,1,1,1,2,0,0,1,1,2,3,3,2,1,1,1,1,0,1,2,1,2,1]
def me135 := expandCredit [1,2,0,0,1,1,2,3,0,0,1,1,1,2,3,1,1,1,1,2,0,1,3,1,2,2]
def me136 := expandCredit [1,2,0,0,1,1,1,2,1,1,1,1,1,2,2,2,1,1,1,1,1,1,2,2,2,2]
def me137 := expandCredit [1,3,0,0,1,1,1,3,1,1,0,0,1,2,3,2,1,1,1,1,1,0,2,2,1,2]
def me138 := expandCredit [1,3,0,0,1,1,1,3,0,0,1,1,1,2,3,1,1,1,1,1,0,1,2,1,2,1]
def me139 := expandCredit [2,3,0,0,1,1,1,2,1,1,0,0,2,3,3,2,1,1,1,1,1,0,2,2,1,2]
def me140 := expandCredit [1,2,0,0,1,1,2,3,1,1,0,0,1,2,3,2,1,1,1,2,1,0,3,2,1,2]
def me141 := expandCredit [1,2,1,1,1,2,1,2,0,0,0,0,2,2,3,1,2,2,2,2,1,1,2,1,2,1]
def me142 := expandCredit [1,2,0,0,1,2,1,2,1,1,0,0,1,2,3,2,1,2,1,1,1,0,2,2,2,2]
def me143 := expandCredit [1,2,0,0,1,2,1,2,0,0,1,1,1,2,3,1,1,2,1,1,0,1,2,1,2,1]
def me144 := expandCredit [1,3,1,1,0,0,1,3,1,2,0,0,2,1,2,2,1,1,1,2,2,1,1,1,0,2]
def me145 := expandCredit [1,3,0,0,1,1,1,3,1,2,0,0,1,2,2,2,1,1,1,1,1,0,2,2,1,2]
def me146 := expandCredit [1,3,0,0,0,0,1,3,1,2,1,1,1,1,2,2,0,0,0,1,1,1,1,1,1,2]
def me147 := expandCredit [1,2,0,0,0,0,1,2,2,2,1,1,1,1,2,3,0,0,0,1,2,1,1,2,1,3]
def me148 := expandCredit [2,3,0,0,0,0,1,2,1,1,1,1,2,2,3,3,0,0,0,1,1,1,1,1,1,2]
def me149 := expandCredit [1,2,0,0,0,0,2,3,1,1,1,1,1,1,3,2,0,0,0,2,1,1,2,1,1,3]
def me150 := expandCredit [1,2,1,1,0,0,1,2,1,1,1,1,2,1,2,2,1,1,1,2,2,1,1,1,1,2]
def me151 := expandCredit [1,2,0,0,1,1,1,2,1,1,1,1,1,2,2,2,1,1,1,1,1,1,2,2,1,2]
def me152 := expandCredit [1,3,0,0,0,0,1,3,1,1,1,1,1,1,3,2,0,0,0,1,1,1,1,1,1,2]
def me153 := expandCredit [1,2,1,1,0,0,1,2,1,2,0,0,2,1,3,2,1,1,1,2,2,1,1,1,0,2]
def me154 := expandCredit [1,2,0,0,1,1,1,2,1,2,0,0,1,2,3,2,1,1,1,1,1,0,2,2,1,2]
def me155 := expandCredit [1,2,0,0,0,0,1,2,1,2,1,1,1,1,3,2,0,0,0,1,1,1,1,1,1,2]
def me156 := expandCredit [1,2,1,1,0,0,1,2,2,2,0,0,2,1,2,3,1,1,1,2,2,1,1,2,0,3]
def me157 := expandCredit [1,2,0,0,1,1,1,2,2,2,0,0,1,2,2,3,1,1,1,1,2,0,2,2,1,3]
def me158 := expandCredit [2,3,0,0,0,0,1,3,0,0,2,1,2,2,3,2,0,0,0,1,0,2,1,0,2,1]
def me159 := expandCredit [1,3,0,0,0,0,2,3,0,0,2,1,1,1,3,1,0,0,0,2,0,2,2,0,2,2]
def me160 := expandCredit [1,3,1,1,0,0,1,3,0,0,2,1,2,1,2,1,1,1,1,2,1,2,1,0,2,1]
def me161 := expandCredit [1,3,0,0,1,1,1,3,0,0,2,1,1,2,2,1,1,1,1,1,0,2,2,1,2,1]
def me162 := expandCredit [1,3,0,0,0,0,1,3,1,1,2,1,1,1,2,2,0,0,0,1,1,2,1,1,2,2]
def me163 := expandCredit [2,3,0,0,0,0,1,2,0,0,2,2,2,2,3,2,0,0,0,1,0,2,1,0,2,1]
def me164 := expandCredit [1,2,0,0,0,0,2,3,0,0,2,2,1,1,3,1,0,0,0,2,0,2,2,0,2,2]
def me165 := expandCredit [1,2,0,0,0,0,1,2,1,1,2,2,1,1,2,2,0,0,0,1,1,2,1,1,2,2]
def me166 := expandCredit [1,3,0,0,0,0,1,3,0,0,2,2,1,1,3,1,0,0,0,1,0,2,1,0,2,1]
def me167 := expandCredit [2,3,0,0,0,0,1,2,1,1,1,1,2,2,3,2,0,0,0,1,1,1,1,1,1,2]
def me168 := expandCredit [1,2,0,0,0,0,2,3,1,1,1,1,1,1,3,2,0,0,0,2,1,1,2,1,1,2]
def me169 := expandCredit [1,2,1,1,0,0,1,2,0,0,2,1,2,1,3,1,1,1,1,2,1,2,1,0,2,1]
def me170 := expandCredit [1,2,0,0,1,1,1,2,0,0,2,1,1,2,3,1,1,1,1,1,0,2,2,1,2,1]
def me171 := expandCredit [1,2,0,0,0,0,1,2,1,1,2,1,1,1,3,2,0,0,0,1,1,2,1,1,2,2]
def me172 := expandCredit [2,3,0,0,0,0,1,3,0,0,1,2,2,2,3,2,0,0,0,1,0,1,1,0,1,1]
def me173 := expandCredit [1,3,0,0,0,0,2,3,0,0,1,2,1,1,3,1,0,0,0,2,0,1,2,0,1,2]
def me174 := expandCredit [1,3,1,1,0,0,1,3,0,0,1,2,2,1,2,1,1,1,1,2,1,2,1,0,1,1]
def me175 := expandCredit [1,3,0,0,1,1,1,3,0,0,1,2,1,2,2,1,1,1,1,1,0,1,2,1,2,1]
def me176 := expandCredit [1,3,0,0,0,0,1,3,1,1,1,2,1,1,2,2,0,0,0,1,1,1,1,1,1,2]
def me177 := expandCredit [1,2,1,1,0,0,1,2,0,0,2,2,2,1,2,1,1,1,1,2,1,2,1,0,2,1]
def me178 := expandCredit [1,2,0,0,1,1,1,2,0,0,2,2,1,2,2,1,1,1,1,1,0,2,2,1,2,1]
def me179 := expandCredit [1,2,1,1,0,0,1,2,1,1,1,1,2,1,2,2,1,1,1,2,1,2,1,1,1,2]
def me180 := expandCredit [1,2,0,0,1,1,1,2,1,1,1,1,1,2,2,2,1,1,1,1,1,1,2,1,2,2]
def me181 := expandCredit [1,2,1,1,0,0,1,2,0,0,1,2,2,1,3,1,1,1,1,2,1,2,1,0,1,1]
def me182 := expandCredit [1,2,0,0,1,1,1,2,0,0,1,2,1,2,3,1,1,1,1,1,0,1,2,1,2,1]
def me183 := expandCredit [1,2,0,0,0,0,1,2,1,1,1,2,1,1,3,2,0,0,0,1,1,1,1,1,1,2]
def me184 := expandCredit [2,3,1,1,0,0,1,1,1,2,0,0,3,2,2,3,1,1,1,2,2,1,1,1,0,2]
def me185 := expandCredit [2,3,0,0,1,1,1,1,1,2,0,0,2,3,2,3,1,1,1,1,1,0,2,2,1,2]
def me186 := expandCredit [2,3,0,0,0,0,1,1,1,2,1,1,2,2,2,3,0,0,0,1,1,1,1,1,1,2]
def me187 := expandCredit [2,2,0,0,0,0,2,2,2,2,0,0,2,2,3,3,0,0,0,2,2,0,2,2,0,3]
def me188 := expandCredit [2,2,0,0,0,0,1,1,2,2,1,1,2,2,2,3,0,0,0,1,2,1,1,2,1,3]
def me189 := expandCredit [2,2,0,0,0,0,2,2,1,1,1,1,2,2,3,2,0,0,0,2,1,1,2,1,1,3]
def me190 := expandCredit [2,2,1,1,0,0,1,1,1,1,1,1,3,2,2,2,1,1,1,2,2,1,1,1,1,2]
def me191 := expandCredit [2,2,0,0,1,1,1,1,1,1,1,1,2,3,2,2,1,1,1,1,1,1,2,2,1,2]
def me192 := expandCredit [2,3,0,0,0,0,2,2,0,0,1,2,2,2,3,2,0,0,0,2,0,1,2,0,1,2]
def me193 := expandCredit [2,3,1,1,0,0,1,1,0,0,1,2,3,2,2,2,1,1,1,2,1,2,1,0,1,1]
def me194 := expandCredit [2,3,0,0,1,1,1,1,0,0,1,2,2,3,2,2,1,1,1,1,0,1,2,1,2,1]
def me195 := expandCredit [2,3,0,0,0,0,1,1,1,1,1,2,2,2,2,3,0,0,0,1,1,1,1,1,1,2]
def me196 := expandCredit [2,2,0,0,0,0,2,2,0,0,2,2,2,2,3,2,0,0,0,2,0,2,2,0,2,2]
def me197 := expandCredit [2,2,1,1,0,0,1,1,0,0,2,2,3,2,2,2,1,1,1,2,1,2,1,0,2,1]
def me198 := expandCredit [2,2,0,0,1,1,1,1,0,0,2,2,2,3,2,2,1,1,1,1,0,2,2,1,2,1]
def me199 := expandCredit [2,2,0,0,0,0,1,1,1,1,2,2,2,2,2,3,0,0,0,1,1,2,1,1,2,2]
def me200 := expandCredit [2,2,0,0,0,0,2,2,1,1,1,1,2,2,3,3,0,0,0,2,1,1,2,1,1,2]
def me201 := expandCredit [2,2,1,1,0,0,1,1,1,1,1,1,3,2,2,3,1,1,1,2,1,2,1,1,1,2]
def me202 := expandCredit [2,2,0,0,1,1,1,1,1,1,1,1,2,3,2,3,1,1,1,1,1,1,2,1,2,2]
def me203 := expandCredit [1,1,1,1,0,0,2,3,1,2,0,0,2,1,2,2,1,1,1,3,2,1,2,1,0,3]
def me204 := expandCredit [1,1,0,0,1,1,2,3,1,2,0,0,1,2,2,2,1,1,1,2,1,0,3,2,1,3]
def me205 := expandCredit [1,1,0,0,0,0,2,3,1,2,1,1,1,1,2,2,0,0,0,2,1,1,2,1,1,3]
def me206 := expandCredit [1,1,0,0,0,0,2,2,2,2,1,1,1,1,2,3,0,0,0,2,2,1,2,2,1,3]
def me207 := expandCredit [1,1,1,1,0,0,2,2,1,1,1,1,2,1,2,2,1,1,1,3,2,1,2,1,1,2]
def me208 := expandCredit [1,1,0,0,1,1,2,2,1,1,1,1,1,2,2,2,1,1,1,2,1,1,3,2,1,2]
def me209 := expandCredit [2,2,0,0,0,0,2,3,0,0,1,2,2,2,3,2,0,0,0,2,0,1,2,0,1,2]
def me210 := expandCredit [1,1,1,1,0,0,2,3,0,0,1,2,2,1,2,1,1,1,1,3,1,2,2,0,1,2]
def me211 := expandCredit [1,1,0,0,1,1,2,3,0,0,1,2,1,2,2,1,1,1,1,2,0,1,3,1,2,2]
def me212 := expandCredit [1,1,0,0,0,0,2,3,1,1,1,2,1,1,2,2,0,0,0,2,1,1,2,1,1,3]
def me213 := expandCredit [1,1,1,1,0,0,2,2,0,0,2,2,2,1,2,1,1,1,1,3,1,2,2,0,2,2]
def me214 := expandCredit [1,1,0,0,1,1,2,2,0,0,2,2,1,2,2,1,1,1,1,2,0,2,3,1,2,2]
def me215 := expandCredit [1,1,0,0,0,0,2,2,1,1,2,2,1,1,2,2,0,0,0,2,1,2,2,1,2,3]
def me216 := expandCredit [1,1,1,1,0,0,2,2,1,1,1,1,2,1,2,2,1,1,1,3,1,2,2,1,1,3]
def me217 := expandCredit [1,1,0,0,1,1,2,2,1,1,1,1,1,2,2,2,1,1,1,2,1,1,3,1,2,3]
def me218 := expandCredit [1,1,1,2,0,0,1,1,1,2,1,1,2,1,1,2,1,1,2,2,2,2,1,1,1,2]
def me219 := expandCredit [1,1,2,2,0,0,1,1,1,1,1,1,3,1,1,2,2,2,2,3,2,2,1,1,1,2]
def me220 := expandCredit [1,1,1,1,0,0,1,1,2,2,1,1,2,1,1,3,1,1,1,2,2,2,1,2,1,3]
def me221 := expandCredit [1,1,2,2,0,0,1,1,0,0,2,2,3,1,1,1,2,2,2,3,2,2,1,0,2,1]
def me222 := expandCredit [1,2,1,2,0,0,1,2,0,0,2,1,2,1,2,1,1,1,2,2,1,2,1,0,2,1]
def me223 := expandCredit [2,2,1,2,0,0,1,1,0,0,2,1,3,2,2,2,1,1,2,2,1,2,1,0,2,1]
def me224 := expandCredit [1,1,1,2,0,0,2,2,0,0,2,1,2,1,2,1,1,1,2,3,1,2,2,0,2,2]
def me225 := expandCredit [1,1,1,2,0,0,1,1,1,1,2,1,2,1,1,2,1,1,2,2,2,2,1,1,2,2]
def me226 := expandCredit [1,2,1,2,0,0,1,2,0,0,1,2,2,1,2,1,1,1,2,2,1,2,1,0,1,1]
def me227 := expandCredit [1,1,1,2,1,1,1,1,0,0,1,2,2,2,1,1,2,2,2,2,1,2,2,1,2,1]
def me228 := expandCredit [1,1,1,2,0,0,1,1,1,1,1,2,2,1,1,2,1,1,2,2,2,2,1,1,1,2]
def me229 := expandCredit [1,2,0,0,1,2,1,2,1,2,0,0,1,2,2,2,1,2,1,1,1,0,2,2,2,2]
def me230 := expandCredit [1,1,0,0,1,2,1,1,1,2,1,1,1,2,1,2,1,2,1,1,1,1,2,2,2,2]
def me231 := expandCredit [1,1,0,0,2,2,1,1,1,1,1,1,1,3,1,2,2,2,2,1,1,1,3,2,2,2]
def me232 := expandCredit [1,1,0,0,1,1,1,1,2,2,1,1,1,2,1,3,1,1,1,1,2,1,2,2,2,3]
def me233 := expandCredit [1,1,0,0,2,2,1,1,0,0,2,2,1,3,1,1,2,2,2,1,0,2,3,2,2,1]
def me234 := expandCredit [1,2,0,0,1,2,1,2,0,0,2,1,1,2,2,1,1,2,1,1,0,2,2,1,2,1]
def me235 := expandCredit [2,2,0,0,1,2,1,1,0,0,2,1,2,3,2,2,1,2,1,1,0,2,2,1,2,1]
def me236 := expandCredit [1,1,0,0,1,2,2,2,0,0,2,1,1,2,2,1,1,2,1,2,0,2,3,1,2,2]
def me237 := expandCredit [1,1,0,0,1,2,1,1,1,1,2,1,1,2,1,2,1,2,1,1,1,2,2,2,2,2]
def me238 := expandCredit [1,2,0,0,1,2,1,2,0,0,1,2,1,2,2,1,1,2,1,1,0,1,2,1,2,1]
def me239 := expandCredit [1,1,1,1,1,2,1,1,0,0,1,2,2,2,1,1,2,2,2,2,1,2,2,1,2,1]
def me240 := expandCredit [1,1,0,0,1,2,1,1,1,1,1,2,1,2,1,2,1,2,1,1,1,1,2,2,2,2]
def me241 := expandCredit [1,1,0,0,0,0,1,1,2,2,2,2,1,1,1,3,0,0,0,1,2,2,1,2,2,3]
def me242 := expandCredit [1,2,0,0,0,0,1,2,1,2,2,1,1,1,2,2,0,0,0,1,1,2,1,1,2,2]
def me243 := expandCredit [2,2,0,0,0,0,1,1,1,2,2,1,2,2,2,3,0,0,0,1,1,2,1,1,2,2]
def me244 := expandCredit [1,1,0,0,0,0,2,2,1,2,2,1,1,1,2,2,0,0,0,2,1,2,2,1,2,3]
def me245 := expandCredit [1,1,1,1,0,0,1,1,1,2,2,1,2,1,1,2,1,1,1,2,2,2,1,1,2,2]
def me246 := expandCredit [1,1,0,0,1,1,1,1,1,2,2,1,1,2,1,2,1,1,1,1,1,2,2,2,2,2]
def me247 := expandCredit [1,2,0,0,0,0,1,2,1,2,1,2,1,1,2,2,0,0,0,1,1,1,1,1,1,2]
def me248 := expandCredit [2,2,0,0,0,0,1,1,1,2,1,2,2,2,2,3,0,0,0,1,1,1,1,1,1,2]
def me249 := expandCredit [1,1,0,0,0,0,2,2,1,2,1,2,1,1,2,2,0,0,0,2,1,1,2,1,1,3]
def me250 := expandCredit [1,1,1,1,0,0,1,1,1,2,1,2,2,1,1,2,1,1,1,2,2,2,1,1,1,2]
def me251 := expandCredit [1,1,0,0,1,1,1,1,1,2,1,2,1,2,1,2,1,1,1,1,1,1,2,2,2,2]
def me252 := expandCredit [2,3,0,0,0,0,1,1,0,0,2,3,2,2,3,2,0,0,0,1,0,2,1,0,2,1]
def me253 := expandCredit [2,3,0,0,0,0,0,0,1,1,2,3,2,2,2,3,0,0,0,0,1,2,0,1,2,1]
def me254 := expandCredit [2,3,0,0,0,0,1,1,0,0,3,2,2,2,3,2,0,0,0,1,0,3,1,0,3,1]
def me255 := expandCredit [2,3,0,0,0,0,0,0,1,1,3,2,2,2,2,3,0,0,0,0,1,3,0,1,3,1]
def me256 := expandCredit [2,2,0,0,0,0,1,1,0,0,3,3,2,2,3,2,0,0,0,1,0,3,1,0,3,1]
def me257 := expandCredit [2,2,0,0,0,0,0,0,1,1,3,3,2,2,2,3,0,0,0,0,1,3,0,1,3,1]
def me258 := expandCredit [2,2,0,0,0,0,1,1,1,1,2,2,2,2,3,3,0,0,0,1,1,2,1,1,2,1]
def me259 := expandCredit [1,3,1,2,0,0,1,1,0,0,3,1,2,1,2,1,1,1,2,2,1,3,1,0,3,1]
def me260 := expandCredit [1,3,1,2,0,0,0,0,1,1,3,1,2,1,1,2,1,1,2,1,2,3,0,1,3,1]
def me261 := expandCredit [1,2,1,1,0,0,1,1,1,1,2,1,2,1,2,2,1,1,1,2,2,2,1,1,2,1]
def me262 := expandCredit [1,2,1,2,1,1,0,0,0,0,2,1,2,2,1,1,2,2,2,1,1,3,1,1,3,0]
def me263 := expandCredit [1,2,1,2,0,0,1,1,0,0,2,1,2,1,2,1,1,1,2,2,1,3,1,0,2,1]
def me264 := expandCredit [1,2,1,2,0,0,0,0,1,1,2,1,2,1,1,2,1,1,2,1,2,3,0,1,2,1]
def me265 := expandCredit [1,3,0,0,1,2,1,1,0,0,3,1,1,2,2,1,1,2,1,1,0,3,2,1,3,1]
def me266 := expandCredit [1,3,0,0,1,2,0,0,1,1,3,1,1,2,1,2,1,2,1,0,1,3,1,2,3,1]
def me267 := expandCredit [1,2,0,0,1,1,1,1,1,1,2,1,1,2,2,2,1,1,1,1,1,2,2,2,2,1]
def me268 := expandCredit [1,2,1,1,1,2,0,0,0,0,2,1,2,2,1,1,2,2,2,1,1,3,1,1,3,0]
def me269 := expandCredit [1,2,0,0,1,2,1,1,0,0,2,1,1,2,2,1,1,2,1,1,0,2,2,1,3,1]
def me270 := expandCredit [1,2,0,0,1,2,0,0,1,1,2,1,1,2,1,2,1,2,1,0,1,2,1,2,3,1]
def me271 := expandCredit [1,3,0,0,0,0,1,2,1,1,3,1,1,1,2,2,0,0,0,1,1,3,1,1,3,2]
def me272 := expandCredit [1,2,0,0,0,0,1,1,1,1,3,2,1,1,2,2,0,0,0,1,1,3,1,1,3,2]
def me273 := expandCredit [1,2,0,0,0,0,1,2,1,1,2,1,1,1,2,2,0,0,0,1,1,2,1,1,2,2]
def me274 := expandCredit [1,2,0,0,0,0,2,2,1,1,2,1,1,1,3,2,0,0,0,2,1,2,2,1,2,2]
def me275 := expandCredit [1,3,0,0,0,0,1,1,1,1,3,1,1,1,2,2,0,0,0,1,1,3,1,1,3,2]
def me276 := expandCredit [1,3,0,0,0,0,1,1,1,2,3,1,1,1,2,2,0,0,0,1,1,3,1,1,3,2]
def me277 := expandCredit [1,2,0,0,0,0,1,1,1,2,2,1,1,1,2,2,0,0,0,1,1,2,1,1,2,2]
def me278 := expandCredit [1,2,0,0,0,0,1,1,2,2,2,1,1,1,2,3,0,0,0,1,2,2,1,2,2,2]
def me279 := expandCredit [1,1,0,0,0,0,1,2,1,1,3,2,1,1,2,2,0,0,0,1,1,3,1,1,3,2]
def me280 := expandCredit [1,1,0,0,0,0,1,2,1,1,2,3,1,1,2,2,0,0,0,1,1,2,1,1,2,2]
def me281 := expandCredit [1,1,0,0,0,0,2,2,1,1,2,2,1,1,3,2,0,0,0,2,1,2,2,1,2,2]
def me282 := expandCredit [1,1,0,0,0,0,1,1,1,1,3,3,1,1,2,2,0,0,0,1,1,3,1,1,3,2]
def me283 := expandCredit [1,1,0,0,0,0,1,1,1,2,3,2,1,1,2,2,0,0,0,1,1,3,1,1,3,2]
def me284 := expandCredit [1,1,0,0,0,0,1,1,1,2,2,3,1,1,2,2,0,0,0,1,1,2,1,1,2,2]
def me285 := expandCredit [1,1,0,0,0,0,1,1,2,2,2,2,1,1,2,3,0,0,0,1,2,2,1,2,2,2]
def me286 := expandCredit [2,2,0,0,0,0,1,2,1,2,1,1,2,2,3,3,0,0,0,1,1,1,1,1,1,2]
def me287 := expandCredit [1,1,0,0,0,0,1,2,1,2,2,2,1,1,2,2,0,0,0,1,1,2,1,1,2,2]
def me288 := expandCredit [1,3,1,2,1,1,0,0,0,0,1,3,2,2,1,1,2,2,2,1,1,3,1,1,2,0]
def me289 := expandCredit [1,3,1,2,0,0,1,1,0,0,1,3,2,1,2,1,1,1,2,2,1,3,1,0,1,1]
def me290 := expandCredit [1,3,1,2,0,0,0,0,1,1,1,3,2,1,1,2,1,1,2,1,2,3,0,1,1,1]
def me291 := expandCredit [1,2,1,1,0,0,1,1,1,1,1,2,2,1,2,2,1,1,1,2,2,2,1,1,1,1]
def me292 := expandCredit [2,3,1,2,0,0,0,0,0,0,1,3,3,2,2,2,1,1,2,1,1,3,0,0,1,0]
def me293 := expandCredit [1,3,1,1,0,0,1,1,0,0,1,3,2,1,2,1,1,1,1,2,1,2,1,0,1,1]
def me294 := expandCredit [1,3,1,1,0,0,0,0,1,1,1,3,2,1,1,2,1,1,1,1,2,2,0,1,1,1]
def me295 := expandCredit [2,3,1,1,0,0,0,0,1,1,1,2,3,2,2,2,1,1,1,1,2,2,0,1,1,1]
def me296 := expandCredit [1,2,1,1,0,0,1,1,0,0,2,3,2,1,2,1,1,1,1,2,1,3,1,0,2,1]
def me297 := expandCredit [1,2,1,1,0,0,0,0,1,1,2,3,2,1,1,2,1,1,1,1,2,3,0,1,2,1]
def me298 := expandCredit [1,2,1,2,0,0,1,1,0,0,1,2,2,1,2,1,1,1,2,2,1,3,1,0,1,1]
def me299 := expandCredit [1,2,1,2,0,0,0,0,1,1,1,2,2,1,1,2,1,1,2,1,2,3,0,1,1,1]
def me300 := expandCredit [1,3,1,1,1,2,0,0,0,0,1,3,2,2,1,1,2,2,2,1,1,2,1,1,3,0]
def me301 := expandCredit [1,3,0,0,1,2,1,1,0,0,1,3,1,2,2,1,1,2,1,1,0,1,2,1,3,1]
def me302 := expandCredit [1,3,0,0,1,2,0,0,1,1,1,3,1,2,1,2,1,2,1,0,1,1,1,2,3,1]
def me303 := expandCredit [1,2,0,0,1,1,1,1,1,1,1,2,1,2,2,2,1,1,1,1,1,1,2,2,2,1]
def me304 := expandCredit [2,3,0,0,1,2,0,0,0,0,1,3,2,3,2,2,1,2,1,0,0,1,1,1,3,0]
def me305 := expandCredit [1,3,0,0,1,1,1,1,0,0,1,3,1,2,2,1,1,1,1,1,0,1,2,1,2,1]
def me306 := expandCredit [1,3,0,0,1,1,0,0,1,1,1,3,1,2,1,2,1,1,1,0,1,1,1,2,2,1]
def me307 := expandCredit [2,3,0,0,1,1,0,0,1,1,1,2,2,3,2,2,1,1,1,0,1,1,1,2,2,1]
def me308 := expandCredit [1,2,0,0,1,1,1,1,0,0,2,3,1,2,2,1,1,1,1,1,0,2,2,1,3,1]
def me309 := expandCredit [1,2,0,0,1,1,0,0,1,1,2,3,1,2,1,2,1,1,1,0,1,2,1,2,3,1]
def me310 := expandCredit [1,2,0,0,1,2,1,1,0,0,1,2,1,2,2,1,1,2,1,1,0,1,2,1,3,1]
def me311 := expandCredit [1,2,0,0,1,2,0,0,1,1,1,2,1,2,1,2,1,2,1,0,1,1,1,2,3,1]
def me312 := expandCredit [1,3,0,0,0,0,2,2,0,0,1,3,1,1,3,1,0,0,0,2,0,1,2,0,1,2]
def me313 := expandCredit [2,3,0,0,0,0,1,2,0,0,1,3,2,2,3,2,0,0,0,1,0,1,1,0,1,1]
def me314 := expandCredit [1,3,1,1,0,0,1,2,0,0,1,3,2,1,2,1,1,1,1,2,1,2,1,0,1,1]
def me315 := expandCredit [1,3,0,0,1,1,1,2,0,0,1,3,1,2,2,1,1,1,1,1,0,1,2,1,2,1]
def me316 := expandCredit [1,3,0,0,0,0,1,2,1,1,1,3,1,1,2,2,0,0,0,1,1,1,1,1,1,2]
def me317 := expandCredit [1,2,0,0,0,0,2,2,1,1,1,2,1,1,3,2,0,0,0,2,1,1,2,1,1,2]
def me318 := expandCredit [2,3,0,0,0,0,1,1,1,1,1,2,2,2,3,2,0,0,0,1,1,1,1,1,1,2]
def me319 := expandCredit [1,2,1,1,0,0,1,1,0,0,2,3,2,1,2,1,1,1,1,2,1,2,1,0,2,1]
def me320 := expandCredit [1,2,0,0,1,1,1,1,0,0,2,3,1,2,2,1,1,1,1,1,0,2,2,1,2,1]
def me321 := expandCredit [1,2,0,0,0,0,1,1,1,1,2,3,1,1,2,2,0,0,0,1,1,2,1,1,2,2]
def me322 := expandCredit [1,2,1,1,0,0,1,1,1,1,1,2,2,1,2,2,1,1,1,2,1,2,1,1,1,2]
def me323 := expandCredit [1,2,0,0,1,1,1,1,1,1,1,2,1,2,2,2,1,1,1,1,1,1,2,1,2,2]
def me324 := expandCredit [1,3,0,0,0,0,1,1,1,1,1,3,1,1,2,2,0,0,0,1,1,1,1,1,1,2]
def me325 := expandCredit [2,3,0,0,1,1,1,1,0,0,1,2,2,2,3,2,1,1,1,1,0,1,2,1,2,1]
def me326 := expandCredit [1,2,1,1,0,0,1,2,0,0,1,2,2,1,2,1,1,1,1,2,1,2,1,0,1,1]
def me327 := expandCredit [1,2,0,0,1,1,1,2,0,0,1,2,1,2,2,1,1,1,1,1,0,1,2,1,2,1]
def me328 := expandCredit [1,2,0,0,0,0,1,2,1,1,1,2,1,1,2,2,0,0,0,1,1,1,1,1,1,2]
def me329 := expandCredit [1,2,0,0,0,0,2,2,0,0,2,3,1,1,3,1,0,0,0,2,0,2,2,0,2,2]
def me330 := expandCredit [1,3,0,0,0,0,0,0,2,2,1,3,1,1,1,3,0,0,0,0,2,1,0,2,1,2]
def me331 := expandCredit [2,3,0,0,0,0,0,0,1,2,1,3,2,2,2,3,0,0,0,0,1,1,0,1,1,1]
def me332 := expandCredit [1,3,1,1,0,0,0,0,1,2,1,3,2,1,1,2,1,1,1,1,2,2,0,1,1,1]
def me333 := expandCredit [1,3,0,0,1,1,0,0,1,2,1,3,1,2,1,2,1,1,1,0,1,1,1,2,2,1]
def me334 := expandCredit [1,3,0,0,0,0,1,1,1,2,1,3,1,1,2,2,0,0,0,1,1,1,1,1,1,2]
def me335 := expandCredit [1,2,0,0,0,0,1,1,2,2,1,2,1,1,2,3,0,0,0,1,2,1,1,2,1,2]
def me336 := expandCredit [1,2,1,1,0,0,0,0,1,1,2,3,2,1,1,2,1,1,1,1,2,2,0,1,2,1]
def me337 := expandCredit [1,2,0,0,1,1,0,0,1,1,2,3,1,2,1,2,1,1,1,0,1,2,1,2,2,1]
def me338 := expandCredit [1,2,1,1,0,0,1,1,1,1,1,2,2,1,2,2,1,1,1,1,2,2,1,1,1,2]
def me339 := expandCredit [1,2,0,0,1,1,1,1,1,1,1,2,1,2,2,2,1,1,1,1,1,1,1,2,2,2]
def me340 := expandCredit [2,3,0,0,1,1,0,0,1,1,1,2,2,2,2,3,1,1,1,0,1,1,1,2,2,1]
def me341 := expandCredit [1,2,1,1,0,0,0,0,1,2,1,2,2,1,1,2,1,1,1,1,2,2,0,1,1,1]
def me342 := expandCredit [1,2,0,0,1,1,0,0,1,2,1,2,1,2,1,2,1,1,1,0,1,1,1,2,2,1]
def me343 := expandCredit [1,2,0,0,0,0,1,1,1,2,1,2,1,1,2,2,0,0,0,1,1,1,1,1,1,2]
def me344 := expandCredit [1,2,0,0,0,0,0,0,2,2,2,3,1,1,1,3,0,0,0,0,2,2,0,2,2,2]
def me345 := expandCredit [2,3,0,0,0,0,0,0,1,2,2,2,2,2,2,3,0,0,0,0,1,2,0,1,2,1]
def me346 := expandCredit [2,3,0,0,0,0,0,0,2,2,1,2,2,2,2,3,0,0,0,0,2,1,0,2,1,2]
def me347 := expandCredit [2,3,0,0,1,2,0,0,0,0,2,2,2,3,2,2,1,2,1,0,0,2,1,1,3,0]
def me348 := expandCredit [2,3,0,0,1,2,1,1,0,0,1,1,2,3,3,2,1,2,1,1,0,1,2,1,3,1]
def me349 := expandCredit [2,3,0,0,1,2,0,0,1,1,1,1,2,3,2,3,1,2,1,0,1,1,1,2,3,1]
def me350 := expandCredit [2,2,0,0,1,1,1,1,0,0,2,2,2,2,3,2,1,1,1,1,0,2,2,1,3,1]
def me351 := expandCredit [2,2,0,0,1,1,0,0,1,1,2,2,2,2,2,3,1,1,1,0,1,2,1,2,3,1]
def me352 := expandCredit [2,2,0,0,1,1,1,1,1,1,1,1,2,2,3,3,1,1,1,1,1,1,2,2,2,1]
def me353 := expandCredit [2,3,1,1,0,0,0,0,1,2,1,1,3,2,2,3,1,1,1,1,2,2,0,1,1,1]
def me354 := expandCredit [2,3,0,0,1,1,0,0,1,2,1,1,2,3,2,3,1,1,1,0,1,1,1,2,2,1]
def me355 := expandCredit [2,3,0,0,0,0,1,1,1,2,1,1,2,2,3,3,0,0,0,1,1,1,1,1,1,2]
def me356 := expandCredit [2,2,0,0,0,0,0,0,2,2,2,2,2,2,2,3,0,0,0,0,2,2,0,2,2,2]
def me357 := expandCredit [2,2,0,0,0,0,1,1,2,2,1,1,2,2,3,3,0,0,0,1,2,1,1,2,1,2]
def me358 := expandCredit [2,2,1,1,0,0,0,0,1,1,2,2,3,2,2,2,1,1,1,1,2,2,0,1,2,1]
def me359 := expandCredit [2,2,0,0,1,1,0,0,1,1,2,2,2,3,2,2,1,1,1,0,1,2,1,2,2,1]
def me360 := expandCredit [2,2,0,0,0,0,1,1,1,1,2,2,2,2,3,2,0,0,0,1,1,2,1,1,2,2]
def me361 := expandCredit [2,2,1,1,0,0,1,1,1,1,1,1,3,2,3,2,1,1,1,1,2,2,1,1,1,2]
def me362 := expandCredit [2,2,0,0,1,1,1,1,1,1,1,1,2,3,3,2,1,1,1,1,1,1,1,2,2,2]
def me363 := expandCredit [1,1,1,2,0,0,1,1,0,0,3,2,2,1,2,1,1,1,2,2,1,3,1,0,3,1]
def me364 := expandCredit [1,1,1,2,0,0,0,0,1,1,3,2,2,1,1,2,1,1,2,1,2,3,0,1,3,1]
def me365 := expandCredit [1,1,1,1,0,0,1,1,0,0,3,3,2,1,2,1,1,1,1,2,1,3,1,0,3,1]
def me366 := expandCredit [1,1,1,1,0,0,0,0,1,1,3,3,2,1,1,2,1,1,1,1,2,3,0,1,3,1]
def me367 := expandCredit [2,2,1,2,0,0,0,0,0,0,2,3,3,2,2,2,1,1,2,1,1,3,0,0,2,0]
def me368 := expandCredit [1,1,1,2,1,1,0,0,0,0,2,3,2,2,1,1,2,2,2,1,1,3,1,1,3,0]
def me369 := expandCredit [1,1,1,2,0,0,1,1,0,0,2,3,2,1,2,1,1,1,2,2,1,3,1,0,2,1]
def me370 := expandCredit [1,1,1,2,0,0,0,0,1,1,2,3,2,1,1,2,1,1,2,1,2,3,0,1,2,1]
def me371 := expandCredit [1,1,0,0,1,2,1,1,0,0,3,2,1,2,2,1,1,2,1,1,0,3,2,1,3,1]
def me372 := expandCredit [1,1,0,0,1,2,0,0,1,1,3,2,1,2,1,2,1,2,1,0,1,3,1,2,3,1]
def me373 := expandCredit [1,1,0,0,1,1,1,1,0,0,3,3,1,2,2,1,1,1,1,1,0,3,2,1,3,1]
def me374 := expandCredit [1,1,0,0,1,1,0,0,1,1,3,3,1,2,1,2,1,1,1,0,1,3,1,2,3,1]
def me375 := expandCredit [2,2,0,0,1,2,0,0,0,0,2,3,2,3,2,2,1,2,1,0,0,2,1,1,3,0]
def me376 := expandCredit [1,1,1,1,1,2,0,0,0,0,2,3,2,2,1,1,2,2,2,1,1,3,1,1,3,0]
def me377 := expandCredit [1,1,0,0,1,2,1,1,0,0,2,3,1,2,2,1,1,2,1,1,0,2,2,1,3,1]
def me378 := expandCredit [1,1,0,0,1,2,0,0,1,1,2,3,1,2,1,2,1,2,1,0,1,2,1,2,3,1]
def me379 := expandCredit [1,1,0,0,0,0,2,2,0,0,3,3,1,1,3,1,0,0,0,2,0,3,2,0,3,2]
def me380 := expandCredit [2,2,0,0,0,0,1,2,0,0,2,3,2,2,3,2,0,0,0,1,0,2,1,0,2,1]
def me381 := expandCredit [1,1,1,1,0,0,1,2,0,0,2,3,2,1,2,1,1,1,1,2,1,3,1,0,2,1]
def me382 := expandCredit [1,1,0,0,1,1,1,2,0,0,2,3,1,2,2,1,1,1,1,1,0,2,2,1,3,1]
def me383 := expandCredit [1,1,1,1,0,0,2,2,0,0,2,2,2,1,3,1,1,1,1,2,1,3,2,0,2,2]
def me384 := expandCredit [1,1,0,0,1,1,2,2,0,0,2,2,1,2,3,1,1,1,1,2,0,2,2,1,3,2]
def me385 := expandCredit [1,1,1,1,0,0,1,1,1,1,2,2,2,1,2,2,1,1,1,2,1,3,1,1,2,2]
def me386 := expandCredit [1,1,0,0,1,1,1,1,1,1,2,2,1,2,2,2,1,1,1,1,1,2,2,1,3,2]
def me387 := expandCredit [1,1,0,0,0,0,0,0,2,2,3,3,1,1,1,3,0,0,0,0,2,3,0,2,3,2]
def me388 := expandCredit [2,2,0,0,0,0,0,0,1,2,2,3,2,2,2,3,0,0,0,0,1,2,0,1,2,1]
def me389 := expandCredit [1,1,1,1,0,0,0,0,1,2,2,3,2,1,1,2,1,1,1,1,2,3,0,1,2,1]
def me390 := expandCredit [1,1,0,0,1,1,0,0,1,2,2,3,1,2,1,2,1,1,1,0,1,2,1,2,3,1]
def me391 := expandCredit [1,1,1,1,0,0,0,0,2,2,2,2,2,1,1,3,1,1,1,1,2,3,0,2,2,2]
def me392 := expandCredit [1,1,0,0,1,1,0,0,2,2,2,2,1,2,1,3,1,1,1,0,2,2,1,2,3,2]
def me393 := expandCredit [1,1,1,1,0,0,1,1,1,1,2,2,2,1,2,2,1,1,1,1,2,3,1,1,2,2]
def me394 := expandCredit [1,1,0,0,1,1,1,1,1,1,2,2,1,2,2,2,1,1,1,1,1,2,1,2,3,2]
def me395 := expandCredit [1,1,1,2,0,0,1,2,1,1,1,1,2,1,2,2,1,1,2,2,2,3,1,1,1,2]
def me396 := expandCredit [1,1,1,2,0,0,1,1,1,2,1,1,2,1,2,2,1,1,2,2,2,3,1,1,1,2]
def me397 := expandCredit [1,2,0,0,1,2,1,2,0,0,1,2,1,2,2,1,1,2,1,1,0,1,2,1,3,1]
def me398 := expandCredit [1,1,0,0,1,2,1,2,1,1,1,1,1,2,2,2,1,2,1,1,1,1,2,2,3,2]
def me399 := expandCredit [1,2,0,0,1,2,0,0,1,2,1,2,1,2,1,2,1,2,1,0,1,1,1,2,3,1]
def me400 := expandCredit [1,1,0,0,1,2,1,1,1,2,1,1,1,2,2,2,1,2,1,1,1,1,2,2,3,2]
def me401 := expandCredit [1,1,1,1,0,0,1,2,1,2,1,1,2,1,2,2,1,1,1,2,2,2,1,1,1,2]
def me402 := expandCredit [1,1,0,0,1,1,1,2,1,2,1,1,1,2,2,2,1,1,1,1,1,1,2,2,2,2]
def me403 := expandCredit [1,1,2,3,0,0,0,0,0,0,3,2,3,1,1,1,2,2,3,2,2,3,0,0,3,0]
def me404 := expandCredit [0,0,2,3,0,0,1,1,0,0,3,2,2,0,1,0,2,2,3,3,2,3,1,0,3,1]
def me405 := expandCredit [0,0,2,3,0,0,0,0,1,1,3,2,2,0,0,1,2,2,3,2,3,3,0,1,3,1]
def me406 := expandCredit [1,1,2,2,0,0,0,0,1,1,2,2,3,1,1,1,2,2,2,2,3,2,0,1,2,1]
def me407 := expandCredit [0,0,2,2,0,0,1,1,1,1,2,2,2,0,1,1,2,2,2,3,3,2,1,1,2,1]
def me408 := expandCredit [1,2,1,3,0,0,1,1,0,0,3,1,2,1,2,1,1,1,3,2,1,3,1,0,3,1]
def me409 := expandCredit [1,2,1,3,0,0,0,0,1,1,3,1,2,1,1,2,1,1,3,1,2,3,0,1,3,1]
def me410 := expandCredit [1,1,1,2,0,0,1,1,1,1,2,1,2,1,2,2,1,1,2,2,2,2,1,1,2,1]
def me411 := expandCredit [1,2,1,2,0,0,1,1,0,0,2,1,2,1,2,1,1,1,2,2,1,2,1,0,2,1]
def me412 := expandCredit [1,2,1,2,0,0,0,0,1,1,2,1,2,1,1,2,1,1,2,1,2,2,0,1,2,1]
def me413 := expandCredit [2,2,1,2,0,0,0,0,1,1,2,1,3,2,2,2,1,1,2,1,2,2,0,1,2,1]
def me414 := expandCredit [1,1,1,3,0,0,1,1,0,0,3,1,2,1,2,1,1,1,3,2,1,3,1,0,3,1]
def me415 := expandCredit [1,1,1,3,0,0,0,0,1,1,3,1,2,1,1,2,1,1,3,1,2,3,0,1,3,1]
def me416 := expandCredit [1,1,1,3,0,0,1,2,0,0,3,1,2,1,2,1,1,1,3,2,1,3,1,0,3,1]
def me417 := expandCredit [0,0,1,3,0,0,1,2,1,1,3,1,1,0,1,1,1,1,3,2,2,3,1,1,3,2]
def me418 := expandCredit [1,1,1,2,0,0,1,1,1,1,2,1,2,1,2,1,1,1,2,2,2,2,1,1,2,2]
def me419 := expandCredit [1,1,1,2,0,0,1,2,0,0,2,1,2,1,2,1,1,1,2,2,1,2,1,0,2,1]
def me420 := expandCredit [0,0,1,2,0,0,1,2,1,1,2,1,1,0,1,1,1,1,2,2,2,2,1,1,2,2]
def me421 := expandCredit [0,0,1,2,0,0,2,2,1,1,2,1,1,0,2,1,1,1,2,3,2,2,2,1,2,2]
def me422 := expandCredit [0,0,1,2,0,0,1,1,1,1,3,2,1,0,1,1,1,1,2,2,2,3,1,1,3,2]
def me423 := expandCredit [0,0,1,3,0,0,1,1,1,1,3,1,1,0,1,1,1,1,3,2,2,3,1,1,3,2]
def me424 := expandCredit [1,1,1,3,0,0,0,0,1,2,3,1,2,1,1,2,1,1,3,1,2,3,0,1,3,1]
def me425 := expandCredit [0,0,1,3,0,0,1,1,1,2,3,1,1,0,1,1,1,1,3,2,2,3,1,1,3,2]
def me426 := expandCredit [1,1,1,2,0,0,0,0,1,2,2,1,2,1,1,2,1,1,2,1,2,2,0,1,2,1]
def me427 := expandCredit [0,0,1,2,0,0,1,1,1,2,2,1,1,0,1,1,1,1,2,2,2,2,1,1,2,2]
def me428 := expandCredit [1,1,1,2,0,0,0,0,2,2,2,1,2,1,1,2,1,1,2,1,3,2,0,2,2,2]
def me429 := expandCredit [0,0,1,2,0,0,1,1,2,2,2,1,1,0,1,2,1,1,2,2,3,2,1,2,2,2]
def me430 := expandCredit [1,1,1,1,0,0,1,2,0,0,2,3,2,1,2,1,1,1,1,2,1,2,1,0,2,1]
def me431 := expandCredit [0,0,1,1,0,0,1,2,1,1,2,3,1,0,1,1,1,1,1,2,2,2,1,1,2,2]
def me432 := expandCredit [0,0,1,1,0,0,1,1,1,1,3,3,1,0,1,1,1,1,1,2,2,3,1,1,3,2]
def me433 := expandCredit [0,0,1,1,0,0,2,2,1,1,2,2,1,0,2,1,1,1,1,3,2,2,2,1,2,2]
def me434 := expandCredit [1,1,1,1,0,0,0,0,1,2,2,3,2,1,1,2,1,1,1,1,2,2,0,1,2,1]
def me435 := expandCredit [0,0,1,1,0,0,1,1,1,2,2,3,1,0,1,1,1,1,1,2,2,2,1,1,2,2]
def me436 := expandCredit [1,1,1,1,0,0,0,0,2,2,2,2,2,1,1,2,1,1,1,1,3,2,0,2,2,2]
def me437 := expandCredit [0,0,1,1,0,0,1,1,2,2,2,2,1,0,1,2,1,1,1,2,3,2,1,2,2,2]
def me438 := expandCredit [1,2,1,2,0,0,0,0,1,2,2,1,2,1,1,2,1,1,2,1,2,2,0,1,2,1]
def me439 := expandCredit [1,2,1,1,0,0,0,0,1,2,2,2,2,1,1,2,1,1,1,1,2,2,0,1,2,1]
def me440 := expandCredit [1,2,1,1,0,0,1,1,1,2,1,1,2,1,2,2,1,1,1,2,2,1,1,1,1,2]
def me441 := expandCredit [1,1,1,1,0,0,1,1,2,2,1,1,2,1,2,2,1,1,1,2,3,1,1,2,1,2]
def me442 := expandCredit [0,0,1,2,0,0,1,2,1,2,2,1,1,0,1,1,1,1,2,2,2,2,1,1,2,2]
def me443 := expandCredit [0,0,1,1,0,0,1,2,1,2,2,2,1,0,1,1,1,1,1,2,2,2,1,1,2,2]
def me444 := expandCredit [1,1,1,1,0,0,1,2,1,2,1,1,2,1,2,2,1,1,1,2,2,1,1,1,1,2]
def me445 := expandCredit [1,2,1,3,1,1,0,0,0,0,1,3,2,2,1,1,2,2,3,1,1,3,1,1,2,0]
def me446 := expandCredit [1,2,1,3,0,0,1,1,0,0,1,3,2,1,2,1,1,1,3,2,1,3,1,0,1,1]
def me447 := expandCredit [1,2,1,3,0,0,0,0,1,1,1,3,2,1,1,2,1,1,3,1,2,3,0,1,1,1]
def me448 := expandCredit [1,1,1,2,0,0,1,1,1,1,1,2,2,1,2,2,1,1,2,2,2,2,1,1,1,1]
def me449 := expandCredit [1,2,1,2,0,0,1,1,0,0,1,2,2,1,2,1,1,1,2,2,1,2,1,0,1,1]
def me450 := expandCredit [1,2,1,2,0,0,0,0,1,1,1,2,2,1,1,2,1,1,2,1,2,2,0,1,1,1]
def me451 := expandCredit [1,1,2,3,0,0,1,1,0,0,1,2,3,1,2,1,2,2,3,2,2,3,1,0,1,1]
def me452 := expandCredit [1,1,2,3,0,0,0,0,1,1,1,2,3,1,1,2,2,2,3,2,2,3,0,1,1,1]
def me453 := expandCredit [1,1,1,3,1,1,0,0,0,0,1,3,2,2,1,1,2,2,3,1,1,3,1,1,2,0]
def me454 := expandCredit [1,1,1,3,0,0,1,1,0,0,1,3,2,1,2,1,1,1,3,2,1,3,1,0,1,1]
def me455 := expandCredit [1,1,1,3,0,0,0,0,1,1,1,3,2,1,1,2,1,1,3,1,2,3,0,1,1,1]
def me456 := expandCredit [0,0,1,2,1,1,1,1,0,0,2,3,1,1,1,0,2,2,2,2,1,3,2,1,3,1]
def me457 := expandCredit [0,0,1,2,1,1,0,0,1,1,2,3,1,1,0,1,2,2,2,1,2,3,1,2,3,1]
def me458 := expandCredit [1,1,1,2,1,1,0,0,1,1,1,2,2,2,1,1,2,2,2,1,2,2,1,2,2,1]
def me459 := expandCredit [0,0,1,2,1,1,1,1,1,1,1,2,1,1,1,1,2,2,2,2,2,2,2,2,2,1]
def me460 := expandCredit [0,0,1,3,1,1,1,1,0,0,1,3,1,1,1,0,2,2,3,2,1,3,2,1,2,1]
def me461 := expandCredit [0,0,1,3,1,1,0,0,1,1,1,3,1,1,0,1,2,2,3,1,2,3,1,2,2,1]
def me462 := expandCredit [1,1,1,3,0,0,1,2,0,0,1,3,2,1,2,1,1,1,3,2,1,3,1,0,1,1]
def me463 := expandCredit [0,0,1,3,1,1,1,2,0,0,1,3,1,1,1,0,2,2,3,2,1,3,2,1,2,1]
def me464 := expandCredit [0,0,1,3,0,0,1,2,1,1,1,3,1,0,1,1,1,1,3,2,2,3,1,1,1,2]
def me465 := expandCredit [1,1,1,2,0,0,1,1,1,1,1,2,2,1,2,1,1,1,2,2,2,2,1,1,1,2]
def me466 := expandCredit [1,1,1,2,0,0,1,2,0,0,1,2,2,1,2,1,1,1,2,2,1,2,1,0,1,1]
def me467 := expandCredit [0,0,1,2,0,0,1,2,1,1,1,2,1,0,1,1,1,1,2,2,2,2,1,1,1,2]
def me468 := expandCredit [0,0,1,2,0,0,2,2,0,0,2,3,1,0,2,0,1,1,2,3,1,3,2,0,2,2]
def me469 := expandCredit [0,0,2,3,0,0,1,1,1,1,1,2,2,0,1,1,2,2,3,3,2,3,1,1,1,2]
def me470 := expandCredit [0,0,1,2,0,0,1,1,1,1,2,3,1,0,1,1,1,1,2,2,2,3,1,1,2,2]
def me471 := expandCredit [0,0,1,3,0,0,1,1,1,1,1,3,1,0,1,1,1,1,3,2,2,3,1,1,1,2]
def me472 := expandCredit [1,1,1,3,0,0,0,0,1,2,1,3,2,1,1,2,1,1,3,1,2,3,0,1,1,1]
def me473 := expandCredit [0,0,1,3,1,1,0,0,1,2,1,3,1,1,0,1,2,2,3,1,2,3,1,2,2,1]
def me474 := expandCredit [0,0,1,3,0,0,1,1,1,2,1,3,1,0,1,1,1,1,3,2,2,3,1,1,1,2]
def me475 := expandCredit [1,1,1,2,0,0,0,0,1,2,1,2,2,1,1,2,1,1,2,1,2,2,0,1,1,1]
def me476 := expandCredit [0,0,1,2,0,0,1,1,1,2,1,2,1,0,1,1,1,1,2,2,2,2,1,1,1,2]
def me477 := expandCredit [0,0,1,2,0,0,0,0,2,2,2,3,1,0,0,2,1,1,2,1,3,3,0,2,2,2]
def me478 := expandCredit [0,0,2,3,0,0,1,1,1,1,1,2,2,0,1,1,2,2,3,2,3,3,1,1,1,2]
def me479 := expandCredit [0,0,2,3,0,0,1,2,0,0,2,2,2,0,1,0,2,2,3,3,2,3,1,0,2,1]
def me480 := expandCredit [1,1,2,3,0,0,1,2,0,0,1,1,3,1,2,1,2,2,3,3,2,3,1,0,1,1]
def me481 := expandCredit [0,0,2,3,0,0,1,2,1,1,1,1,2,0,1,1,2,2,3,3,3,3,1,1,1,2]
def me482 := expandCredit [1,1,2,2,0,0,1,1,1,1,1,1,3,1,2,1,2,2,2,2,3,2,1,1,1,2]
def me483 := expandCredit [0,0,2,3,0,0,0,0,1,2,2,2,2,0,0,1,2,2,3,2,3,3,0,1,2,1]
def me484 := expandCredit [1,1,2,3,0,0,0,0,1,2,1,1,3,1,1,2,2,2,3,2,3,3,0,1,1,1]
def me485 := expandCredit [0,0,2,3,0,0,1,1,1,2,1,1,2,0,1,1,2,2,3,3,3,3,1,1,1,2]
def me486 := expandCredit [1,2,1,2,0,0,0,0,1,2,1,2,2,1,1,2,1,1,2,1,2,2,0,1,1,1]
def me487 := expandCredit [1,2,2,2,0,0,0,0,1,2,1,1,3,1,1,2,2,2,2,2,3,2,0,1,1,1]
def me488 := expandCredit [0,0,1,2,0,0,1,2,1,2,1,2,1,0,1,1,1,1,2,2,2,2,1,1,1,2]
def me489 := expandCredit [0,0,2,2,0,0,1,2,1,2,1,1,2,0,1,1,2,2,2,3,3,2,1,1,1,2]
abbrev Closed (fuel left : Nat) := {p : List Wire × Nat // searchShared fuel left p.1 p.2 = false}
def link (n left : Nat) (p : List Wire × Nat) (kids : List (Closed n (left-1)))
    (h : p.1.length ≠ 1 ∧ scheduled left p.1 p.2 = kids.map Subtype.val) : Closed (n+1) left := by
  refine ⟨p,?_⟩
  rw [searchShared,h.2]
  have hl : (p.1.length == 1) = false := by simpa using h.1
  rw [hl,Bool.false_or]
  apply List.any_eq_false.mpr
  intro t ht
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp ht
  simp [k.property]
def q0 : Closed 5 7 := ⟨([mw0,mw3,mw119,mw5,mw1,mw2,mw4],me71),by decide +kernel⟩
def q1 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw125,mw1,mw2,mw4],me72),by decide +kernel⟩
def q2 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw127,mw4],me73),by decide +kernel⟩
def q3 : Closed 5 7 := ⟨([mw3,mw5,mw26,mw1,mw2,mw4,mw11],me74),by decide +kernel⟩
def q4 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw13,mw26,mw2,mw4],me75),by decide +kernel⟩
def q5 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw26,mw2,mw15,mw4],me76),by decide +kernel⟩
def q6 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw5,mw26,mw1,mw2,mw4],me77),by decide +kernel⟩
def q7 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw128],me78),by decide +kernel⟩
def q8 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw131],me79),by decide +kernel⟩
def q9 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw133],me80),by decide +kernel⟩
def q10 : Closed 5 7 := ⟨([mw28,mw3,mw5,mw1,mw2,mw4,mw11],me81),by decide +kernel⟩
def q11 : Closed 5 7 := ⟨([mw0,mw28,mw3,mw5,mw2,mw12,mw4],me82),by decide +kernel⟩
def q12 : Closed 5 7 := ⟨([mw0,mw28,mw3,mw5,mw2,mw15,mw4],me83),by decide +kernel⟩
def q13 : Closed 5 7 := ⟨([mw0,mw28,mw3,mw5,mw1,mw2,mw4,mw22],me77),by decide +kernel⟩
def q14 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw134],me84),by decide +kernel⟩
def q15 : Closed 5 7 := ⟨([mw0,mw3,mw135,mw5,mw1,mw2,mw4],me85),by decide +kernel⟩
def q16 : Closed 5 7 := ⟨([mw0,mw3,mw29,mw5,mw20,mw1,mw2,mw4],me86),by decide +kernel⟩
def q17 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw136,mw4],me87),by decide +kernel⟩
def q18 : Closed 5 7 := ⟨([mw0,mw137,mw5,mw1,mw2,mw4],me88),by decide +kernel⟩
def q19 : Closed 5 7 := ⟨([mw0,mw5,mw1,mw2,mw4,mw138],me88),by decide +kernel⟩
def q20 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw138],me88),by decide +kernel⟩
def q21 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw139],me89),by decide +kernel⟩
def q22 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw140,mw1,mw2],me89),by decide +kernel⟩
def q23 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw140,mw1,mw2,mw4],me89),by decide +kernel⟩
def q24 : Closed 5 7 := ⟨([mw30,mw3,mw1,mw2,mw4,mw11],me90),by decide +kernel⟩
def q25 : Closed 5 7 := ⟨([mw30,mw0,mw3,mw2,mw15,mw4],me91),by decide +kernel⟩
def q26 : Closed 5 7 := ⟨([mw30,mw0,mw3,mw5,mw20,mw1,mw2,mw4],me86),by decide +kernel⟩
def q27 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw141,mw4],me92),by decide +kernel⟩
def q28 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw142,mw2,mw4],me93),by decide +kernel⟩
def q29 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw143,mw1,mw2,mw4],me94),by decide +kernel⟩
def q30 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw20,mw1,mw2,mw31,mw4],me86),by decide +kernel⟩
def q31 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw20,mw1,mw32,mw2,mw4],me86),by decide +kernel⟩
def q32 : Closed 5 7 := ⟨([mw3,mw5,mw1,mw2,mw6,mw4,mw46,mw11],me95),by decide +kernel⟩
def q33 : Closed 5 7 := ⟨([mw3,mw5,mw61,mw1,mw2,mw6,mw4,mw11],me95),by decide +kernel⟩
def q34 : Closed 5 7 := ⟨([mw3,mw53,mw5,mw1,mw2,mw6,mw4,mw11],me96),by decide +kernel⟩
def q35 : Closed 5 7 := ⟨([mw3,mw5,mw62,mw1,mw2,mw6,mw4,mw11],me96),by decide +kernel⟩
def q36 : Closed 5 7 := ⟨([mw3,mw1,mw2,mw6,mw4,mw22,mw11],me97),by decide +kernel⟩
def q37 : Closed 5 7 := ⟨([mw3,mw24,mw1,mw2,mw6,mw4,mw11],me98),by decide +kernel⟩
def q38 : Closed 5 7 := ⟨([mw3,mw5,mw20,mw1,mw2,mw6,mw4,mw11],me99),by decide +kernel⟩
def q39 : Closed 5 7 := ⟨([mw0,mw3,mw65,mw5,mw2,mw6,mw4],me100),by decide +kernel⟩
def q40 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw2,mw6,mw4,mw70],me101),by decide +kernel⟩
def q41 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw80,mw2,mw6,mw4],me102),by decide +kernel⟩
def q42 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw81,mw2,mw6,mw4],me103),by decide +kernel⟩
def q43 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw20,mw2,mw15,mw6,mw4],me104),by decide +kernel⟩
def q44 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw118,mw1,mw2,mw4],me105),by decide +kernel⟩
def q45 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw118,mw20,mw1,mw2,mw4],me105),by decide +kernel⟩
def q46 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw144,mw4],me105),by decide +kernel⟩
def q47 : Closed 5 7 := ⟨([mw0,mw124,mw3,mw5,mw1,mw2,mw4],me105),by decide +kernel⟩
def q48 : Closed 5 7 := ⟨([mw0,mw124,mw3,mw5,mw20,mw1,mw2,mw4],me105),by decide +kernel⟩
def q49 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw145,mw1,mw2,mw4],me105),by decide +kernel⟩
def q50 : Closed 5 7 := ⟨([mw3,mw5,mw1,mw2,mw6,mw4,mw97],me106),by decide +kernel⟩
def q51 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw64,mw2,mw6,mw4],me107),by decide +kernel⟩
def q52 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw64,mw20,mw2,mw6,mw4],me107),by decide +kernel⟩
def q53 : Closed 5 7 := ⟨([mw0,mw102,mw3,mw5,mw1,mw2,mw6,mw4],me108),by decide +kernel⟩
def q54 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw6,mw4,mw103],me108),by decide +kernel⟩
def q55 : Closed 5 7 := ⟨([mw0,mw5,mw20,mw1,mw2,mw6,mw4,mw22],me109),by decide +kernel⟩
def q56 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw5,mw20,mw1,mw2,mw6],me110),by decide +kernel⟩
def q57 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw126,mw1,mw2,mw4],me111),by decide +kernel⟩
def q58 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw126,mw1,mw2,mw4,mw22],me111),by decide +kernel⟩
def q59 : Closed 5 7 := ⟨([mw0,mw146,mw3,mw5,mw1,mw2,mw4],me111),by decide +kernel⟩
def q60 : Closed 5 7 := ⟨([mw0,mw146,mw3,mw5,mw1,mw2,mw4,mw22],me111),by decide +kernel⟩
def q61 : Closed 5 7 := ⟨([mw0,mw102,mw3,mw5,mw1,mw2,mw6,mw4],me112),by decide +kernel⟩
def q62 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw109,mw1,mw2,mw6,mw4],me112),by decide +kernel⟩
def q63 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw1,mw2,mw6,mw4,mw22],me113),by decide +kernel⟩
def q64 : Closed 5 7 := ⟨([mw0,mw132,mw3,mw5,mw1,mw2,mw4],me114),by decide +kernel⟩
def q65 : Closed 5 7 := ⟨([mw0,mw132,mw3,mw24,mw5,mw1,mw2,mw4],me114),by decide +kernel⟩
def q66 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw147,mw1,mw2,mw4],me114),by decide +kernel⟩
def q67 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw5,mw147,mw1,mw2,mw4],me114),by decide +kernel⟩
def q68 : Closed 5 7 := ⟨([mw0,mw102,mw3,mw5,mw1,mw2,mw6,mw4],me115),by decide +kernel⟩
def q69 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw6,mw4,mw117],me115),by decide +kernel⟩
def q70 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw118,mw1,mw2,mw4],me116),by decide +kernel⟩
def q71 : Closed 5 7 := ⟨([mw0,mw3,mw119,mw5,mw1,mw2,mw4],me116),by decide +kernel⟩
def q72 : Closed 5 7 := ⟨([mw0,mw3,mw119,mw5,mw1,mw2,mw25,mw4],me116),by decide +kernel⟩
def q73 : Closed 5 7 := ⟨([mw0,mw3,mw120,mw5,mw1,mw2,mw4],me117),by decide +kernel⟩
def q74 : Closed 5 7 := ⟨([mw121,mw0,mw3,mw5,mw1,mw2,mw4],me117),by decide +kernel⟩
def q75 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw122,mw4],me117),by decide +kernel⟩
def q76 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw123,mw2,mw4],me117),by decide +kernel⟩
def q77 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw13,mw2,mw25,mw4],me118),by decide +kernel⟩
def q78 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw2,mw15,mw25,mw4],me119),by decide +kernel⟩
def q79 : Closed 5 7 := ⟨([mw3,mw5,mw1,mw2,mw25,mw4,mw11],me120),by decide +kernel⟩
def q80 : Closed 5 7 := ⟨([mw0,mw5,mw1,mw2,mw25,mw4,mw22],me121),by decide +kernel⟩
def q81 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw5,mw1,mw2,mw25,mw4],me122),by decide +kernel⟩
def q82 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw118,mw1,mw2,mw4,mw8],me116),by decide +kernel⟩
def q83 : Closed 5 7 := ⟨([mw0,mw3,mw119,mw5,mw1,mw2,mw4,mw8],me116),by decide +kernel⟩
def q84 : Closed 5 7 := ⟨([mw0,mw3,mw120,mw5,mw1,mw2,mw4,mw8],me117),by decide +kernel⟩
def q85 : Closed 5 7 := ⟨([mw121,mw0,mw3,mw5,mw1,mw2,mw4,mw8],me117),by decide +kernel⟩
def q86 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw122,mw4,mw8],me117),by decide +kernel⟩
def q87 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw123,mw2,mw4,mw8],me117),by decide +kernel⟩
def q88 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw42,mw1,mw2,mw25,mw4],me123),by decide +kernel⟩
def q89 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw25,mw4,mw46],me124),by decide +kernel⟩
def q90 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw13,mw2,mw25,mw4,mw8],me118),by decide +kernel⟩
def q91 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw2,mw15,mw25,mw4,mw8],me119),by decide +kernel⟩
def q92 : Closed 5 7 := ⟨([mw3,mw5,mw9,mw1,mw2,mw25,mw4,mw8],me125),by decide +kernel⟩
def q93 : Closed 5 7 := ⟨([mw3,mw5,mw1,mw2,mw25,mw4,mw11,mw8],me120),by decide +kernel⟩
def q94 : Closed 5 7 := ⟨([mw0,mw5,mw20,mw1,mw2,mw25,mw4,mw8],me126),by decide +kernel⟩
def q95 : Closed 5 7 := ⟨([mw0,mw5,mw1,mw2,mw25,mw4,mw22,mw8],me121),by decide +kernel⟩
def q96 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw148,mw4],me127),by decide +kernel⟩
def q97 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw150,mw1,mw2,mw4],me128),by decide +kernel⟩
def q98 : Closed 5 7 := ⟨([mw0,mw3,mw152,mw5,mw1,mw2,mw4],me129),by decide +kernel⟩
def q99 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw154],me129),by decide +kernel⟩
def q100 : Closed 5 7 := ⟨([mw40,mw3,mw5,mw1,mw2,mw4,mw11],me120),by decide +kernel⟩
def q101 : Closed 5 7 := ⟨([mw0,mw40,mw5,mw1,mw2,mw4,mw22],me121),by decide +kernel⟩
def q102 : Closed 5 7 := ⟨([mw0,mw40,mw3,mw24,mw5,mw1,mw2,mw4],me122),by decide +kernel⟩
def q103 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw155,mw1,mw2,mw4],me130),by decide +kernel⟩
def q104 : Closed 5 7 := ⟨([mw0,mw3,mw156,mw5,mw1,mw2,mw4],me130),by decide +kernel⟩
def q105 : Closed 5 7 := ⟨([mw0,mw3,mw156,mw5,mw1,mw33,mw2,mw4],me130),by decide +kernel⟩
def q106 : Closed 5 7 := ⟨([mw0,mw3,mw157,mw5,mw1,mw2,mw4],me131),by decide +kernel⟩
def q107 : Closed 5 7 := ⟨([mw158,mw0,mw3,mw5,mw1,mw2,mw4],me131),by decide +kernel⟩
def q108 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw159,mw2,mw4],me131),by decide +kernel⟩
def q109 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw160,mw4],me131),by decide +kernel⟩
def q110 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw17,mw1,mw33,mw4],me132),by decide +kernel⟩
def q111 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw19,mw33,mw4],me133),by decide +kernel⟩
def q112 : Closed 5 7 := ⟨([mw3,mw5,mw1,mw33,mw2,mw4,mw11],me134),by decide +kernel⟩
def q113 : Closed 5 7 := ⟨([mw0,mw5,mw1,mw33,mw2,mw4,mw22],me135),by decide +kernel⟩
def q114 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw5,mw1,mw33,mw2,mw4],me136),by decide +kernel⟩
def q115 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw155,mw1,mw2,mw4,mw8],me130),by decide +kernel⟩
def q116 : Closed 5 7 := ⟨([mw0,mw3,mw156,mw5,mw1,mw2,mw4,mw8],me130),by decide +kernel⟩
def q117 : Closed 5 7 := ⟨([mw0,mw3,mw157,mw5,mw1,mw2,mw4,mw8],me131),by decide +kernel⟩
def q118 : Closed 5 7 := ⟨([mw158,mw0,mw3,mw5,mw1,mw2,mw4,mw8],me131),by decide +kernel⟩
def q119 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw159,mw2,mw4,mw8],me131),by decide +kernel⟩
def q120 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw160,mw4,mw8],me131),by decide +kernel⟩
def q121 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw42,mw1,mw33,mw2,mw4],me137),by decide +kernel⟩
def q122 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw33,mw2,mw4,mw46],me138),by decide +kernel⟩
def q123 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw17,mw1,mw33,mw4,mw8],me132),by decide +kernel⟩
def q124 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw19,mw33,mw4,mw8],me133),by decide +kernel⟩
def q125 : Closed 5 7 := ⟨([mw3,mw5,mw9,mw1,mw33,mw2,mw4,mw8],me139),by decide +kernel⟩
def q126 : Closed 5 7 := ⟨([mw3,mw5,mw1,mw33,mw2,mw4,mw11,mw8],me134),by decide +kernel⟩
def q127 : Closed 5 7 := ⟨([mw0,mw5,mw20,mw1,mw33,mw2,mw4,mw8],me140),by decide +kernel⟩
def q128 : Closed 5 7 := ⟨([mw0,mw5,mw1,mw33,mw2,mw4,mw22,mw8],me135),by decide +kernel⟩
def q129 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw2,mw161,mw4],me141),by decide +kernel⟩
def q130 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw163,mw1,mw2,mw4],me142),by decide +kernel⟩
def q131 : Closed 5 7 := ⟨([mw0,mw3,mw165,mw5,mw1,mw2,mw4],me143),by decide +kernel⟩
def q132 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw167],me143),by decide +kernel⟩
def q133 : Closed 5 7 := ⟨([mw41,mw3,mw5,mw1,mw2,mw4,mw11],me134),by decide +kernel⟩
def q134 : Closed 5 7 := ⟨([mw0,mw41,mw5,mw1,mw2,mw4,mw22],me135),by decide +kernel⟩
def q135 : Closed 5 7 := ⟨([mw0,mw41,mw3,mw24,mw5,mw1,mw2,mw4],me136),by decide +kernel⟩
def q136 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw118,mw1,mw2,mw4],me144),by decide +kernel⟩
def q137 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw118,mw42,mw1,mw2,mw4],me144),by decide +kernel⟩
def q138 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw168,mw4],me144),by decide +kernel⟩
def q139 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw42,mw1,mw2,mw168,mw4],me144),by decide +kernel⟩
def q140 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw155,mw1,mw2,mw4],me145),by decide +kernel⟩
def q141 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw155,mw42,mw1,mw2,mw4],me145),by decide +kernel⟩
def q142 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw169,mw2,mw4],me145),by decide +kernel⟩
def q143 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw42,mw1,mw169,mw2,mw4],me145),by decide +kernel⟩
def q144 : Closed 5 7 := ⟨([mw0,mw3,mw170,mw5,mw1,mw2,mw4],me146),by decide +kernel⟩
def q145 : Closed 5 7 := ⟨([mw0,mw3,mw170,mw5,mw42,mw1,mw2,mw4],me146),by decide +kernel⟩
def q146 : Closed 5 7 := ⟨([mw171,mw0,mw3,mw5,mw1,mw2,mw4],me146),by decide +kernel⟩
def q147 : Closed 5 7 := ⟨([mw171,mw0,mw3,mw5,mw42,mw1,mw2,mw4],me146),by decide +kernel⟩
def q148 : Closed 5 7 := ⟨([mw172,mw0,mw3,mw5,mw1,mw2,mw4],me146),by decide +kernel⟩
def q149 : Closed 5 7 := ⟨([mw172,mw0,mw3,mw5,mw42,mw1,mw2,mw4],me146),by decide +kernel⟩
def q150 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw173],me146),by decide +kernel⟩
def q151 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw42,mw1,mw2,mw4,mw173],me146),by decide +kernel⟩
def q152 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw5,mw42,mw1,mw2],me147),by decide +kernel⟩
def q153 : Closed 5 7 := ⟨([mw3,mw5,mw42,mw1,mw2,mw4,mw11],me148),by decide +kernel⟩
def q154 : Closed 5 7 := ⟨([mw0,mw5,mw42,mw1,mw2,mw4,mw22],me149),by decide +kernel⟩
def q155 : Closed 5 7 := ⟨([mw0,mw3,mw14,mw5,mw42,mw1,mw2,mw4],me150),by decide +kernel⟩
def q156 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw42,mw1,mw2,mw15,mw4],me150),by decide +kernel⟩
def q157 : Closed 5 7 := ⟨([mw0,mw3,mw18,mw5,mw42,mw1,mw2,mw4],me151),by decide +kernel⟩
def q158 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw42,mw1,mw19,mw2,mw4],me151),by decide +kernel⟩
def q159 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw118,mw1,mw2,mw4,mw8],me144),by decide +kernel⟩
def q160 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw168,mw4,mw8],me144),by decide +kernel⟩
def q161 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw155,mw1,mw2,mw4,mw8],me145),by decide +kernel⟩
def q162 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw169,mw2,mw4,mw8],me145),by decide +kernel⟩
def q163 : Closed 5 7 := ⟨([mw0,mw3,mw170,mw5,mw1,mw2,mw4,mw8],me146),by decide +kernel⟩
def q164 : Closed 5 7 := ⟨([mw171,mw0,mw3,mw5,mw1,mw2,mw4,mw8],me146),by decide +kernel⟩
def q165 : Closed 5 7 := ⟨([mw172,mw0,mw3,mw5,mw1,mw2,mw4,mw8],me146),by decide +kernel⟩
def q166 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw173,mw8],me146),by decide +kernel⟩
def q167 : Closed 5 7 := ⟨([mw0,mw3,mw44,mw5,mw42,mw1,mw2,mw4],me152),by decide +kernel⟩
def q168 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw42,mw1,mw2,mw4,mw46],me152),by decide +kernel⟩
def q169 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw5,mw42,mw1,mw2,mw8],me147),by decide +kernel⟩
def q170 : Closed 5 7 := ⟨([mw3,mw5,mw42,mw1,mw2,mw4,mw11,mw8],me148),by decide +kernel⟩
def q171 : Closed 5 7 := ⟨([mw0,mw5,mw42,mw1,mw2,mw4,mw22,mw8],me149),by decide +kernel⟩
def q172 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw174,mw4],me153),by decide +kernel⟩
def q173 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw175,mw2,mw4],me154),by decide +kernel⟩
def q174 : Closed 5 7 := ⟨([mw0,mw3,mw177,mw5,mw1,mw2,mw4],me155),by decide +kernel⟩
def q175 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw179],me155),by decide +kernel⟩
def q176 : Closed 5 7 := ⟨([mw0,mw3,mw43,mw5,mw13,mw1,mw2],me156),by decide +kernel⟩
def q177 : Closed 5 7 := ⟨([mw0,mw3,mw43,mw5,mw17,mw1,mw2],me157),by decide +kernel⟩
def q178 : Closed 5 7 := ⟨([mw0,mw3,mw43,mw23,mw5,mw1,mw2],me147),by decide +kernel⟩
def q179 : Closed 5 7 := ⟨([mw3,mw43,mw5,mw1,mw2,mw4,mw11],me148),by decide +kernel⟩
def q180 : Closed 5 7 := ⟨([mw0,mw43,mw5,mw1,mw2,mw4,mw22],me149),by decide +kernel⟩
def q181 : Closed 5 7 := ⟨([mw0,mw3,mw43,mw14,mw5,mw1,mw2,mw4],me150),by decide +kernel⟩
def q182 : Closed 5 7 := ⟨([mw0,mw3,mw43,mw5,mw1,mw2,mw15,mw4],me150),by decide +kernel⟩
def q183 : Closed 5 7 := ⟨([mw0,mw3,mw43,mw18,mw5,mw1,mw2,mw4],me151),by decide +kernel⟩
def q184 : Closed 5 7 := ⟨([mw0,mw3,mw43,mw5,mw1,mw19,mw2,mw4],me151),by decide +kernel⟩
def q185 : Closed 5 7 := ⟨([mw3,mw44,mw5,mw1,mw2,mw4,mw104],me158),by decide +kernel⟩
def q186 : Closed 5 7 := ⟨([mw0,mw44,mw5,mw1,mw2,mw4,mw57],me159),by decide +kernel⟩
def q187 : Closed 5 7 := ⟨([mw0,mw3,mw120,mw5,mw1,mw2,mw4],me160),by decide +kernel⟩
def q188 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw180,mw4],me160),by decide +kernel⟩
def q189 : Closed 5 7 := ⟨([mw0,mw3,mw157,mw5,mw1,mw2,mw4],me161),by decide +kernel⟩
def q190 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw181,mw2,mw4],me161),by decide +kernel⟩
def q191 : Closed 5 7 := ⟨([mw0,mw3,mw170,mw5,mw1,mw2,mw4],me162),by decide +kernel⟩
def q192 : Closed 5 7 := ⟨([mw0,mw3,mw182,mw5,mw1,mw2,mw4],me162),by decide +kernel⟩
def q193 : Closed 5 7 := ⟨([mw0,mw3,mw182,mw44,mw5,mw1,mw2,mw4],me162),by decide +kernel⟩
def q194 : Closed 5 7 := ⟨([mw3,mw44,mw5,mw1,mw2,mw4,mw11],me163),by decide +kernel⟩
def q195 : Closed 5 7 := ⟨([mw0,mw44,mw5,mw1,mw2,mw4,mw22],me164),by decide +kernel⟩
def q196 : Closed 5 7 := ⟨([mw0,mw3,mw23,mw44,mw1,mw2,mw4],me165),by decide +kernel⟩
def q197 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw44,mw1,mw2,mw4],me165),by decide +kernel⟩
def q198 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw44,mw5,mw1,mw2,mw4],me165),by decide +kernel⟩
def q199 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw46],me166),by decide +kernel⟩
def q200 : Closed 5 7 := ⟨([mw0,mw3,mw44,mw5,mw1,mw2,mw4,mw46],me166),by decide +kernel⟩
def q201 : Closed 5 7 := ⟨([mw3,mw5,mw1,mw2,mw4,mw104,mw8],me158),by decide +kernel⟩
def q202 : Closed 5 7 := ⟨([mw3,mw44,mw5,mw1,mw2,mw4,mw104,mw8],me158),by decide +kernel⟩
def q203 : Closed 5 7 := ⟨([mw0,mw5,mw1,mw2,mw4,mw57,mw8],me159),by decide +kernel⟩
def q204 : Closed 5 7 := ⟨([mw0,mw44,mw5,mw1,mw2,mw4,mw57,mw8],me159),by decide +kernel⟩
def q205 : Closed 5 7 := ⟨([mw0,mw3,mw120,mw5,mw1,mw2,mw4,mw8],me160),by decide +kernel⟩
def q206 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw180,mw4,mw8],me160),by decide +kernel⟩
def q207 : Closed 5 7 := ⟨([mw0,mw3,mw157,mw5,mw1,mw2,mw4,mw8],me161),by decide +kernel⟩
def q208 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw181,mw2,mw4,mw8],me161),by decide +kernel⟩
def q209 : Closed 5 7 := ⟨([mw0,mw3,mw170,mw5,mw1,mw2,mw4,mw8],me162),by decide +kernel⟩
def q210 : Closed 5 7 := ⟨([mw0,mw3,mw182,mw5,mw1,mw2,mw4,mw8],me162),by decide +kernel⟩
def q211 : Closed 5 7 := ⟨([mw3,mw44,mw5,mw1,mw2,mw4,mw11,mw8],me163),by decide +kernel⟩
def q212 : Closed 5 7 := ⟨([mw0,mw44,mw5,mw1,mw2,mw4,mw22,mw8],me164),by decide +kernel⟩
def q213 : Closed 5 7 := ⟨([mw0,mw3,mw23,mw44,mw1,mw2,mw4,mw8],me165),by decide +kernel⟩
def q214 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw44,mw1,mw2,mw4,mw8],me165),by decide +kernel⟩
def q215 : Closed 5 7 := ⟨([mw3,mw44,mw5,mw9,mw1,mw2,mw4,mw8],me167),by decide +kernel⟩
def q216 : Closed 5 7 := ⟨([mw0,mw44,mw5,mw20,mw1,mw2,mw4,mw8],me168),by decide +kernel⟩
def q217 : Closed 5 7 := ⟨([mw0,mw3,mw44,mw5,mw1,mw2,mw4],me166),by decide +kernel⟩
def q218 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw183,mw2,mw4],me169),by decide +kernel⟩
def q219 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw2,mw184,mw4],me169),by decide +kernel⟩
def q220 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw184,mw4],me169),by decide +kernel⟩
def q221 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw185,mw4],me170),by decide +kernel⟩
def q222 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw186,mw4],me170),by decide +kernel⟩
def q223 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw186,mw2,mw4],me170),by decide +kernel⟩
def q224 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw187],me171),by decide +kernel⟩
def q225 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw188,mw1,mw2],me171),by decide +kernel⟩
def q226 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw188,mw1,mw2,mw4],me171),by decide +kernel⟩
def q227 : Closed 5 7 := ⟨([mw45,mw3,mw1,mw2,mw4,mw11],me163),by decide +kernel⟩
def q228 : Closed 5 7 := ⟨([mw45,mw3,mw5,mw1,mw2,mw4,mw11],me163),by decide +kernel⟩
def q229 : Closed 5 7 := ⟨([mw45,mw0,mw1,mw2,mw4,mw22],me164),by decide +kernel⟩
def q230 : Closed 5 7 := ⟨([mw45,mw0,mw5,mw1,mw2,mw4,mw22],me164),by decide +kernel⟩
def q231 : Closed 5 7 := ⟨([mw45,mw0,mw3,mw24,mw5,mw1,mw2,mw4],me165),by decide +kernel⟩
def q232 : Closed 5 7 := ⟨([mw3,mw5,mw106,mw1,mw2,mw4,mw46],me172),by decide +kernel⟩
def q233 : Closed 5 7 := ⟨([mw0,mw5,mw61,mw1,mw2,mw4,mw46],me173),by decide +kernel⟩
def q234 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw122,mw4],me174),by decide +kernel⟩
def q235 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw122,mw4,mw46],me174),by decide +kernel⟩
def q236 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw189,mw1,mw2,mw4],me174),by decide +kernel⟩
def q237 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw189,mw1,mw2,mw4,mw46],me174),by decide +kernel⟩
def q238 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw159,mw2,mw4],me175),by decide +kernel⟩
def q239 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw159,mw2,mw4,mw46],me175),by decide +kernel⟩
def q240 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw190,mw1,mw2,mw4],me175),by decide +kernel⟩
def q241 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw190,mw1,mw2,mw4,mw46],me175),by decide +kernel⟩
def q242 : Closed 5 7 := ⟨([mw191,mw0,mw3,mw5,mw1,mw2],me176),by decide +kernel⟩
def q243 : Closed 5 7 := ⟨([mw191,mw0,mw3,mw5,mw1,mw2,mw46],me176),by decide +kernel⟩
def q244 : Closed 5 7 := ⟨([mw172,mw0,mw3,mw5,mw1,mw2,mw4],me176),by decide +kernel⟩
def q245 : Closed 5 7 := ⟨([mw172,mw0,mw3,mw5,mw1,mw2,mw4,mw46],me176),by decide +kernel⟩
def q246 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw192,mw1,mw2],me176),by decide +kernel⟩
def q247 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw192,mw1,mw2,mw46],me176),by decide +kernel⟩
def q248 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw192,mw1,mw2,mw4],me176),by decide +kernel⟩
def q249 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw192,mw1,mw2,mw4,mw46],me176),by decide +kernel⟩
def q250 : Closed 5 7 := ⟨([mw0,mw3,mw14,mw5,mw1,mw2,mw4,mw46],me177),by decide +kernel⟩
def q251 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw15,mw4,mw46],me177),by decide +kernel⟩
def q252 : Closed 5 7 := ⟨([mw0,mw3,mw18,mw5,mw1,mw2,mw4,mw46],me178),by decide +kernel⟩
def q253 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw19,mw2,mw4,mw46],me178),by decide +kernel⟩
def q254 : Closed 5 7 := ⟨([mw0,mw3,mw23,mw1,mw2,mw4,mw46],me165),by decide +kernel⟩
def q255 : Closed 5 7 := ⟨([mw0,mw3,mw23,mw5,mw1,mw2,mw4,mw46],me165),by decide +kernel⟩
def q256 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw1,mw2,mw4,mw46],me165),by decide +kernel⟩
def q257 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw5,mw1,mw2,mw4,mw46],me165),by decide +kernel⟩
def q258 : Closed 5 7 := ⟨([mw3,mw5,mw9,mw1,mw2,mw4,mw46],me167),by decide +kernel⟩
def q259 : Closed 5 7 := ⟨([mw0,mw5,mw20,mw1,mw2,mw4,mw46],me168),by decide +kernel⟩
def q260 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw13,mw1,mw2,mw4,mw46],me179),by decide +kernel⟩
def q261 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw17,mw1,mw2,mw4,mw46],me180),by decide +kernel⟩
def q262 : Closed 5 7 := ⟨([mw3,mw5,mw106,mw1,mw2,mw4,mw8],me172),by decide +kernel⟩
def q263 : Closed 5 7 := ⟨([mw3,mw5,mw106,mw1,mw2,mw4,mw46,mw8],me172),by decide +kernel⟩
def q264 : Closed 5 7 := ⟨([mw0,mw5,mw61,mw1,mw2,mw4,mw8],me173),by decide +kernel⟩
def q265 : Closed 5 7 := ⟨([mw0,mw5,mw61,mw1,mw2,mw4,mw46,mw8],me173),by decide +kernel⟩
def q266 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw122,mw4,mw8],me174),by decide +kernel⟩
def q267 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw189,mw1,mw2,mw4,mw8],me174),by decide +kernel⟩
def q268 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw159,mw2,mw4,mw8],me175),by decide +kernel⟩
def q269 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw190,mw1,mw2,mw4,mw8],me175),by decide +kernel⟩
def q270 : Closed 5 7 := ⟨([mw191,mw0,mw3,mw5,mw1,mw2,mw8],me176),by decide +kernel⟩
def q271 : Closed 5 7 := ⟨([mw191,mw0,mw3,mw5,mw1,mw2,mw46,mw8],me176),by decide +kernel⟩
def q272 : Closed 5 7 := ⟨([mw172,mw0,mw3,mw5,mw1,mw2,mw4,mw8],me176),by decide +kernel⟩
def q273 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw192,mw1,mw2,mw8],me176),by decide +kernel⟩
def q274 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw192,mw1,mw2,mw46,mw8],me176),by decide +kernel⟩
def q275 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw192,mw1,mw2,mw4,mw8],me176),by decide +kernel⟩
def q276 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw46,mw46],me166),by decide +kernel⟩
def q277 : Closed 5 7 := ⟨([mw3,mw5,mw1,mw2,mw4,mw46,mw11,mw8],me163),by decide +kernel⟩
def q278 : Closed 5 7 := ⟨([mw0,mw5,mw1,mw2,mw4,mw46,mw22,mw8],me164),by decide +kernel⟩
def q279 : Closed 5 7 := ⟨([mw0,mw3,mw23,mw1,mw2,mw4,mw46,mw8],me165),by decide +kernel⟩
def q280 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw1,mw2,mw4,mw46,mw8],me165),by decide +kernel⟩
def q281 : Closed 5 7 := ⟨([mw3,mw5,mw9,mw1,mw2,mw4,mw46,mw8],me167),by decide +kernel⟩
def q282 : Closed 5 7 := ⟨([mw0,mw5,mw20,mw1,mw2,mw4,mw46,mw8],me168),by decide +kernel⟩
def q283 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw193,mw4],me181),by decide +kernel⟩
def q284 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw194,mw2,mw4],me182),by decide +kernel⟩
def q285 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw195,mw1,mw2,mw4],me183),by decide +kernel⟩
def q286 : Closed 5 7 := ⟨([mw0,mw3,mw47,mw14,mw5,mw1,mw2,mw4],me177),by decide +kernel⟩
def q287 : Closed 5 7 := ⟨([mw0,mw3,mw47,mw5,mw1,mw2,mw15,mw4],me177),by decide +kernel⟩
def q288 : Closed 5 7 := ⟨([mw0,mw3,mw47,mw18,mw5,mw1,mw2,mw4],me178),by decide +kernel⟩
def q289 : Closed 5 7 := ⟨([mw0,mw3,mw47,mw5,mw1,mw19,mw2,mw4],me178),by decide +kernel⟩
def q290 : Closed 5 7 := ⟨([mw0,mw3,mw47,mw23,mw5,mw1,mw2,mw4],me165),by decide +kernel⟩
def q291 : Closed 5 7 := ⟨([mw0,mw3,mw47,mw24,mw5,mw1,mw2,mw4],me165),by decide +kernel⟩
def q292 : Closed 5 7 := ⟨([mw3,mw47,mw5,mw9,mw1,mw2,mw4],me167),by decide +kernel⟩
def q293 : Closed 5 7 := ⟨([mw0,mw47,mw5,mw20,mw1,mw2,mw4],me168),by decide +kernel⟩
def q294 : Closed 5 7 := ⟨([mw0,mw3,mw47,mw5,mw13,mw1,mw2,mw4],me179),by decide +kernel⟩
def q295 : Closed 5 7 := ⟨([mw0,mw3,mw47,mw5,mw17,mw1,mw2,mw4],me180),by decide +kernel⟩
def q296 : Closed 5 7 := ⟨([mw3,mw5,mw27,mw9,mw1,mw2,mw4,mw8],me184),by decide +kernel⟩
def q297 : Closed 5 7 := ⟨([mw3,mw5,mw35,mw9,mw1,mw2,mw4,mw8],me185),by decide +kernel⟩
def q298 : Closed 5 7 := ⟨([mw3,mw51,mw5,mw9,mw1,mw2,mw4,mw8],me186),by decide +kernel⟩
def q299 : Closed 5 7 := ⟨([mw3,mw53,mw5,mw1,mw2,mw4,mw8],me186),by decide +kernel⟩
def q300 : Closed 5 7 := ⟨([mw3,mw53,mw5,mw9,mw1,mw2,mw4,mw8],me186),by decide +kernel⟩
def q301 : Closed 5 7 := ⟨([mw3,mw5,mw1,mw2,mw4,mw54,mw8],me186),by decide +kernel⟩
def q302 : Closed 5 7 := ⟨([mw5,mw20,mw9,mw1,mw2,mw8],me187),by decide +kernel⟩
def q303 : Closed 5 7 := ⟨([mw3,mw24,mw5,mw9,mw1,mw2,mw8],me188),by decide +kernel⟩
def q304 : Closed 5 7 := ⟨([mw5,mw9,mw1,mw2,mw4,mw22,mw8],me189),by decide +kernel⟩
def q305 : Closed 5 7 := ⟨([mw3,mw14,mw5,mw9,mw1,mw2,mw4,mw8],me190),by decide +kernel⟩
def q306 : Closed 5 7 := ⟨([mw3,mw5,mw9,mw1,mw2,mw15,mw4,mw8],me190),by decide +kernel⟩
def q307 : Closed 5 7 := ⟨([mw3,mw18,mw5,mw9,mw1,mw2,mw4,mw8],me191),by decide +kernel⟩
def q308 : Closed 5 7 := ⟨([mw3,mw5,mw9,mw1,mw19,mw2,mw4,mw8],me191),by decide +kernel⟩
def q309 : Closed 5 7 := ⟨([mw5,mw61,mw1,mw2,mw4,mw11,mw8],me192),by decide +kernel⟩
def q310 : Closed 5 7 := ⟨([mw3,mw5,mw1,mw2,mw31,mw4,mw11,mw8],me193),by decide +kernel⟩
def q311 : Closed 5 7 := ⟨([mw3,mw5,mw59,mw1,mw2,mw4,mw11,mw8],me193),by decide +kernel⟩
def q312 : Closed 5 7 := ⟨([mw3,mw5,mw1,mw39,mw2,mw4,mw11,mw8],me194),by decide +kernel⟩
def q313 : Closed 5 7 := ⟨([mw3,mw5,mw60,mw1,mw2,mw4,mw11,mw8],me194),by decide +kernel⟩
def q314 : Closed 5 7 := ⟨([mw3,mw53,mw5,mw1,mw2,mw4,mw8],me195),by decide +kernel⟩
def q315 : Closed 5 7 := ⟨([mw3,mw53,mw5,mw1,mw2,mw4,mw11,mw8],me195),by decide +kernel⟩
def q316 : Closed 5 7 := ⟨([mw3,mw5,mw62,mw1,mw2,mw4,mw8],me195),by decide +kernel⟩
def q317 : Closed 5 7 := ⟨([mw3,mw5,mw62,mw1,mw2,mw4,mw11,mw8],me195),by decide +kernel⟩
def q318 : Closed 5 7 := ⟨([mw1,mw2,mw4,mw22,mw11,mw8],me196),by decide +kernel⟩
def q319 : Closed 5 7 := ⟨([mw5,mw1,mw2,mw4,mw22,mw11,mw8],me196),by decide +kernel⟩
def q320 : Closed 5 7 := ⟨([mw3,mw14,mw5,mw1,mw2,mw4,mw11,mw8],me197),by decide +kernel⟩
def q321 : Closed 5 7 := ⟨([mw3,mw5,mw1,mw2,mw15,mw4,mw11,mw8],me197),by decide +kernel⟩
def q322 : Closed 5 7 := ⟨([mw3,mw18,mw5,mw1,mw2,mw4,mw11,mw8],me198),by decide +kernel⟩
def q323 : Closed 5 7 := ⟨([mw3,mw5,mw1,mw19,mw2,mw4,mw11,mw8],me198),by decide +kernel⟩
def q324 : Closed 5 7 := ⟨([mw3,mw23,mw1,mw2,mw4,mw11,mw8],me199),by decide +kernel⟩
def q325 : Closed 5 7 := ⟨([mw3,mw23,mw5,mw1,mw2,mw4,mw11,mw8],me199),by decide +kernel⟩
def q326 : Closed 5 7 := ⟨([mw3,mw24,mw1,mw2,mw4,mw11,mw8],me199),by decide +kernel⟩
def q327 : Closed 5 7 := ⟨([mw3,mw24,mw5,mw1,mw2,mw4,mw11,mw8],me199),by decide +kernel⟩
def q328 : Closed 5 7 := ⟨([mw5,mw20,mw1,mw2,mw4,mw11,mw8],me200),by decide +kernel⟩
def q329 : Closed 5 7 := ⟨([mw3,mw5,mw13,mw1,mw2,mw4,mw11,mw8],me201),by decide +kernel⟩
def q330 : Closed 5 7 := ⟨([mw3,mw5,mw17,mw1,mw2,mw4,mw11,mw8],me202),by decide +kernel⟩
def q331 : Closed 5 7 := ⟨([mw0,mw5,mw64,mw20,mw1,mw2,mw4,mw8],me203),by decide +kernel⟩
def q332 : Closed 5 7 := ⟨([mw0,mw5,mw82,mw20,mw1,mw2,mw4,mw8],me204),by decide +kernel⟩
def q333 : Closed 5 7 := ⟨([mw0,mw100,mw5,mw20,mw1,mw2,mw4,mw8],me205),by decide +kernel⟩
def q334 : Closed 5 7 := ⟨([mw0,mw102,mw5,mw1,mw2,mw4,mw8],me205),by decide +kernel⟩
def q335 : Closed 5 7 := ⟨([mw0,mw102,mw5,mw20,mw1,mw2,mw4,mw8],me205),by decide +kernel⟩
def q336 : Closed 5 7 := ⟨([mw0,mw5,mw1,mw2,mw4,mw103,mw8],me205),by decide +kernel⟩
def q337 : Closed 5 7 := ⟨([mw0,mw24,mw5,mw20,mw1,mw2,mw8],me206),by decide +kernel⟩
def q338 : Closed 5 7 := ⟨([mw0,mw14,mw5,mw20,mw1,mw2,mw4,mw8],me207),by decide +kernel⟩
def q339 : Closed 5 7 := ⟨([mw0,mw5,mw20,mw1,mw2,mw15,mw4,mw8],me207),by decide +kernel⟩
def q340 : Closed 5 7 := ⟨([mw0,mw18,mw5,mw20,mw1,mw2,mw4,mw8],me208),by decide +kernel⟩
def q341 : Closed 5 7 := ⟨([mw0,mw5,mw20,mw1,mw19,mw2,mw4,mw8],me208),by decide +kernel⟩
def q342 : Closed 5 7 := ⟨([mw5,mw106,mw1,mw2,mw4,mw22,mw8],me209),by decide +kernel⟩
def q343 : Closed 5 7 := ⟨([mw0,mw5,mw1,mw2,mw68,mw4,mw22,mw8],me210),by decide +kernel⟩
def q344 : Closed 5 7 := ⟨([mw0,mw5,mw107,mw1,mw2,mw4,mw22,mw8],me210),by decide +kernel⟩
def q345 : Closed 5 7 := ⟨([mw0,mw5,mw1,mw84,mw2,mw4,mw22,mw8],me211),by decide +kernel⟩
def q346 : Closed 5 7 := ⟨([mw0,mw5,mw108,mw1,mw2,mw4,mw22,mw8],me211),by decide +kernel⟩
def q347 : Closed 5 7 := ⟨([mw0,mw102,mw5,mw1,mw2,mw4,mw8],me212),by decide +kernel⟩
def q348 : Closed 5 7 := ⟨([mw0,mw102,mw5,mw1,mw2,mw4,mw22,mw8],me212),by decide +kernel⟩
def q349 : Closed 5 7 := ⟨([mw0,mw5,mw109,mw1,mw2,mw4,mw8],me212),by decide +kernel⟩
def q350 : Closed 5 7 := ⟨([mw0,mw5,mw109,mw1,mw2,mw4,mw22,mw8],me212),by decide +kernel⟩
def q351 : Closed 5 7 := ⟨([mw0,mw14,mw5,mw1,mw2,mw4,mw22,mw8],me213),by decide +kernel⟩
def q352 : Closed 5 7 := ⟨([mw0,mw5,mw1,mw2,mw15,mw4,mw22,mw8],me213),by decide +kernel⟩
def q353 : Closed 5 7 := ⟨([mw0,mw18,mw5,mw1,mw2,mw4,mw22,mw8],me214),by decide +kernel⟩
def q354 : Closed 5 7 := ⟨([mw0,mw5,mw1,mw19,mw2,mw4,mw22,mw8],me214),by decide +kernel⟩
def q355 : Closed 5 7 := ⟨([mw0,mw23,mw1,mw2,mw4,mw22,mw8],me215),by decide +kernel⟩
def q356 : Closed 5 7 := ⟨([mw0,mw23,mw5,mw1,mw2,mw4,mw22,mw8],me215),by decide +kernel⟩
def q357 : Closed 5 7 := ⟨([mw0,mw24,mw1,mw2,mw4,mw22,mw8],me215),by decide +kernel⟩
def q358 : Closed 5 7 := ⟨([mw0,mw24,mw5,mw1,mw2,mw4,mw22,mw8],me215),by decide +kernel⟩
def q359 : Closed 5 7 := ⟨([mw0,mw5,mw13,mw1,mw2,mw4,mw22,mw8],me216),by decide +kernel⟩
def q360 : Closed 5 7 := ⟨([mw0,mw5,mw17,mw1,mw2,mw4,mw22,mw8],me217),by decide +kernel⟩
def q361 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw118,mw1,mw2,mw4,mw8],me105),by decide +kernel⟩
def q362 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw196],me105),by decide +kernel⟩
def q363 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw196,mw8],me105),by decide +kernel⟩
def q364 : Closed 5 7 := ⟨([mw0,mw149,mw3,mw5,mw1,mw2,mw4],me105),by decide +kernel⟩
def q365 : Closed 5 7 := ⟨([mw0,mw197,mw3,mw5,mw1,mw2,mw4],me105),by decide +kernel⟩
def q366 : Closed 5 7 := ⟨([mw0,mw3,mw71,mw5,mw1,mw2,mw4,mw8],me218),by decide +kernel⟩
def q367 : Closed 5 7 := ⟨([mw72,mw0,mw3,mw5,mw1,mw2,mw4,mw8],me218),by decide +kernel⟩
def q368 : Closed 5 7 := ⟨([mw0,mw73,mw3,mw5,mw1,mw2,mw4,mw8],me218),by decide +kernel⟩
def q369 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw74,mw8],me218),by decide +kernel⟩
def q370 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw13,mw2,mw15,mw4,mw8],me219),by decide +kernel⟩
def q371 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw5,mw13,mw1,mw2,mw8],me220),by decide +kernel⟩
def q372 : Closed 5 7 := ⟨([mw0,mw3,mw14,mw5,mw2,mw15,mw4,mw8],me221),by decide +kernel⟩
def q373 : Closed 5 7 := ⟨([mw0,mw3,mw120,mw5,mw1,mw2,mw4],me222),by decide +kernel⟩
def q374 : Closed 5 7 := ⟨([mw0,mw3,mw120,mw5,mw1,mw2,mw4,mw8],me222),by decide +kernel⟩
def q375 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw198],me222),by decide +kernel⟩
def q376 : Closed 5 7 := ⟨([mw0,mw3,mw14,mw5,mw1,mw2,mw4,mw198],me222),by decide +kernel⟩
def q377 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw198,mw8],me222),by decide +kernel⟩
def q378 : Closed 5 7 := ⟨([mw151,mw0,mw3,mw5,mw1,mw2,mw4],me222),by decide +kernel⟩
def q379 : Closed 5 7 := ⟨([mw0,mw3,mw199,mw5,mw1,mw2,mw4],me222),by decide +kernel⟩
def q380 : Closed 5 7 := ⟨([mw0,mw3,mw199,mw14,mw5,mw1,mw2,mw4],me222),by decide +kernel⟩
def q381 : Closed 5 7 := ⟨([mw3,mw5,mw1,mw2,mw4,mw75,mw8],me223),by decide +kernel⟩
def q382 : Closed 5 7 := ⟨([mw3,mw14,mw5,mw1,mw2,mw4,mw75,mw8],me223),by decide +kernel⟩
def q383 : Closed 5 7 := ⟨([mw0,mw5,mw1,mw2,mw4,mw76,mw8],me224),by decide +kernel⟩
def q384 : Closed 5 7 := ⟨([mw0,mw14,mw5,mw1,mw2,mw4,mw76,mw8],me224),by decide +kernel⟩
def q385 : Closed 5 7 := ⟨([mw0,mw3,mw71,mw5,mw1,mw2,mw4,mw8],me225),by decide +kernel⟩
def q386 : Closed 5 7 := ⟨([mw0,mw3,mw77,mw5,mw1,mw2,mw4,mw8],me225),by decide +kernel⟩
def q387 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw122,mw4],me226),by decide +kernel⟩
def q388 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw122,mw4,mw8],me226),by decide +kernel⟩
def q389 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw200,mw2,mw4],me226),by decide +kernel⟩
def q390 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw200,mw2,mw15,mw4],me226),by decide +kernel⟩
def q391 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw200,mw2,mw4,mw8],me226),by decide +kernel⟩
def q392 : Closed 5 7 := ⟨([mw0,mw153,mw3,mw5,mw1,mw2,mw4],me226),by decide +kernel⟩
def q393 : Closed 5 7 := ⟨([mw0,mw201,mw3,mw5,mw1,mw2,mw4],me226),by decide +kernel⟩
def q394 : Closed 5 7 := ⟨([mw0,mw201,mw3,mw5,mw1,mw2,mw15,mw4],me226),by decide +kernel⟩
def q395 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw79,mw4,mw8],me227),by decide +kernel⟩
def q396 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw79,mw15,mw4,mw8],me227),by decide +kernel⟩
def q397 : Closed 5 7 := ⟨([mw0,mw73,mw3,mw5,mw1,mw2,mw4,mw8],me228),by decide +kernel⟩
def q398 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw81,mw1,mw2,mw4,mw8],me228),by decide +kernel⟩
def q399 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw155,mw1,mw2,mw4],me229),by decide +kernel⟩
def q400 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw155,mw1,mw2,mw4,mw8],me229),by decide +kernel⟩
def q401 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw202],me229),by decide +kernel⟩
def q402 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw202,mw8],me229),by decide +kernel⟩
def q403 : Closed 5 7 := ⟨([mw0,mw162,mw3,mw5,mw1,mw2,mw4],me229),by decide +kernel⟩
def q404 : Closed 5 7 := ⟨([mw0,mw203,mw3,mw5,mw1,mw2,mw4],me229),by decide +kernel⟩
def q405 : Closed 5 7 := ⟨([mw0,mw3,mw86,mw5,mw1,mw2,mw4,mw8],me230),by decide +kernel⟩
def q406 : Closed 5 7 := ⟨([mw87,mw0,mw3,mw5,mw1,mw2,mw4,mw8],me230),by decide +kernel⟩
def q407 : Closed 5 7 := ⟨([mw0,mw88,mw3,mw5,mw1,mw2,mw4,mw8],me230),by decide +kernel⟩
def q408 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw89,mw8],me230),by decide +kernel⟩
def q409 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw17,mw1,mw19,mw4,mw8],me231),by decide +kernel⟩
def q410 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw5,mw17,mw1,mw2,mw8],me232),by decide +kernel⟩
def q411 : Closed 5 7 := ⟨([mw0,mw3,mw18,mw5,mw1,mw19,mw4,mw8],me233),by decide +kernel⟩
def q412 : Closed 5 7 := ⟨([mw0,mw3,mw157,mw5,mw1,mw2,mw4],me234),by decide +kernel⟩
def q413 : Closed 5 7 := ⟨([mw0,mw3,mw157,mw5,mw1,mw2,mw4,mw8],me234),by decide +kernel⟩
def q414 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw204],me234),by decide +kernel⟩
def q415 : Closed 5 7 := ⟨([mw0,mw3,mw18,mw5,mw1,mw2,mw4,mw204],me234),by decide +kernel⟩
def q416 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw204,mw8],me234),by decide +kernel⟩
def q417 : Closed 5 7 := ⟨([mw164,mw0,mw3,mw5,mw1,mw2,mw4],me234),by decide +kernel⟩
def q418 : Closed 5 7 := ⟨([mw0,mw3,mw205,mw5,mw1,mw2,mw4],me234),by decide +kernel⟩
def q419 : Closed 5 7 := ⟨([mw0,mw3,mw205,mw18,mw5,mw1,mw2,mw4],me234),by decide +kernel⟩
def q420 : Closed 5 7 := ⟨([mw3,mw5,mw1,mw2,mw4,mw90,mw8],me235),by decide +kernel⟩
def q421 : Closed 5 7 := ⟨([mw3,mw18,mw5,mw1,mw2,mw4,mw90,mw8],me235),by decide +kernel⟩
def q422 : Closed 5 7 := ⟨([mw0,mw5,mw1,mw2,mw4,mw91,mw8],me236),by decide +kernel⟩
def q423 : Closed 5 7 := ⟨([mw0,mw18,mw5,mw1,mw2,mw4,mw91,mw8],me236),by decide +kernel⟩
def q424 : Closed 5 7 := ⟨([mw0,mw3,mw86,mw5,mw1,mw2,mw4,mw8],me237),by decide +kernel⟩
def q425 : Closed 5 7 := ⟨([mw0,mw3,mw92,mw5,mw1,mw2,mw4,mw8],me237),by decide +kernel⟩
def q426 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw159,mw2,mw4],me238),by decide +kernel⟩
def q427 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw159,mw2,mw4,mw8],me238),by decide +kernel⟩
def q428 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw206,mw4],me238),by decide +kernel⟩
def q429 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw19,mw2,mw206,mw4],me238),by decide +kernel⟩
def q430 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw206,mw4,mw8],me238),by decide +kernel⟩
def q431 : Closed 5 7 := ⟨([mw0,mw166,mw3,mw5,mw1,mw2,mw4],me238),by decide +kernel⟩
def q432 : Closed 5 7 := ⟨([mw0,mw207,mw3,mw5,mw1,mw2,mw4],me238),by decide +kernel⟩
def q433 : Closed 5 7 := ⟨([mw0,mw207,mw3,mw5,mw1,mw19,mw2,mw4],me238),by decide +kernel⟩
def q434 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw2,mw94,mw4,mw8],me239),by decide +kernel⟩
def q435 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw19,mw2,mw94,mw4,mw8],me239),by decide +kernel⟩
def q436 : Closed 5 7 := ⟨([mw0,mw88,mw3,mw5,mw1,mw2,mw4,mw8],me240),by decide +kernel⟩
def q437 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw96,mw1,mw2,mw4,mw8],me240),by decide +kernel⟩
def q438 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw23,mw5,mw1,mw2,mw8],me241),by decide +kernel⟩
def q439 : Closed 5 7 := ⟨([mw0,mw3,mw170,mw5,mw1,mw2,mw4],me242),by decide +kernel⟩
def q440 : Closed 5 7 := ⟨([mw0,mw3,mw170,mw5,mw1,mw2,mw4,mw8],me242),by decide +kernel⟩
def q441 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw208],me242),by decide +kernel⟩
def q442 : Closed 5 7 := ⟨([mw0,mw3,mw23,mw5,mw1,mw2,mw4,mw208],me242),by decide +kernel⟩
def q443 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw208,mw8],me242),by decide +kernel⟩
def q444 : Closed 5 7 := ⟨([mw176,mw0,mw3,mw5,mw1,mw2,mw4],me242),by decide +kernel⟩
def q445 : Closed 5 7 := ⟨([mw0,mw3,mw209,mw5,mw1,mw2,mw4],me242),by decide +kernel⟩
def q446 : Closed 5 7 := ⟨([mw0,mw3,mw209,mw23,mw5,mw1,mw2,mw4],me242),by decide +kernel⟩
def q447 : Closed 5 7 := ⟨([mw3,mw5,mw1,mw2,mw4,mw110,mw8],me243),by decide +kernel⟩
def q448 : Closed 5 7 := ⟨([mw3,mw23,mw5,mw1,mw2,mw4,mw110,mw8],me243),by decide +kernel⟩
def q449 : Closed 5 7 := ⟨([mw0,mw5,mw1,mw2,mw4,mw113,mw8],me244),by decide +kernel⟩
def q450 : Closed 5 7 := ⟨([mw0,mw23,mw5,mw1,mw2,mw4,mw113,mw8],me244),by decide +kernel⟩
def q451 : Closed 5 7 := ⟨([mw0,mw3,mw71,mw5,mw1,mw2,mw4,mw8],me245),by decide +kernel⟩
def q452 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw111,mw4,mw8],me245),by decide +kernel⟩
def q453 : Closed 5 7 := ⟨([mw0,mw3,mw86,mw5,mw1,mw2,mw4,mw8],me246),by decide +kernel⟩
def q454 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw112,mw2,mw4,mw8],me246),by decide +kernel⟩
def q455 : Closed 5 7 := ⟨([mw172,mw0,mw3,mw5,mw1,mw2,mw4],me247),by decide +kernel⟩
def q456 : Closed 5 7 := ⟨([mw172,mw0,mw3,mw24,mw5,mw1,mw2,mw4],me247),by decide +kernel⟩
def q457 : Closed 5 7 := ⟨([mw172,mw0,mw3,mw5,mw1,mw2,mw4,mw8],me247),by decide +kernel⟩
def q458 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw210],me247),by decide +kernel⟩
def q459 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw5,mw1,mw2,mw4,mw210],me247),by decide +kernel⟩
def q460 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw210,mw8],me247),by decide +kernel⟩
def q461 : Closed 5 7 := ⟨([mw0,mw3,mw178,mw5,mw1,mw2,mw4],me247),by decide +kernel⟩
def q462 : Closed 5 7 := ⟨([mw0,mw3,mw178,mw24,mw5,mw1,mw2,mw4],me247),by decide +kernel⟩
def q463 : Closed 5 7 := ⟨([mw211,mw0,mw3,mw5,mw1,mw2,mw4],me247),by decide +kernel⟩
def q464 : Closed 5 7 := ⟨([mw211,mw0,mw3,mw24,mw5,mw1,mw2,mw4],me247),by decide +kernel⟩
def q465 : Closed 5 7 := ⟨([mw3,mw53,mw5,mw1,mw2,mw4,mw8],me248),by decide +kernel⟩
def q466 : Closed 5 7 := ⟨([mw3,mw53,mw24,mw5,mw1,mw2,mw4,mw8],me248),by decide +kernel⟩
def q467 : Closed 5 7 := ⟨([mw0,mw102,mw5,mw1,mw2,mw4,mw8],me249),by decide +kernel⟩
def q468 : Closed 5 7 := ⟨([mw0,mw102,mw24,mw5,mw1,mw2,mw4,mw8],me249),by decide +kernel⟩
def q469 : Closed 5 7 := ⟨([mw0,mw73,mw3,mw5,mw1,mw2,mw4,mw8],me250),by decide +kernel⟩
def q470 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw115,mw4,mw8],me250),by decide +kernel⟩
def q471 : Closed 5 7 := ⟨([mw0,mw88,mw3,mw5,mw1,mw2,mw4,mw8],me251),by decide +kernel⟩
def q472 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw116,mw2,mw4,mw8],me251),by decide +kernel⟩
def q473 : Closed 5 7 := ⟨([mw3,mw10,mw5,mw1,mw2,mw4,mw46,mw11],me252),by decide +kernel⟩
def q474 : Closed 5 7 := ⟨([mw3,mw10,mw5,mw61,mw1,mw2,mw4,mw11],me252),by decide +kernel⟩
def q475 : Closed 5 7 := ⟨([mw3,mw53,mw10,mw5,mw1,mw2,mw4,mw11],me253),by decide +kernel⟩
def q476 : Closed 5 7 := ⟨([mw3,mw10,mw5,mw62,mw1,mw2,mw4,mw11],me253),by decide +kernel⟩
def q477 : Closed 5 7 := ⟨([mw3,mw5,mw1,mw2,mw4,mw57,mw11],me254),by decide +kernel⟩
def q478 : Closed 5 7 := ⟨([mw3,mw58,mw5,mw1,mw2,mw4,mw11],me255),by decide +kernel⟩
def q479 : Closed 5 7 := ⟨([mw3,mw10,mw1,mw2,mw4,mw22,mw11],me256),by decide +kernel⟩
def q480 : Closed 5 7 := ⟨([mw3,mw24,mw10,mw1,mw2,mw4,mw11],me257),by decide +kernel⟩
def q481 : Closed 5 7 := ⟨([mw3,mw10,mw5,mw20,mw1,mw2,mw4,mw11],me258),by decide +kernel⟩
def q482 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw134],me259),by decide +kernel⟩
def q483 : Closed 5 7 := ⟨([mw0,mw3,mw135,mw5,mw1,mw2,mw4],me260),by decide +kernel⟩
def q484 : Closed 5 7 := ⟨([mw0,mw3,mw29,mw5,mw20,mw1,mw2,mw4],me261),by decide +kernel⟩
def q485 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw212,mw4],me262),by decide +kernel⟩
def q486 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw213,mw2,mw4],me263),by decide +kernel⟩
def q487 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw214,mw1,mw2,mw4],me264),by decide +kernel⟩
def q488 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw20,mw1,mw2,mw55,mw4],me261),by decide +kernel⟩
def q489 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw215],me265),by decide +kernel⟩
def q490 : Closed 5 7 := ⟨([mw0,mw3,mw216,mw5,mw1,mw2,mw4],me266),by decide +kernel⟩
def q491 : Closed 5 7 := ⟨([mw0,mw3,mw37,mw5,mw20,mw1,mw2,mw4],me267),by decide +kernel⟩
def q492 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw2,mw217,mw4],me268),by decide +kernel⟩
def q493 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw218,mw4],me269),by decide +kernel⟩
def q494 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw219,mw1,mw2,mw4],me270),by decide +kernel⟩
def q495 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw20,mw1,mw56,mw2,mw4],me267),by decide +kernel⟩
def q496 : Closed 5 7 := ⟨([mw0,mw3,mw182,mw5,mw1,mw2,mw4],me271),by decide +kernel⟩
def q497 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw44,mw1,mw2,mw4],me272),by decide +kernel⟩
def q498 : Closed 5 7 := ⟨([mw0,mw220,mw3,mw5,mw1,mw2,mw4],me273),by decide +kernel⟩
def q499 : Closed 5 7 := ⟨([mw0,mw220,mw3,mw5,mw1,mw2,mw4,mw57],me273),by decide +kernel⟩
def q500 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw221,mw1,mw2,mw4],me273),by decide +kernel⟩
def q501 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw221,mw1,mw2,mw4,mw57],me273),by decide +kernel⟩
def q502 : Closed 5 7 := ⟨([mw0,mw5,mw20,mw1,mw2,mw4,mw57],me274),by decide +kernel⟩
def q503 : Closed 5 7 := ⟨([mw0,mw3,mw23,mw1,mw2,mw4,mw57],me272),by decide +kernel⟩
def q504 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw1,mw2,mw4,mw57],me272),by decide +kernel⟩
def q505 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw5,mw1,mw2,mw4,mw57],me272),by decide +kernel⟩
def q506 : Closed 5 7 := ⟨([mw0,mw220,mw3,mw10,mw5,mw1,mw2,mw4],me273),by decide +kernel⟩
def q507 : Closed 5 7 := ⟨([mw0,mw3,mw10,mw5,mw221,mw1,mw2,mw4],me273),by decide +kernel⟩
def q508 : Closed 5 7 := ⟨([mw0,mw3,mw58,mw5,mw1,mw2,mw4,mw57],me275),by decide +kernel⟩
def q509 : Closed 5 7 := ⟨([mw0,mw10,mw5,mw20,mw1,mw2,mw4,mw57],me274),by decide +kernel⟩
def q510 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw10,mw1,mw2,mw4,mw57],me272),by decide +kernel⟩
def q511 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw222],me276),by decide +kernel⟩
def q512 : Closed 5 7 := ⟨([mw0,mw3,mw51,mw1,mw2,mw4,mw22],me272),by decide +kernel⟩
def q513 : Closed 5 7 := ⟨([mw0,mw220,mw3,mw5,mw1,mw2,mw4],me277),by decide +kernel⟩
def q514 : Closed 5 7 := ⟨([mw0,mw220,mw3,mw58,mw5,mw1,mw2,mw4],me277),by decide +kernel⟩
def q515 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw223],me277),by decide +kernel⟩
def q516 : Closed 5 7 := ⟨([mw0,mw3,mw58,mw5,mw1,mw2,mw4,mw223],me277),by decide +kernel⟩
def q517 : Closed 5 7 := ⟨([mw0,mw3,mw58,mw5,mw20,mw1,mw2],me278),by decide +kernel⟩
def q518 : Closed 5 7 := ⟨([mw0,mw3,mw58,mw21,mw1,mw2,mw4],me272),by decide +kernel⟩
def q519 : Closed 5 7 := ⟨([mw0,mw3,mw58,mw1,mw2,mw4,mw22],me272),by decide +kernel⟩
def q520 : Closed 5 7 := ⟨([mw0,mw3,mw58,mw5,mw1,mw2,mw4,mw22],me272),by decide +kernel⟩
def q521 : Closed 5 7 := ⟨([mw0,mw220,mw3,mw10,mw5,mw1,mw2,mw4],me277),by decide +kernel⟩
def q522 : Closed 5 7 := ⟨([mw0,mw3,mw10,mw5,mw1,mw2,mw4,mw223],me277),by decide +kernel⟩
def q523 : Closed 5 7 := ⟨([mw0,mw3,mw58,mw10,mw5,mw20,mw1,mw2],me278),by decide +kernel⟩
def q524 : Closed 5 7 := ⟨([mw0,mw3,mw58,mw10,mw1,mw2,mw4,mw22],me272),by decide +kernel⟩
def q525 : Closed 5 7 := ⟨([mw0,mw3,mw105,mw10,mw1,mw2,mw4],me279),by decide +kernel⟩
def q526 : Closed 5 7 := ⟨([mw0,mw102,mw3,mw10,mw1,mw2,mw4],me280),by decide +kernel⟩
def q527 : Closed 5 7 := ⟨([mw0,mw102,mw3,mw10,mw1,mw2,mw4,mw22],me280),by decide +kernel⟩
def q528 : Closed 5 7 := ⟨([mw0,mw3,mw10,mw109,mw1,mw2,mw4],me280),by decide +kernel⟩
def q529 : Closed 5 7 := ⟨([mw0,mw3,mw10,mw109,mw1,mw2,mw4,mw22],me280),by decide +kernel⟩
def q530 : Closed 5 7 := ⟨([mw0,mw10,mw20,mw1,mw2,mw4,mw22],me281),by decide +kernel⟩
def q531 : Closed 5 7 := ⟨([mw0,mw102,mw3,mw10,mw5,mw1,mw2,mw4],me280),by decide +kernel⟩
def q532 : Closed 5 7 := ⟨([mw0,mw3,mw10,mw5,mw109,mw1,mw2,mw4],me280),by decide +kernel⟩
def q533 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw10,mw1,mw2,mw4,mw22],me282),by decide +kernel⟩
def q534 : Closed 5 7 := ⟨([mw0,mw10,mw5,mw20,mw1,mw2,mw4,mw22],me281),by decide +kernel⟩
def q535 : Closed 5 7 := ⟨([mw0,mw3,mw10,mw1,mw2,mw4,mw113],me283),by decide +kernel⟩
def q536 : Closed 5 7 := ⟨([mw0,mw102,mw3,mw10,mw1,mw2,mw4],me284),by decide +kernel⟩
def q537 : Closed 5 7 := ⟨([mw0,mw102,mw3,mw24,mw10,mw1,mw2,mw4],me284),by decide +kernel⟩
def q538 : Closed 5 7 := ⟨([mw0,mw3,mw10,mw1,mw2,mw4,mw117],me284),by decide +kernel⟩
def q539 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw10,mw1,mw2,mw4,mw117],me284),by decide +kernel⟩
def q540 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw10,mw20,mw1,mw2],me285),by decide +kernel⟩
def q541 : Closed 5 7 := ⟨([mw0,mw102,mw3,mw10,mw5,mw1,mw2,mw4],me284),by decide +kernel⟩
def q542 : Closed 5 7 := ⟨([mw0,mw3,mw10,mw5,mw1,mw2,mw4,mw117],me284),by decide +kernel⟩
def q543 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw10,mw5,mw20,mw1,mw2],me285),by decide +kernel⟩
def q544 : Closed 5 7 := ⟨([mw0,mw3,mw170,mw5,mw20,mw1,mw2,mw4],me242),by decide +kernel⟩
def q545 : Closed 5 7 := ⟨([mw224,mw0,mw3,mw5,mw1,mw2,mw4],me242),by decide +kernel⟩
def q546 : Closed 5 7 := ⟨([mw0,mw220,mw3,mw5,mw1,mw2,mw4],me242),by decide +kernel⟩
def q547 : Closed 5 7 := ⟨([mw0,mw220,mw3,mw5,mw20,mw1,mw2,mw4],me242),by decide +kernel⟩
def q548 : Closed 5 7 := ⟨([mw0,mw220,mw3,mw10,mw5,mw1,mw2,mw4],me242),by decide +kernel⟩
def q549 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw225],me242),by decide +kernel⟩
def q550 : Closed 5 7 := ⟨([mw0,mw3,mw10,mw5,mw1,mw2,mw4,mw225],me242),by decide +kernel⟩
def q551 : Closed 5 7 := ⟨([mw3,mw10,mw5,mw1,mw2,mw4,mw97],me286),by decide +kernel⟩
def q552 : Closed 5 7 := ⟨([mw0,mw3,mw100,mw10,mw1,mw2,mw4],me287),by decide +kernel⟩
def q553 : Closed 5 7 := ⟨([mw0,mw3,mw100,mw10,mw20,mw1,mw2,mw4],me287),by decide +kernel⟩
def q554 : Closed 5 7 := ⟨([mw0,mw102,mw3,mw10,mw1,mw2,mw4],me287),by decide +kernel⟩
def q555 : Closed 5 7 := ⟨([mw0,mw102,mw3,mw10,mw20,mw1,mw2,mw4],me287),by decide +kernel⟩
def q556 : Closed 5 7 := ⟨([mw0,mw102,mw3,mw10,mw5,mw1,mw2,mw4],me287),by decide +kernel⟩
def q557 : Closed 5 7 := ⟨([mw0,mw3,mw10,mw5,mw1,mw2,mw4,mw103],me287),by decide +kernel⟩
def q558 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw141,mw4],me288),by decide +kernel⟩
def q559 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw142,mw2,mw4],me289),by decide +kernel⟩
def q560 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw143,mw1,mw2,mw4],me290),by decide +kernel⟩
def q561 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw20,mw1,mw2,mw31,mw4],me291),by decide +kernel⟩
def q562 : Closed 5 7 := ⟨([mw3,mw5,mw1,mw78,mw2,mw4,mw11],me292),by decide +kernel⟩
def q563 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw141,mw4,mw11],me288),by decide +kernel⟩
def q564 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw142,mw2,mw4,mw11],me289),by decide +kernel⟩
def q565 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw143,mw1,mw2,mw4,mw11],me290),by decide +kernel⟩
def q566 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw31,mw4,mw46],me293),by decide +kernel⟩
def q567 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw61,mw1,mw2,mw31,mw4],me293),by decide +kernel⟩
def q568 : Closed 5 7 := ⟨([mw0,mw3,mw53,mw5,mw1,mw2,mw31,mw4],me294),by decide +kernel⟩
def q569 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw62,mw1,mw2,mw31,mw4],me294),by decide +kernel⟩
def q570 : Closed 5 7 := ⟨([mw3,mw5,mw9,mw1,mw2,mw31,mw4,mw11],me295),by decide +kernel⟩
def q571 : Closed 5 7 := ⟨([mw0,mw3,mw1,mw2,mw31,mw4,mw22,mw11],me296),by decide +kernel⟩
def q572 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw1,mw2,mw31,mw4,mw11],me297),by decide +kernel⟩
def q573 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw227],me298),by decide +kernel⟩
def q574 : Closed 5 7 := ⟨([mw0,mw3,mw229,mw5,mw1,mw2,mw4],me299),by decide +kernel⟩
def q575 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw59,mw20,mw1,mw2,mw4],me291),by decide +kernel⟩
def q576 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw227,mw11],me298),by decide +kernel⟩
def q577 : Closed 5 7 := ⟨([mw0,mw3,mw229,mw5,mw1,mw2,mw4,mw11],me299),by decide +kernel⟩
def q578 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw59,mw1,mw2,mw4,mw46],me293),by decide +kernel⟩
def q579 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw59,mw61,mw1,mw2,mw4],me293),by decide +kernel⟩
def q580 : Closed 5 7 := ⟨([mw0,mw3,mw53,mw5,mw59,mw1,mw2,mw4],me294),by decide +kernel⟩
def q581 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw59,mw62,mw1,mw2,mw4],me294),by decide +kernel⟩
def q582 : Closed 5 7 := ⟨([mw3,mw5,mw59,mw9,mw1,mw2,mw4,mw11],me295),by decide +kernel⟩
def q583 : Closed 5 7 := ⟨([mw0,mw3,mw59,mw1,mw2,mw4,mw22,mw11],me296),by decide +kernel⟩
def q584 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw59,mw1,mw2,mw4,mw11],me297),by decide +kernel⟩
def q585 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw2,mw230,mw4],me300),by decide +kernel⟩
def q586 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw231,mw4],me301),by decide +kernel⟩
def q587 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw233,mw1,mw2,mw4],me302),by decide +kernel⟩
def q588 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw20,mw1,mw39,mw2,mw4],me303),by decide +kernel⟩
def q589 : Closed 5 7 := ⟨([mw3,mw5,mw1,mw2,mw93,mw4,mw11],me304),by decide +kernel⟩
def q590 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw2,mw230,mw4,mw11],me300),by decide +kernel⟩
def q591 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw231,mw4,mw11],me301),by decide +kernel⟩
def q592 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw233,mw1,mw2,mw4,mw11],me302),by decide +kernel⟩
def q593 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw39,mw2,mw4,mw46],me305),by decide +kernel⟩
def q594 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw61,mw1,mw39,mw2,mw4],me305),by decide +kernel⟩
def q595 : Closed 5 7 := ⟨([mw0,mw3,mw53,mw5,mw1,mw39,mw2,mw4],me306),by decide +kernel⟩
def q596 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw62,mw1,mw39,mw2,mw4],me306),by decide +kernel⟩
def q597 : Closed 5 7 := ⟨([mw3,mw5,mw9,mw1,mw39,mw2,mw4,mw11],me307),by decide +kernel⟩
def q598 : Closed 5 7 := ⟨([mw0,mw3,mw1,mw39,mw2,mw4,mw22,mw11],me308),by decide +kernel⟩
def q599 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw1,mw39,mw2,mw4,mw11],me309),by decide +kernel⟩
def q600 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw235],me310),by decide +kernel⟩
def q601 : Closed 5 7 := ⟨([mw0,mw3,mw237,mw5,mw1,mw2,mw4],me311),by decide +kernel⟩
def q602 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw60,mw20,mw1,mw2,mw4],me303),by decide +kernel⟩
def q603 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw235,mw11],me310),by decide +kernel⟩
def q604 : Closed 5 7 := ⟨([mw0,mw3,mw237,mw5,mw1,mw2,mw4,mw11],me311),by decide +kernel⟩
def q605 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw60,mw1,mw2,mw4,mw46],me305),by decide +kernel⟩
def q606 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw60,mw61,mw1,mw2,mw4],me305),by decide +kernel⟩
def q607 : Closed 5 7 := ⟨([mw0,mw3,mw53,mw5,mw60,mw1,mw2,mw4],me306),by decide +kernel⟩
def q608 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw60,mw62,mw1,mw2,mw4],me306),by decide +kernel⟩
def q609 : Closed 5 7 := ⟨([mw3,mw5,mw60,mw9,mw1,mw2,mw4,mw11],me307),by decide +kernel⟩
def q610 : Closed 5 7 := ⟨([mw0,mw3,mw60,mw1,mw2,mw4,mw22,mw11],me308),by decide +kernel⟩
def q611 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw60,mw1,mw2,mw4,mw11],me309),by decide +kernel⟩
def q612 : Closed 5 7 := ⟨([mw0,mw5,mw61,mw1,mw2,mw4,mw46],me312),by decide +kernel⟩
def q613 : Closed 5 7 := ⟨([mw3,mw5,mw106,mw1,mw2,mw4,mw46],me313),by decide +kernel⟩
def q614 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw122,mw4],me314),by decide +kernel⟩
def q615 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw122,mw4,mw46],me314),by decide +kernel⟩
def q616 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw189,mw1,mw2,mw4],me314),by decide +kernel⟩
def q617 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw189,mw1,mw2,mw4,mw46],me314),by decide +kernel⟩
def q618 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw159,mw2,mw4],me315),by decide +kernel⟩
def q619 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw159,mw2,mw4,mw46],me315),by decide +kernel⟩
def q620 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw190,mw1,mw2,mw4],me315),by decide +kernel⟩
def q621 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw190,mw1,mw2,mw4,mw46],me315),by decide +kernel⟩
def q622 : Closed 5 7 := ⟨([mw191,mw0,mw3,mw5,mw1,mw2],me316),by decide +kernel⟩
def q623 : Closed 5 7 := ⟨([mw191,mw0,mw3,mw5,mw1,mw2,mw46],me316),by decide +kernel⟩
def q624 : Closed 5 7 := ⟨([mw172,mw0,mw3,mw5,mw1,mw2,mw4],me316),by decide +kernel⟩
def q625 : Closed 5 7 := ⟨([mw172,mw0,mw3,mw5,mw1,mw2,mw4,mw46],me316),by decide +kernel⟩
def q626 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw192,mw1,mw2],me316),by decide +kernel⟩
def q627 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw192,mw1,mw2,mw46],me316),by decide +kernel⟩
def q628 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw192,mw1,mw2,mw4],me316),by decide +kernel⟩
def q629 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw192,mw1,mw2,mw4,mw46],me316),by decide +kernel⟩
def q630 : Closed 5 7 := ⟨([mw0,mw5,mw20,mw1,mw2,mw4,mw46],me317),by decide +kernel⟩
def q631 : Closed 5 7 := ⟨([mw3,mw5,mw9,mw1,mw2,mw4,mw46],me318),by decide +kernel⟩
def q632 : Closed 5 7 := ⟨([mw0,mw3,mw14,mw5,mw1,mw2,mw4,mw46],me319),by decide +kernel⟩
def q633 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw15,mw4,mw46],me319),by decide +kernel⟩
def q634 : Closed 5 7 := ⟨([mw0,mw3,mw18,mw5,mw1,mw2,mw4,mw46],me320),by decide +kernel⟩
def q635 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw19,mw2,mw4,mw46],me320),by decide +kernel⟩
def q636 : Closed 5 7 := ⟨([mw0,mw3,mw23,mw1,mw2,mw4,mw46],me321),by decide +kernel⟩
def q637 : Closed 5 7 := ⟨([mw0,mw3,mw23,mw5,mw1,mw2,mw4,mw46],me321),by decide +kernel⟩
def q638 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw1,mw2,mw4,mw46],me321),by decide +kernel⟩
def q639 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw5,mw1,mw2,mw4,mw46],me321),by decide +kernel⟩
def q640 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw13,mw1,mw2,mw4,mw46],me322),by decide +kernel⟩
def q641 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw17,mw1,mw2,mw4,mw46],me323),by decide +kernel⟩
def q642 : Closed 5 7 := ⟨([mw0,mw5,mw61,mw1,mw2,mw4,mw46,mw11],me312),by decide +kernel⟩
def q643 : Closed 5 7 := ⟨([mw3,mw5,mw106,mw1,mw2,mw4,mw11],me313),by decide +kernel⟩
def q644 : Closed 5 7 := ⟨([mw3,mw5,mw106,mw1,mw2,mw4,mw46,mw11],me313),by decide +kernel⟩
def q645 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw122,mw4,mw11],me314),by decide +kernel⟩
def q646 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw189,mw1,mw2,mw4,mw11],me314),by decide +kernel⟩
def q647 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw159,mw2,mw4,mw11],me315),by decide +kernel⟩
def q648 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw190,mw1,mw2,mw4,mw11],me315),by decide +kernel⟩
def q649 : Closed 5 7 := ⟨([mw191,mw0,mw3,mw5,mw1,mw2,mw11],me316),by decide +kernel⟩
def q650 : Closed 5 7 := ⟨([mw191,mw0,mw3,mw5,mw1,mw2,mw46,mw11],me316),by decide +kernel⟩
def q651 : Closed 5 7 := ⟨([mw172,mw0,mw3,mw5,mw1,mw2,mw4,mw11],me316),by decide +kernel⟩
def q652 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw192,mw1,mw2,mw11],me316),by decide +kernel⟩
def q653 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw192,mw1,mw2,mw46,mw11],me316),by decide +kernel⟩
def q654 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw192,mw1,mw2,mw4,mw11],me316),by decide +kernel⟩
def q655 : Closed 5 7 := ⟨([mw0,mw3,mw53,mw5,mw1,mw2,mw4,mw46],me324),by decide +kernel⟩
def q656 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw62,mw1,mw2,mw4,mw46],me324),by decide +kernel⟩
def q657 : Closed 5 7 := ⟨([mw0,mw5,mw20,mw1,mw2,mw4,mw46,mw11],me317),by decide +kernel⟩
def q658 : Closed 5 7 := ⟨([mw3,mw5,mw1,mw7,mw2,mw4,mw46,mw11],me325),by decide +kernel⟩
def q659 : Closed 5 7 := ⟨([mw3,mw5,mw9,mw1,mw2,mw4,mw46,mw11],me318),by decide +kernel⟩
def q660 : Closed 5 7 := ⟨([mw0,mw3,mw23,mw1,mw2,mw4,mw46,mw11],me321),by decide +kernel⟩
def q661 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw1,mw2,mw4,mw46,mw11],me321),by decide +kernel⟩
def q662 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw226,mw1,mw2,mw4],me326),by decide +kernel⟩
def q663 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw226,mw61,mw1,mw2,mw4],me326),by decide +kernel⟩
def q664 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw238,mw4],me326),by decide +kernel⟩
def q665 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw61,mw1,mw2,mw238,mw4],me326),by decide +kernel⟩
def q666 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw234,mw1,mw2,mw4],me327),by decide +kernel⟩
def q667 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw234,mw61,mw1,mw2,mw4],me327),by decide +kernel⟩
def q668 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw239,mw2,mw4],me327),by decide +kernel⟩
def q669 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw61,mw1,mw239,mw2,mw4],me327),by decide +kernel⟩
def q670 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw240,mw1,mw2,mw4],me328),by decide +kernel⟩
def q671 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw240,mw61,mw1,mw2,mw4],me328),by decide +kernel⟩
def q672 : Closed 5 7 := ⟨([mw0,mw3,mw241,mw5,mw1,mw2,mw4],me328),by decide +kernel⟩
def q673 : Closed 5 7 := ⟨([mw0,mw3,mw241,mw5,mw61,mw1,mw2,mw4],me328),by decide +kernel⟩
def q674 : Closed 5 7 := ⟨([mw0,mw5,mw61,mw1,mw2,mw4,mw22],me329),by decide +kernel⟩
def q675 : Closed 5 7 := ⟨([mw3,mw5,mw61,mw9,mw1,mw2,mw4],me318),by decide +kernel⟩
def q676 : Closed 5 7 := ⟨([mw0,mw3,mw14,mw5,mw61,mw1,mw2,mw4],me319),by decide +kernel⟩
def q677 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw61,mw1,mw2,mw15,mw4],me319),by decide +kernel⟩
def q678 : Closed 5 7 := ⟨([mw0,mw3,mw18,mw5,mw61,mw1,mw2,mw4],me320),by decide +kernel⟩
def q679 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw61,mw1,mw19,mw2,mw4],me320),by decide +kernel⟩
def q680 : Closed 5 7 := ⟨([mw0,mw3,mw23,mw61,mw1,mw2,mw4],me321),by decide +kernel⟩
def q681 : Closed 5 7 := ⟨([mw0,mw3,mw23,mw5,mw61,mw1,mw2,mw4],me321),by decide +kernel⟩
def q682 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw61,mw1,mw2,mw4],me321),by decide +kernel⟩
def q683 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw5,mw61,mw1,mw2,mw4],me321),by decide +kernel⟩
def q684 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw61,mw13,mw1,mw2,mw4],me322),by decide +kernel⟩
def q685 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw61,mw17,mw1,mw2,mw4],me323),by decide +kernel⟩
def q686 : Closed 5 7 := ⟨([mw3,mw44,mw5,mw61,mw1,mw2,mw4,mw11],me163),by decide +kernel⟩
def q687 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw226,mw1,mw2,mw4,mw11],me326),by decide +kernel⟩
def q688 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw238,mw4,mw11],me326),by decide +kernel⟩
def q689 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw234,mw1,mw2,mw4,mw11],me327),by decide +kernel⟩
def q690 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw239,mw2,mw4,mw11],me327),by decide +kernel⟩
def q691 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw240,mw1,mw2,mw4,mw11],me328),by decide +kernel⟩
def q692 : Closed 5 7 := ⟨([mw0,mw3,mw241,mw5,mw1,mw2,mw4,mw11],me328),by decide +kernel⟩
def q693 : Closed 5 7 := ⟨([mw0,mw3,mw53,mw5,mw61,mw1,mw2,mw4],me324),by decide +kernel⟩
def q694 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw62,mw61,mw1,mw2,mw4],me324),by decide +kernel⟩
def q695 : Closed 5 7 := ⟨([mw0,mw61,mw1,mw2,mw4,mw22,mw11],me329),by decide +kernel⟩
def q696 : Closed 5 7 := ⟨([mw0,mw5,mw61,mw1,mw2,mw4,mw22,mw11],me329),by decide +kernel⟩
def q697 : Closed 5 7 := ⟨([mw3,mw5,mw61,mw1,mw7,mw2,mw4,mw11],me325),by decide +kernel⟩
def q698 : Closed 5 7 := ⟨([mw3,mw5,mw61,mw9,mw1,mw2,mw4,mw11],me318),by decide +kernel⟩
def q699 : Closed 5 7 := ⟨([mw0,mw3,mw23,mw61,mw1,mw2,mw4,mw11],me321),by decide +kernel⟩
def q700 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw61,mw1,mw2,mw4,mw11],me321),by decide +kernel⟩
def q701 : Closed 5 7 := ⟨([mw0,mw3,mw53,mw5,mw62,mw1,mw2],me330),by decide +kernel⟩
def q702 : Closed 5 7 := ⟨([mw3,mw53,mw5,mw1,mw2,mw4,mw114],me331),by decide +kernel⟩
def q703 : Closed 5 7 := ⟨([mw0,mw130,mw3,mw5,mw1,mw2,mw4],me332),by decide +kernel⟩
def q704 : Closed 5 7 := ⟨([mw0,mw130,mw3,mw53,mw5,mw1,mw2,mw4],me332),by decide +kernel⟩
def q705 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw242,mw4],me332),by decide +kernel⟩
def q706 : Closed 5 7 := ⟨([mw0,mw3,mw53,mw5,mw1,mw2,mw242,mw4],me332),by decide +kernel⟩
def q707 : Closed 5 7 := ⟨([mw0,mw232,mw3,mw5,mw1,mw2,mw4],me333),by decide +kernel⟩
def q708 : Closed 5 7 := ⟨([mw0,mw232,mw3,mw53,mw5,mw1,mw2,mw4],me333),by decide +kernel⟩
def q709 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw243,mw2,mw4],me333),by decide +kernel⟩
def q710 : Closed 5 7 := ⟨([mw0,mw3,mw53,mw5,mw1,mw243,mw2,mw4],me333),by decide +kernel⟩
def q711 : Closed 5 7 := ⟨([mw244,mw0,mw5,mw1,mw2,mw4],me334),by decide +kernel⟩
def q712 : Closed 5 7 := ⟨([mw244,mw0,mw53,mw5,mw1,mw2,mw4],me334),by decide +kernel⟩
def q713 : Closed 5 7 := ⟨([mw172,mw0,mw3,mw5,mw1,mw2,mw4],me334),by decide +kernel⟩
def q714 : Closed 5 7 := ⟨([mw172,mw0,mw3,mw53,mw5,mw1,mw2,mw4],me334),by decide +kernel⟩
def q715 : Closed 5 7 := ⟨([mw0,mw5,mw1,mw2,mw4,mw245],me334),by decide +kernel⟩
def q716 : Closed 5 7 := ⟨([mw0,mw53,mw5,mw1,mw2,mw4,mw245],me334),by decide +kernel⟩
def q717 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw245],me334),by decide +kernel⟩
def q718 : Closed 5 7 := ⟨([mw0,mw3,mw53,mw5,mw1,mw2,mw4,mw245],me334),by decide +kernel⟩
def q719 : Closed 5 7 := ⟨([mw0,mw3,mw53,mw5,mw20,mw1,mw2],me335),by decide +kernel⟩
def q720 : Closed 5 7 := ⟨([mw0,mw3,mw53,mw14,mw5,mw1,mw2,mw4],me336),by decide +kernel⟩
def q721 : Closed 5 7 := ⟨([mw0,mw3,mw53,mw5,mw1,mw2,mw15,mw4],me336),by decide +kernel⟩
def q722 : Closed 5 7 := ⟨([mw0,mw3,mw53,mw18,mw5,mw1,mw2,mw4],me337),by decide +kernel⟩
def q723 : Closed 5 7 := ⟨([mw0,mw3,mw53,mw5,mw1,mw19,mw2,mw4],me337),by decide +kernel⟩
def q724 : Closed 5 7 := ⟨([mw0,mw3,mw53,mw21,mw1,mw2,mw4],me321),by decide +kernel⟩
def q725 : Closed 5 7 := ⟨([mw0,mw3,mw53,mw21,mw5,mw1,mw2,mw4],me321),by decide +kernel⟩
def q726 : Closed 5 7 := ⟨([mw0,mw3,mw53,mw1,mw2,mw4,mw22],me321),by decide +kernel⟩
def q727 : Closed 5 7 := ⟨([mw0,mw3,mw53,mw5,mw1,mw2,mw4,mw22],me321),by decide +kernel⟩
def q728 : Closed 5 7 := ⟨([mw0,mw3,mw53,mw5,mw1,mw2,mw12,mw4],me338),by decide +kernel⟩
def q729 : Closed 5 7 := ⟨([mw0,mw3,mw53,mw5,mw1,mw16,mw2,mw4],me339),by decide +kernel⟩
def q730 : Closed 5 7 := ⟨([mw0,mw3,mw53,mw5,mw62,mw1,mw2,mw11],me330),by decide +kernel⟩
def q731 : Closed 5 7 := ⟨([mw3,mw5,mw1,mw2,mw4,mw11,mw114],me331),by decide +kernel⟩
def q732 : Closed 5 7 := ⟨([mw3,mw53,mw5,mw1,mw2,mw4,mw11,mw114],me331),by decide +kernel⟩
def q733 : Closed 5 7 := ⟨([mw0,mw130,mw3,mw5,mw1,mw2,mw4,mw11],me332),by decide +kernel⟩
def q734 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw242,mw4,mw11],me332),by decide +kernel⟩
def q735 : Closed 5 7 := ⟨([mw0,mw232,mw3,mw5,mw1,mw2,mw4,mw11],me333),by decide +kernel⟩
def q736 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw243,mw2,mw4,mw11],me333),by decide +kernel⟩
def q737 : Closed 5 7 := ⟨([mw244,mw0,mw5,mw1,mw2,mw4,mw11],me334),by decide +kernel⟩
def q738 : Closed 5 7 := ⟨([mw244,mw0,mw53,mw5,mw1,mw2,mw4,mw11],me334),by decide +kernel⟩
def q739 : Closed 5 7 := ⟨([mw172,mw0,mw3,mw5,mw1,mw2,mw4,mw11],me334),by decide +kernel⟩
def q740 : Closed 5 7 := ⟨([mw0,mw5,mw1,mw2,mw4,mw11,mw245],me334),by decide +kernel⟩
def q741 : Closed 5 7 := ⟨([mw0,mw53,mw5,mw1,mw2,mw4,mw11,mw245],me334),by decide +kernel⟩
def q742 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw11,mw245],me334),by decide +kernel⟩
def q743 : Closed 5 7 := ⟨([mw0,mw3,mw53,mw5,mw20,mw1,mw2,mw11],me335),by decide +kernel⟩
def q744 : Closed 5 7 := ⟨([mw3,mw53,mw5,mw1,mw7,mw2,mw4,mw11],me340),by decide +kernel⟩
def q745 : Closed 5 7 := ⟨([mw0,mw3,mw53,mw21,mw1,mw2,mw4,mw11],me321),by decide +kernel⟩
def q746 : Closed 5 7 := ⟨([mw0,mw3,mw53,mw1,mw2,mw4,mw22,mw11],me321),by decide +kernel⟩
def q747 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw228,mw1,mw2,mw4],me341),by decide +kernel⟩
def q748 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw228,mw62,mw1,mw2,mw4],me341),by decide +kernel⟩
def q749 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw246,mw4],me341),by decide +kernel⟩
def q750 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw62,mw1,mw2,mw246,mw4],me341),by decide +kernel⟩
def q751 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw236,mw1,mw2,mw4],me342),by decide +kernel⟩
def q752 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw236,mw62,mw1,mw2,mw4],me342),by decide +kernel⟩
def q753 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw247,mw2,mw4],me342),by decide +kernel⟩
def q754 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw62,mw1,mw247,mw2,mw4],me342),by decide +kernel⟩
def q755 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw240,mw1,mw2,mw4],me343),by decide +kernel⟩
def q756 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw240,mw62,mw1,mw2,mw4],me343),by decide +kernel⟩
def q757 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw248],me343),by decide +kernel⟩
def q758 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw62,mw1,mw2,mw4,mw248],me343),by decide +kernel⟩
def q759 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw5,mw62,mw1,mw2],me344),by decide +kernel⟩
def q760 : Closed 5 7 := ⟨([mw0,mw3,mw14,mw5,mw62,mw1,mw2,mw4],me336),by decide +kernel⟩
def q761 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw62,mw1,mw2,mw15,mw4],me336),by decide +kernel⟩
def q762 : Closed 5 7 := ⟨([mw0,mw3,mw18,mw5,mw62,mw1,mw2,mw4],me337),by decide +kernel⟩
def q763 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw62,mw1,mw19,mw2,mw4],me337),by decide +kernel⟩
def q764 : Closed 5 7 := ⟨([mw0,mw3,mw21,mw62,mw1,mw2,mw4],me321),by decide +kernel⟩
def q765 : Closed 5 7 := ⟨([mw0,mw3,mw21,mw5,mw62,mw1,mw2,mw4],me321),by decide +kernel⟩
def q766 : Closed 5 7 := ⟨([mw0,mw3,mw62,mw1,mw2,mw4,mw22],me321),by decide +kernel⟩
def q767 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw62,mw1,mw2,mw4,mw22],me321),by decide +kernel⟩
def q768 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw62,mw1,mw2,mw12,mw4],me338),by decide +kernel⟩
def q769 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw62,mw1,mw16,mw2,mw4],me339),by decide +kernel⟩
def q770 : Closed 5 7 := ⟨([mw3,mw51,mw5,mw1,mw2,mw4,mw11],me345),by decide +kernel⟩
def q771 : Closed 5 7 := ⟨([mw3,mw51,mw5,mw62,mw1,mw2,mw4,mw11],me345),by decide +kernel⟩
def q772 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw228,mw1,mw2,mw4,mw11],me341),by decide +kernel⟩
def q773 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw246,mw4,mw11],me341),by decide +kernel⟩
def q774 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw236,mw1,mw2,mw4,mw11],me342),by decide +kernel⟩
def q775 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw247,mw2,mw4,mw11],me342),by decide +kernel⟩
def q776 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw240,mw1,mw2,mw4,mw11],me343),by decide +kernel⟩
def q777 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw248,mw11],me343),by decide +kernel⟩
def q778 : Closed 5 7 := ⟨([mw3,mw5,mw62,mw9,mw1,mw2,mw11],me346),by decide +kernel⟩
def q779 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw62,mw1,mw2,mw11],me344),by decide +kernel⟩
def q780 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw5,mw62,mw1,mw2,mw11],me344),by decide +kernel⟩
def q781 : Closed 5 7 := ⟨([mw3,mw5,mw62,mw1,mw7,mw2,mw4,mw11],me340),by decide +kernel⟩
def q782 : Closed 5 7 := ⟨([mw0,mw3,mw21,mw62,mw1,mw2,mw4,mw11],me321),by decide +kernel⟩
def q783 : Closed 5 7 := ⟨([mw0,mw3,mw62,mw1,mw2,mw4,mw22,mw11],me321),by decide +kernel⟩
def q784 : Closed 5 7 := ⟨([mw38,mw3,mw1,mw2,mw4,mw11],me347),by decide +kernel⟩
def q785 : Closed 5 7 := ⟨([mw3,mw5,mw1,mw34,mw2,mw4,mw11],me348),by decide +kernel⟩
def q786 : Closed 5 7 := ⟨([mw36,mw3,mw5,mw1,mw2,mw4,mw11],me349),by decide +kernel⟩
def q787 : Closed 5 7 := ⟨([mw3,mw1,mw7,mw2,mw4,mw22,mw11],me350),by decide +kernel⟩
def q788 : Closed 5 7 := ⟨([mw3,mw24,mw1,mw7,mw2,mw4,mw11],me351),by decide +kernel⟩
def q789 : Closed 5 7 := ⟨([mw3,mw5,mw20,mw1,mw7,mw2,mw4,mw11],me352),by decide +kernel⟩
def q790 : Closed 5 7 := ⟨([mw3,mw51,mw5,mw9,mw1,mw2,mw4,mw11],me345),by decide +kernel⟩
def q791 : Closed 5 7 := ⟨([mw52,mw3,mw1,mw2,mw4,mw11],me345),by decide +kernel⟩
def q792 : Closed 5 7 := ⟨([mw52,mw3,mw5,mw1,mw2,mw4,mw11],me345),by decide +kernel⟩
def q793 : Closed 5 7 := ⟨([mw3,mw53,mw5,mw9,mw1,mw2,mw4,mw11],me345),by decide +kernel⟩
def q794 : Closed 5 7 := ⟨([mw3,mw5,mw27,mw1,mw2,mw4,mw11],me353),by decide +kernel⟩
def q795 : Closed 5 7 := ⟨([mw3,mw5,mw27,mw9,mw1,mw2,mw4,mw11],me353),by decide +kernel⟩
def q796 : Closed 5 7 := ⟨([mw3,mw5,mw1,mw2,mw48,mw4,mw11],me353),by decide +kernel⟩
def q797 : Closed 5 7 := ⟨([mw3,mw5,mw35,mw1,mw2,mw4,mw11],me354),by decide +kernel⟩
def q798 : Closed 5 7 := ⟨([mw3,mw5,mw35,mw9,mw1,mw2,mw4,mw11],me354),by decide +kernel⟩
def q799 : Closed 5 7 := ⟨([mw3,mw5,mw1,mw49,mw2,mw4,mw11],me354),by decide +kernel⟩
def q800 : Closed 5 7 := ⟨([mw3,mw5,mw42,mw1,mw2,mw4,mw11],me355),by decide +kernel⟩
def q801 : Closed 5 7 := ⟨([mw3,mw5,mw42,mw9,mw1,mw2,mw4,mw11],me355),by decide +kernel⟩
def q802 : Closed 5 7 := ⟨([mw3,mw5,mw1,mw2,mw4,mw50,mw11],me355),by decide +kernel⟩
def q803 : Closed 5 7 := ⟨([mw3,mw24,mw9,mw1,mw2,mw11],me356),by decide +kernel⟩
def q804 : Closed 5 7 := ⟨([mw3,mw24,mw5,mw9,mw1,mw2,mw11],me356),by decide +kernel⟩
def q805 : Closed 5 7 := ⟨([mw3,mw5,mw20,mw9,mw1,mw2,mw11],me357),by decide +kernel⟩
def q806 : Closed 5 7 := ⟨([mw3,mw14,mw5,mw9,mw1,mw2,mw4,mw11],me358),by decide +kernel⟩
def q807 : Closed 5 7 := ⟨([mw3,mw5,mw9,mw1,mw2,mw15,mw4,mw11],me358),by decide +kernel⟩
def q808 : Closed 5 7 := ⟨([mw3,mw18,mw5,mw9,mw1,mw2,mw4,mw11],me359),by decide +kernel⟩
def q809 : Closed 5 7 := ⟨([mw3,mw5,mw9,mw1,mw19,mw2,mw4,mw11],me359),by decide +kernel⟩
def q810 : Closed 5 7 := ⟨([mw3,mw21,mw9,mw1,mw2,mw4,mw11],me360),by decide +kernel⟩
def q811 : Closed 5 7 := ⟨([mw3,mw21,mw5,mw9,mw1,mw2,mw4,mw11],me360),by decide +kernel⟩
def q812 : Closed 5 7 := ⟨([mw3,mw9,mw1,mw2,mw4,mw22,mw11],me360),by decide +kernel⟩
def q813 : Closed 5 7 := ⟨([mw3,mw5,mw9,mw1,mw2,mw4,mw22,mw11],me360),by decide +kernel⟩
def q814 : Closed 5 7 := ⟨([mw3,mw5,mw9,mw1,mw2,mw12,mw4,mw11],me361),by decide +kernel⟩
def q815 : Closed 5 7 := ⟨([mw3,mw5,mw9,mw1,mw16,mw2,mw4,mw11],me362),by decide +kernel⟩
def q816 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw76,mw11],me363),by decide +kernel⟩
def q817 : Closed 5 7 := ⟨([mw0,mw3,mw77,mw5,mw1,mw2,mw4,mw11],me364),by decide +kernel⟩
def q818 : Closed 5 7 := ⟨([mw0,mw3,mw14,mw1,mw2,mw4,mw22,mw11],me365),by decide +kernel⟩
def q819 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw14,mw1,mw2,mw4,mw11],me366),by decide +kernel⟩
def q820 : Closed 5 7 := ⟨([mw3,mw5,mw1,mw78,mw2,mw4,mw11],me367),by decide +kernel⟩
def q821 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw79,mw4,mw11],me368),by decide +kernel⟩
def q822 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw80,mw2,mw4,mw11],me369),by decide +kernel⟩
def q823 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw81,mw1,mw2,mw4,mw11],me370),by decide +kernel⟩
def q824 : Closed 5 7 := ⟨([mw0,mw3,mw1,mw2,mw15,mw4,mw22,mw11],me365),by decide +kernel⟩
def q825 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw1,mw2,mw15,mw4,mw11],me366),by decide +kernel⟩
def q826 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw91,mw11],me371),by decide +kernel⟩
def q827 : Closed 5 7 := ⟨([mw0,mw3,mw92,mw5,mw1,mw2,mw4,mw11],me372),by decide +kernel⟩
def q828 : Closed 5 7 := ⟨([mw0,mw3,mw18,mw1,mw2,mw4,mw22,mw11],me373),by decide +kernel⟩
def q829 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw18,mw1,mw2,mw4,mw11],me374),by decide +kernel⟩
def q830 : Closed 5 7 := ⟨([mw3,mw5,mw1,mw2,mw93,mw4,mw11],me375),by decide +kernel⟩
def q831 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw2,mw94,mw4,mw11],me376),by decide +kernel⟩
def q832 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw95,mw4,mw11],me377),by decide +kernel⟩
def q833 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw96,mw1,mw2,mw4,mw11],me378),by decide +kernel⟩
def q834 : Closed 5 7 := ⟨([mw0,mw3,mw1,mw19,mw2,mw4,mw22,mw11],me373),by decide +kernel⟩
def q835 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw1,mw19,mw2,mw4,mw11],me374),by decide +kernel⟩
def q836 : Closed 5 7 := ⟨([mw0,mw21,mw1,mw2,mw4,mw22,mw11],me379),by decide +kernel⟩
def q837 : Closed 5 7 := ⟨([mw0,mw3,mw100,mw1,mw2,mw4,mw11],me279),by decide +kernel⟩
def q838 : Closed 5 7 := ⟨([mw0,mw3,mw105,mw1,mw2,mw4,mw11],me279),by decide +kernel⟩
def q839 : Closed 5 7 := ⟨([mw0,mw3,mw105,mw21,mw1,mw2,mw4,mw11],me279),by decide +kernel⟩
def q840 : Closed 5 7 := ⟨([mw0,mw3,mw105,mw5,mw1,mw2,mw4,mw11],me279),by decide +kernel⟩
def q841 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw21,mw1,mw2,mw4,mw11],me282),by decide +kernel⟩
def q842 : Closed 5 7 := ⟨([mw3,mw106,mw1,mw2,mw4,mw22,mw11],me380),by decide +kernel⟩
def q843 : Closed 5 7 := ⟨([mw0,mw3,mw1,mw2,mw68,mw4,mw22,mw11],me381),by decide +kernel⟩
def q844 : Closed 5 7 := ⟨([mw0,mw3,mw107,mw1,mw2,mw4,mw22,mw11],me381),by decide +kernel⟩
def q845 : Closed 5 7 := ⟨([mw0,mw3,mw1,mw84,mw2,mw4,mw22,mw11],me382),by decide +kernel⟩
def q846 : Closed 5 7 := ⟨([mw0,mw3,mw108,mw1,mw2,mw4,mw22,mw11],me382),by decide +kernel⟩
def q847 : Closed 5 7 := ⟨([mw0,mw102,mw3,mw1,mw2,mw4,mw11],me280),by decide +kernel⟩
def q848 : Closed 5 7 := ⟨([mw0,mw102,mw3,mw1,mw2,mw4,mw22,mw11],me280),by decide +kernel⟩
def q849 : Closed 5 7 := ⟨([mw0,mw3,mw109,mw1,mw2,mw4,mw11],me280),by decide +kernel⟩
def q850 : Closed 5 7 := ⟨([mw0,mw3,mw109,mw1,mw2,mw4,mw22,mw11],me280),by decide +kernel⟩
def q851 : Closed 5 7 := ⟨([mw0,mw1,mw2,mw12,mw4,mw22,mw11],me383),by decide +kernel⟩
def q852 : Closed 5 7 := ⟨([mw0,mw1,mw16,mw2,mw4,mw22,mw11],me384),by decide +kernel⟩
def q853 : Closed 5 7 := ⟨([mw0,mw20,mw1,mw2,mw4,mw22,mw11],me281),by decide +kernel⟩
def q854 : Closed 5 7 := ⟨([mw0,mw3,mw13,mw1,mw2,mw4,mw22,mw11],me385),by decide +kernel⟩
def q855 : Closed 5 7 := ⟨([mw0,mw3,mw17,mw1,mw2,mw4,mw22,mw11],me386),by decide +kernel⟩
def q856 : Closed 5 7 := ⟨([mw3,mw5,mw106,mw1,mw2,mw4,mw11],me380),by decide +kernel⟩
def q857 : Closed 5 7 := ⟨([mw3,mw5,mw106,mw1,mw2,mw4,mw22,mw11],me380),by decide +kernel⟩
def q858 : Closed 5 7 := ⟨([mw0,mw102,mw3,mw5,mw1,mw2,mw4,mw11],me280),by decide +kernel⟩
def q859 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw109,mw1,mw2,mw4,mw11],me280),by decide +kernel⟩
def q860 : Closed 5 7 := ⟨([mw0,mw3,mw23,mw1,mw2,mw4,mw22,mw11],me282),by decide +kernel⟩
def q861 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw1,mw2,mw4,mw22,mw11],me282),by decide +kernel⟩
def q862 : Closed 5 7 := ⟨([mw0,mw5,mw20,mw1,mw2,mw4,mw22,mw11],me281),by decide +kernel⟩
def q863 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw23,mw1,mw2,mw11],me387),by decide +kernel⟩
def q864 : Closed 5 7 := ⟨([mw0,mw3,mw100,mw1,mw2,mw4,mw11],me283),by decide +kernel⟩
def q865 : Closed 5 7 := ⟨([mw0,mw3,mw1,mw2,mw4,mw113,mw11],me283),by decide +kernel⟩
def q866 : Closed 5 7 := ⟨([mw0,mw3,mw23,mw1,mw2,mw4,mw113,mw11],me283),by decide +kernel⟩
def q867 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw113,mw11],me283),by decide +kernel⟩
def q868 : Closed 5 7 := ⟨([mw3,mw24,mw1,mw2,mw4,mw11,mw114],me388),by decide +kernel⟩
def q869 : Closed 5 7 := ⟨([mw0,mw73,mw3,mw24,mw1,mw2,mw4,mw11],me389),by decide +kernel⟩
def q870 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw1,mw2,mw115,mw4,mw11],me389),by decide +kernel⟩
def q871 : Closed 5 7 := ⟨([mw0,mw88,mw3,mw24,mw1,mw2,mw4,mw11],me390),by decide +kernel⟩
def q872 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw1,mw116,mw2,mw4,mw11],me390),by decide +kernel⟩
def q873 : Closed 5 7 := ⟨([mw0,mw102,mw3,mw1,mw2,mw4,mw11],me284),by decide +kernel⟩
def q874 : Closed 5 7 := ⟨([mw0,mw102,mw3,mw24,mw1,mw2,mw4,mw11],me284),by decide +kernel⟩
def q875 : Closed 5 7 := ⟨([mw0,mw3,mw1,mw2,mw4,mw11,mw117],me284),by decide +kernel⟩
def q876 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw1,mw2,mw4,mw11,mw117],me284),by decide +kernel⟩
def q877 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw13,mw1,mw2,mw11],me391),by decide +kernel⟩
def q878 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw17,mw1,mw2,mw11],me392),by decide +kernel⟩
def q879 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw20,mw1,mw2,mw11],me285),by decide +kernel⟩
def q880 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw1,mw2,mw12,mw4,mw11],me393),by decide +kernel⟩
def q881 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw1,mw16,mw2,mw4,mw11],me394),by decide +kernel⟩
def q882 : Closed 5 7 := ⟨([mw3,mw5,mw1,mw2,mw4,mw11,mw114],me388),by decide +kernel⟩
def q883 : Closed 5 7 := ⟨([mw3,mw24,mw5,mw1,mw2,mw4,mw11,mw114],me388),by decide +kernel⟩
def q884 : Closed 5 7 := ⟨([mw0,mw102,mw3,mw5,mw1,mw2,mw4,mw11],me284),by decide +kernel⟩
def q885 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw11,mw117],me284),by decide +kernel⟩
def q886 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw5,mw20,mw1,mw2,mw11],me285),by decide +kernel⟩
def q887 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw249,mw2,mw4],me111),by decide +kernel⟩
def q888 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw249,mw2,mw4,mw11],me111),by decide +kernel⟩
def q889 : Closed 5 7 := ⟨([mw250,mw0,mw3,mw5,mw1,mw2,mw4],me111),by decide +kernel⟩
def q890 : Closed 5 7 := ⟨([mw250,mw0,mw3,mw5,mw1,mw2,mw4,mw11],me111),by decide +kernel⟩
def q891 : Closed 5 7 := ⟨([mw0,mw3,mw65,mw5,mw1,mw2,mw4,mw11],me395),by decide +kernel⟩
def q892 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw251],me114),by decide +kernel⟩
def q893 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw251,mw11],me114),by decide +kernel⟩
def q894 : Closed 5 7 := ⟨([mw252,mw0,mw3,mw5,mw1,mw2,mw4],me114),by decide +kernel⟩
def q895 : Closed 5 7 := ⟨([mw252,mw0,mw3,mw5,mw1,mw2,mw4,mw11],me114),by decide +kernel⟩
def q896 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw70,mw11],me396),by decide +kernel⟩
def q897 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw253,mw4],me397),by decide +kernel⟩
def q898 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw253,mw4,mw11],me397),by decide +kernel⟩
def q899 : Closed 5 7 := ⟨([mw254,mw0,mw3,mw5,mw1,mw2,mw4],me397),by decide +kernel⟩
def q900 : Closed 5 7 := ⟨([mw254,mw0,mw3,mw5,mw1,mw2,mw4,mw11],me397),by decide +kernel⟩
def q901 : Closed 5 7 := ⟨([mw0,mw3,mw83,mw5,mw1,mw2,mw4,mw11],me398),by decide +kernel⟩
def q902 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw255],me399),by decide +kernel⟩
def q903 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw255,mw11],me399),by decide +kernel⟩
def q904 : Closed 5 7 := ⟨([mw256,mw0,mw3,mw5,mw1,mw2,mw4],me399),by decide +kernel⟩
def q905 : Closed 5 7 := ⟨([mw256,mw0,mw3,mw5,mw1,mw2,mw4,mw11],me399),by decide +kernel⟩
def q906 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw85,mw11],me400),by decide +kernel⟩
def q907 : Closed 5 7 := ⟨([mw172,mw0,mw3,mw5,mw20,mw1,mw2,mw4],me247),by decide +kernel⟩
def q908 : Closed 5 7 := ⟨([mw172,mw0,mw3,mw5,mw1,mw2,mw4,mw11],me247),by decide +kernel⟩
def q909 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw257],me247),by decide +kernel⟩
def q910 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw257,mw11],me247),by decide +kernel⟩
def q911 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw240,mw1,mw2,mw4],me247),by decide +kernel⟩
def q912 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw240,mw20,mw1,mw2,mw4],me247),by decide +kernel⟩
def q913 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw240,mw1,mw2,mw4,mw11],me247),by decide +kernel⟩
def q914 : Closed 5 7 := ⟨([mw258,mw0,mw3,mw5,mw1,mw2,mw4],me247),by decide +kernel⟩
def q915 : Closed 5 7 := ⟨([mw258,mw0,mw3,mw5,mw1,mw2,mw4,mw11],me247),by decide +kernel⟩
def q916 : Closed 5 7 := ⟨([mw3,mw5,mw42,mw1,mw2,mw4,mw11],me286),by decide +kernel⟩
def q917 : Closed 5 7 := ⟨([mw3,mw5,mw42,mw20,mw1,mw2,mw4,mw11],me286),by decide +kernel⟩
def q918 : Closed 5 7 := ⟨([mw0,mw3,mw100,mw1,mw2,mw4,mw11],me287),by decide +kernel⟩
def q919 : Closed 5 7 := ⟨([mw0,mw3,mw100,mw20,mw1,mw2,mw4,mw11],me287),by decide +kernel⟩
def q920 : Closed 5 7 := ⟨([mw0,mw3,mw100,mw5,mw1,mw2,mw4,mw11],me287),by decide +kernel⟩
def q921 : Closed 5 7 := ⟨([mw101,mw0,mw3,mw5,mw1,mw2,mw4,mw11],me287),by decide +kernel⟩
def q922 : Closed 5 7 := ⟨([mw0,mw102,mw3,mw1,mw2,mw4,mw11],me287),by decide +kernel⟩
def q923 : Closed 5 7 := ⟨([mw0,mw102,mw3,mw20,mw1,mw2,mw4,mw11],me287),by decide +kernel⟩
def q924 : Closed 5 7 := ⟨([mw0,mw102,mw3,mw5,mw1,mw2,mw4,mw11],me287),by decide +kernel⟩
def q925 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw103,mw11],me287),by decide +kernel⟩
def q926 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw64,mw1,mw2,mw4,mw11],me401),by decide +kernel⟩
def q927 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw98,mw4,mw11],me401),by decide +kernel⟩
def q928 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw82,mw1,mw2,mw4,mw11],me402),by decide +kernel⟩
def q929 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw99,mw2,mw4,mw11],me402),by decide +kernel⟩
def q930 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw2,mw15,mw4,mw75],me403),by decide +kernel⟩
def q931 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw2,mw15,mw4,mw76],me404),by decide +kernel⟩
def q932 : Closed 5 7 := ⟨([mw0,mw3,mw77,mw5,mw2,mw15,mw4],me405),by decide +kernel⟩
def q933 : Closed 5 7 := ⟨([mw0,mw3,mw14,mw5,mw9,mw2,mw15,mw4],me406),by decide +kernel⟩
def q934 : Closed 5 7 := ⟨([mw0,mw3,mw14,mw5,mw20,mw2,mw15,mw4],me407),by decide +kernel⟩
def q935 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw134],me408),by decide +kernel⟩
def q936 : Closed 5 7 := ⟨([mw0,mw3,mw135,mw5,mw1,mw2,mw4],me409),by decide +kernel⟩
def q937 : Closed 5 7 := ⟨([mw0,mw3,mw29,mw5,mw20,mw1,mw2,mw4],me410),by decide +kernel⟩
def q938 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw198],me411),by decide +kernel⟩
def q939 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw198,mw75],me411),by decide +kernel⟩
def q940 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw259,mw1,mw2,mw4],me411),by decide +kernel⟩
def q941 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw259,mw1,mw2,mw4,mw75],me411),by decide +kernel⟩
def q942 : Closed 5 7 := ⟨([mw0,mw3,mw260,mw5,mw1,mw2,mw4],me412),by decide +kernel⟩
def q943 : Closed 5 7 := ⟨([mw0,mw3,mw260,mw5,mw1,mw2,mw4,mw75],me412),by decide +kernel⟩
def q944 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw261,mw1,mw2,mw4],me412),by decide +kernel⟩
def q945 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw261,mw1,mw2,mw4,mw75],me412),by decide +kernel⟩
def q946 : Closed 5 7 := ⟨([mw3,mw5,mw9,mw1,mw2,mw4,mw75],me413),by decide +kernel⟩
def q947 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw22,mw75],me363),by decide +kernel⟩
def q948 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw5,mw1,mw2,mw4,mw75],me364),by decide +kernel⟩
def q949 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw20,mw1,mw2,mw4,mw75],me410),by decide +kernel⟩
def q950 : Closed 5 7 := ⟨([mw0,mw3,mw14,mw5,mw1,mw2,mw4,mw198],me411),by decide +kernel⟩
def q951 : Closed 5 7 := ⟨([mw0,mw3,mw14,mw5,mw259,mw1,mw2,mw4],me411),by decide +kernel⟩
def q952 : Closed 5 7 := ⟨([mw0,mw3,mw260,mw14,mw5,mw1,mw2,mw4],me412),by decide +kernel⟩
def q953 : Closed 5 7 := ⟨([mw0,mw3,mw14,mw5,mw261,mw1,mw2,mw4],me412),by decide +kernel⟩
def q954 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw76,mw75],me414),by decide +kernel⟩
def q955 : Closed 5 7 := ⟨([mw0,mw3,mw77,mw5,mw1,mw2,mw4,mw75],me415),by decide +kernel⟩
def q956 : Closed 5 7 := ⟨([mw3,mw14,mw5,mw9,mw1,mw2,mw4,mw75],me413),by decide +kernel⟩
def q957 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw262],me416),by decide +kernel⟩
def q958 : Closed 5 7 := ⟨([mw0,mw3,mw264,mw5,mw1,mw2,mw4],me417),by decide +kernel⟩
def q959 : Closed 5 7 := ⟨([mw0,mw3,mw66,mw5,mw9,mw1,mw2,mw4],me418),by decide +kernel⟩
def q960 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw198],me419),by decide +kernel⟩
def q961 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw198,mw76],me419),by decide +kernel⟩
def q962 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw265,mw1,mw2,mw4],me419),by decide +kernel⟩
def q963 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw265,mw1,mw2,mw4,mw76],me419),by decide +kernel⟩
def q964 : Closed 5 7 := ⟨([mw0,mw266,mw3,mw5,mw1,mw2,mw4],me420),by decide +kernel⟩
def q965 : Closed 5 7 := ⟨([mw0,mw266,mw3,mw5,mw1,mw2,mw4,mw76],me420),by decide +kernel⟩
def q966 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw267,mw1,mw2,mw4],me420),by decide +kernel⟩
def q967 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw267,mw1,mw2,mw4,mw76],me420),by decide +kernel⟩
def q968 : Closed 5 7 := ⟨([mw0,mw5,mw20,mw1,mw2,mw4,mw76],me421),by decide +kernel⟩
def q969 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw5,mw1,mw2,mw4,mw76],me422),by decide +kernel⟩
def q970 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw9,mw1,mw2,mw4,mw76],me418),by decide +kernel⟩
def q971 : Closed 5 7 := ⟨([mw0,mw3,mw14,mw5,mw1,mw2,mw4,mw198],me419),by decide +kernel⟩
def q972 : Closed 5 7 := ⟨([mw0,mw3,mw14,mw5,mw265,mw1,mw2,mw4],me419),by decide +kernel⟩
def q973 : Closed 5 7 := ⟨([mw0,mw266,mw3,mw14,mw5,mw1,mw2,mw4],me420),by decide +kernel⟩
def q974 : Closed 5 7 := ⟨([mw0,mw3,mw14,mw5,mw267,mw1,mw2,mw4],me420),by decide +kernel⟩
def q975 : Closed 5 7 := ⟨([mw0,mw3,mw77,mw5,mw1,mw2,mw4,mw76],me423),by decide +kernel⟩
def q976 : Closed 5 7 := ⟨([mw0,mw14,mw5,mw20,mw1,mw2,mw4,mw76],me421),by decide +kernel⟩
def q977 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw268],me424),by decide +kernel⟩
def q978 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw269],me425),by decide +kernel⟩
def q979 : Closed 5 7 := ⟨([mw0,mw3,mw260,mw5,mw1,mw2,mw4],me426),by decide +kernel⟩
def q980 : Closed 5 7 := ⟨([mw0,mw3,mw260,mw77,mw5,mw1,mw2,mw4],me426),by decide +kernel⟩
def q981 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw270],me426),by decide +kernel⟩
def q982 : Closed 5 7 := ⟨([mw0,mw3,mw77,mw5,mw1,mw2,mw4,mw270],me426),by decide +kernel⟩
def q983 : Closed 5 7 := ⟨([mw0,mw266,mw3,mw5,mw1,mw2,mw4],me427),by decide +kernel⟩
def q984 : Closed 5 7 := ⟨([mw0,mw266,mw3,mw77,mw5,mw1,mw2,mw4],me427),by decide +kernel⟩
def q985 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw271],me427),by decide +kernel⟩
def q986 : Closed 5 7 := ⟨([mw0,mw3,mw77,mw5,mw1,mw2,mw4,mw271],me427),by decide +kernel⟩
def q987 : Closed 5 7 := ⟨([mw0,mw3,mw77,mw5,mw9,mw1,mw2],me428),by decide +kernel⟩
def q988 : Closed 5 7 := ⟨([mw0,mw3,mw77,mw5,mw20,mw1,mw2],me429),by decide +kernel⟩
def q989 : Closed 5 7 := ⟨([mw0,mw3,mw77,mw5,mw1,mw2,mw4,mw22],me422),by decide +kernel⟩
def q990 : Closed 5 7 := ⟨([mw0,mw3,mw260,mw14,mw5,mw1,mw2,mw4],me426),by decide +kernel⟩
def q991 : Closed 5 7 := ⟨([mw0,mw3,mw14,mw5,mw1,mw2,mw4,mw270],me426),by decide +kernel⟩
def q992 : Closed 5 7 := ⟨([mw0,mw266,mw3,mw14,mw5,mw1,mw2,mw4],me427),by decide +kernel⟩
def q993 : Closed 5 7 := ⟨([mw0,mw3,mw14,mw5,mw1,mw2,mw4,mw271],me427),by decide +kernel⟩
def q994 : Closed 5 7 := ⟨([mw0,mw3,mw77,mw14,mw5,mw9,mw1,mw2],me428),by decide +kernel⟩
def q995 : Closed 5 7 := ⟨([mw0,mw3,mw77,mw14,mw5,mw20,mw1,mw2],me429),by decide +kernel⟩
def q996 : Closed 5 7 := ⟨([mw0,mw3,mw14,mw5,mw1,mw2,mw4,mw46],me430),by decide +kernel⟩
def q997 : Closed 5 7 := ⟨([mw0,mw3,mw14,mw5,mw106,mw1,mw2,mw4],me430),by decide +kernel⟩
def q998 : Closed 5 7 := ⟨([mw0,mw102,mw3,mw14,mw5,mw1,mw2,mw4],me431),by decide +kernel⟩
def q999 : Closed 5 7 := ⟨([mw0,mw3,mw14,mw5,mw109,mw1,mw2,mw4],me431),by decide +kernel⟩
def q1000 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw14,mw1,mw2,mw4,mw22],me432),by decide +kernel⟩
def q1001 : Closed 5 7 := ⟨([mw0,mw14,mw5,mw20,mw1,mw2,mw4,mw22],me433),by decide +kernel⟩
def q1002 : Closed 5 7 := ⟨([mw0,mw3,mw53,mw14,mw5,mw1,mw2,mw4],me434),by decide +kernel⟩
def q1003 : Closed 5 7 := ⟨([mw0,mw3,mw14,mw5,mw1,mw2,mw4,mw114],me434),by decide +kernel⟩
def q1004 : Closed 5 7 := ⟨([mw0,mw102,mw3,mw14,mw5,mw1,mw2,mw4],me435),by decide +kernel⟩
def q1005 : Closed 5 7 := ⟨([mw0,mw3,mw14,mw5,mw1,mw2,mw4,mw117],me435),by decide +kernel⟩
def q1006 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw14,mw5,mw9,mw1,mw2],me436),by decide +kernel⟩
def q1007 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw14,mw5,mw20,mw1,mw2],me437),by decide +kernel⟩
def q1008 : Closed 5 7 := ⟨([mw0,mw3,mw129,mw5,mw1,mw2,mw4],me438),by decide +kernel⟩
def q1009 : Closed 5 7 := ⟨([mw0,mw3,mw129,mw5,mw9,mw1,mw2,mw4],me438),by decide +kernel⟩
def q1010 : Closed 5 7 := ⟨([mw272,mw0,mw3,mw5,mw1,mw2,mw4],me438),by decide +kernel⟩
def q1011 : Closed 5 7 := ⟨([mw0,mw3,mw260,mw5,mw1,mw2,mw4],me438),by decide +kernel⟩
def q1012 : Closed 5 7 := ⟨([mw0,mw3,mw260,mw5,mw9,mw1,mw2,mw4],me438),by decide +kernel⟩
def q1013 : Closed 5 7 := ⟨([mw0,mw3,mw260,mw14,mw5,mw1,mw2,mw4],me438),by decide +kernel⟩
def q1014 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw273],me438),by decide +kernel⟩
def q1015 : Closed 5 7 := ⟨([mw0,mw3,mw14,mw5,mw1,mw2,mw4,mw273],me438),by decide +kernel⟩
def q1016 : Closed 5 7 := ⟨([mw0,mw3,mw53,mw14,mw5,mw1,mw2,mw4],me439),by decide +kernel⟩
def q1017 : Closed 5 7 := ⟨([mw0,mw3,mw14,mw5,mw1,mw2,mw4,mw54],me439),by decide +kernel⟩
def q1018 : Closed 5 7 := ⟨([mw0,mw3,mw14,mw5,mw42,mw1,mw2,mw4],me440),by decide +kernel⟩
def q1019 : Closed 5 7 := ⟨([mw0,mw3,mw14,mw5,mw1,mw2,mw4,mw50],me440),by decide +kernel⟩
def q1020 : Closed 5 7 := ⟨([mw0,mw3,mw14,mw5,mw20,mw9,mw1,mw2],me441),by decide +kernel⟩
def q1021 : Closed 5 7 := ⟨([mw0,mw3,mw263,mw5,mw1,mw2,mw4],me442),by decide +kernel⟩
def q1022 : Closed 5 7 := ⟨([mw0,mw3,mw263,mw5,mw20,mw1,mw2,mw4],me442),by decide +kernel⟩
def q1023 : Closed 5 7 := ⟨([mw274,mw0,mw3,mw5,mw1,mw2,mw4],me442),by decide +kernel⟩
def q1024 : Closed 5 7 := ⟨([mw0,mw266,mw3,mw5,mw1,mw2,mw4],me442),by decide +kernel⟩
def q1025 : Closed 5 7 := ⟨([mw0,mw266,mw3,mw5,mw20,mw1,mw2,mw4],me442),by decide +kernel⟩
def q1026 : Closed 5 7 := ⟨([mw0,mw266,mw3,mw14,mw5,mw1,mw2,mw4],me442),by decide +kernel⟩
def q1027 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw275],me442),by decide +kernel⟩
def q1028 : Closed 5 7 := ⟨([mw0,mw3,mw14,mw5,mw1,mw2,mw4,mw275],me442),by decide +kernel⟩
def q1029 : Closed 5 7 := ⟨([mw0,mw102,mw3,mw14,mw5,mw1,mw2,mw4],me443),by decide +kernel⟩
def q1030 : Closed 5 7 := ⟨([mw0,mw3,mw14,mw5,mw1,mw2,mw4,mw103],me443),by decide +kernel⟩
def q1031 : Closed 5 7 := ⟨([mw0,mw3,mw14,mw5,mw42,mw1,mw2,mw4],me444),by decide +kernel⟩
def q1032 : Closed 5 7 := ⟨([mw0,mw3,mw14,mw5,mw1,mw2,mw4,mw97],me444),by decide +kernel⟩
def q1033 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw141,mw4],me445),by decide +kernel⟩
def q1034 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw142,mw2,mw4],me446),by decide +kernel⟩
def q1035 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw143,mw1,mw2,mw4],me447),by decide +kernel⟩
def q1036 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw20,mw1,mw2,mw31,mw4],me448),by decide +kernel⟩
def q1037 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw200,mw2,mw4],me449),by decide +kernel⟩
def q1038 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw200,mw78,mw2,mw4],me449),by decide +kernel⟩
def q1039 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw276,mw4],me449),by decide +kernel⟩
def q1040 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw78,mw2,mw276,mw4],me449),by decide +kernel⟩
def q1041 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw277,mw1,mw2,mw4],me450),by decide +kernel⟩
def q1042 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw277,mw1,mw78,mw2,mw4],me450),by decide +kernel⟩
def q1043 : Closed 5 7 := ⟨([mw0,mw278,mw3,mw5,mw1,mw2,mw4],me450),by decide +kernel⟩
def q1044 : Closed 5 7 := ⟨([mw0,mw278,mw3,mw5,mw1,mw78,mw2,mw4],me450),by decide +kernel⟩
def q1045 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw78,mw2,mw12,mw4],me451),by decide +kernel⟩
def q1046 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw13,mw78,mw2,mw4],me452),by decide +kernel⟩
def q1047 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw78,mw2,mw4,mw22],me369),by decide +kernel⟩
def q1048 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw5,mw1,mw78,mw2,mw4],me370),by decide +kernel⟩
def q1049 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw20,mw1,mw78,mw2,mw4],me448),by decide +kernel⟩
def q1050 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw200,mw2,mw15,mw4],me449),by decide +kernel⟩
def q1051 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw276,mw15,mw4],me449),by decide +kernel⟩
def q1052 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw277,mw1,mw2,mw15,mw4],me450),by decide +kernel⟩
def q1053 : Closed 5 7 := ⟨([mw0,mw278,mw3,mw5,mw1,mw2,mw15,mw4],me450),by decide +kernel⟩
def q1054 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw78,mw79,mw4],me453),by decide +kernel⟩
def q1055 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw80,mw78,mw2,mw4],me454),by decide +kernel⟩
def q1056 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw81,mw1,mw78,mw2,mw4],me455),by decide +kernel⟩
def q1057 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw79,mw4,mw22],me456),by decide +kernel⟩
def q1058 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw5,mw1,mw79,mw4],me457),by decide +kernel⟩
def q1059 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw9,mw1,mw79,mw4],me458),by decide +kernel⟩
def q1060 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw20,mw1,mw79,mw4],me459),by decide +kernel⟩
def q1061 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw80,mw79,mw4],me460),by decide +kernel⟩
def q1062 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw81,mw1,mw79,mw4],me461),by decide +kernel⟩
def q1063 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw9,mw1,mw79,mw15,mw4],me458),by decide +kernel⟩
def q1064 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw20,mw1,mw79,mw15,mw4],me459),by decide +kernel⟩
def q1065 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw279,mw2,mw4],me462),by decide +kernel⟩
def q1066 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw280,mw4],me463),by decide +kernel⟩
def q1067 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw282,mw1,mw2,mw4],me464),by decide +kernel⟩
def q1068 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw9,mw1,mw2,mw68,mw4],me465),by decide +kernel⟩
def q1069 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw200,mw2,mw4],me466),by decide +kernel⟩
def q1070 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw200,mw80,mw2,mw4],me466),by decide +kernel⟩
def q1071 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw283,mw4],me466),by decide +kernel⟩
def q1072 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw80,mw2,mw283,mw4],me466),by decide +kernel⟩
def q1073 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw284,mw1,mw2,mw4],me467),by decide +kernel⟩
def q1074 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw284,mw1,mw80,mw2,mw4],me467),by decide +kernel⟩
def q1075 : Closed 5 7 := ⟨([mw0,mw3,mw285,mw5,mw1,mw2,mw4],me467),by decide +kernel⟩
def q1076 : Closed 5 7 := ⟨([mw0,mw3,mw285,mw5,mw1,mw80,mw2,mw4],me467),by decide +kernel⟩
def q1077 : Closed 5 7 := ⟨([mw0,mw5,mw1,mw80,mw2,mw4,mw22],me468),by decide +kernel⟩
def q1078 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw13,mw80,mw2,mw4],me469),by decide +kernel⟩
def q1079 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw5,mw1,mw80,mw2,mw4],me470),by decide +kernel⟩
def q1080 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw9,mw1,mw80,mw2,mw4],me465),by decide +kernel⟩
def q1081 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw200,mw2,mw15,mw4],me466),by decide +kernel⟩
def q1082 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw15,mw283,mw4],me466),by decide +kernel⟩
def q1083 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw284,mw1,mw2,mw15,mw4],me467),by decide +kernel⟩
def q1084 : Closed 5 7 := ⟨([mw0,mw3,mw285,mw5,mw1,mw2,mw15,mw4],me467),by decide +kernel⟩
def q1085 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw81,mw1,mw80,mw2,mw4],me471),by decide +kernel⟩
def q1086 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw286],me472),by decide +kernel⟩
def q1087 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw287,mw4],me473),by decide +kernel⟩
def q1088 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw288],me474),by decide +kernel⟩
def q1089 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw277,mw1,mw2,mw4],me475),by decide +kernel⟩
def q1090 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw277,mw81,mw1,mw2,mw4],me475),by decide +kernel⟩
def q1091 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw289],me475),by decide +kernel⟩
def q1092 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw81,mw1,mw2,mw4,mw289],me475),by decide +kernel⟩
def q1093 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw284,mw1,mw2,mw4],me476),by decide +kernel⟩
def q1094 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw284,mw81,mw1,mw2,mw4],me476),by decide +kernel⟩
def q1095 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw4,mw290],me476),by decide +kernel⟩
def q1096 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw81,mw1,mw2,mw4,mw290],me476),by decide +kernel⟩
def q1097 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw5,mw81,mw1,mw2],me477),by decide +kernel⟩
def q1098 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw81,mw2,mw12,mw4],me478),by decide +kernel⟩
def q1099 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw81,mw1,mw2,mw4,mw22],me470),by decide +kernel⟩
def q1100 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw277,mw1,mw2,mw15,mw4],me475),by decide +kernel⟩
def q1101 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw15,mw4,mw289],me475),by decide +kernel⟩
def q1102 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw284,mw1,mw2,mw15,mw4],me476),by decide +kernel⟩
def q1103 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw15,mw4,mw290],me476),by decide +kernel⟩
def q1104 : Closed 5 7 := ⟨([mw67,mw0,mw3,mw2,mw15,mw4],me479),by decide +kernel⟩
def q1105 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw63,mw2,mw15,mw4],me480),by decide +kernel⟩
def q1106 : Closed 5 7 := ⟨([mw0,mw3,mw65,mw5,mw2,mw15,mw4],me481),by decide +kernel⟩
def q1107 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw9,mw2,mw15,mw12,mw4],me482),by decide +kernel⟩
def q1108 : Closed 5 7 := ⟨([mw72,mw0,mw3,mw2,mw15,mw4],me483),by decide +kernel⟩
def q1109 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw2,mw15,mw4,mw69],me484),by decide +kernel⟩
def q1110 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw2,mw15,mw4,mw70],me485),by decide +kernel⟩
def q1111 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw15,mw4,mw46],me430),by decide +kernel⟩
def q1112 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw106,mw1,mw2,mw15,mw4],me430),by decide +kernel⟩
def q1113 : Closed 5 7 := ⟨([mw0,mw102,mw3,mw5,mw1,mw2,mw15,mw4],me431),by decide +kernel⟩
def q1114 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw109,mw1,mw2,mw15,mw4],me431),by decide +kernel⟩
def q1115 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw1,mw2,mw15,mw4,mw22],me432),by decide +kernel⟩
def q1116 : Closed 5 7 := ⟨([mw0,mw5,mw20,mw1,mw2,mw15,mw4,mw22],me433),by decide +kernel⟩
def q1117 : Closed 5 7 := ⟨([mw0,mw3,mw53,mw5,mw1,mw2,mw15,mw4],me434),by decide +kernel⟩
def q1118 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw15,mw4,mw114],me434),by decide +kernel⟩
def q1119 : Closed 5 7 := ⟨([mw0,mw102,mw3,mw5,mw1,mw2,mw15,mw4],me435),by decide +kernel⟩
def q1120 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw15,mw4,mw117],me435),by decide +kernel⟩
def q1121 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw5,mw9,mw1,mw2,mw15],me436),by decide +kernel⟩
def q1122 : Closed 5 7 := ⟨([mw0,mw3,mw24,mw5,mw20,mw1,mw2,mw15],me437),by decide +kernel⟩
def q1123 : Closed 5 7 := ⟨([mw0,mw130,mw3,mw5,mw1,mw2,mw4],me486),by decide +kernel⟩
def q1124 : Closed 5 7 := ⟨([mw0,mw130,mw3,mw5,mw9,mw1,mw2,mw4],me486),by decide +kernel⟩
def q1125 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw291,mw4],me486),by decide +kernel⟩
def q1126 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw277,mw1,mw2,mw4],me486),by decide +kernel⟩
def q1127 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw277,mw9,mw1,mw2,mw4],me486),by decide +kernel⟩
def q1128 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw277,mw1,mw2,mw15,mw4],me486),by decide +kernel⟩
def q1129 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw292,mw1,mw2,mw4],me486),by decide +kernel⟩
def q1130 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw292,mw1,mw2,mw15,mw4],me486),by decide +kernel⟩
def q1131 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw27,mw2,mw15,mw4],me487),by decide +kernel⟩
def q1132 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw27,mw9,mw2,mw15,mw4],me487),by decide +kernel⟩
def q1133 : Closed 5 7 := ⟨([mw0,mw3,mw53,mw5,mw1,mw2,mw15,mw4],me439),by decide +kernel⟩
def q1134 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw15,mw4,mw54],me439),by decide +kernel⟩
def q1135 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw42,mw1,mw2,mw15,mw4],me440),by decide +kernel⟩
def q1136 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw15,mw4,mw50],me440),by decide +kernel⟩
def q1137 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw20,mw9,mw1,mw2,mw15],me441),by decide +kernel⟩
def q1138 : Closed 5 7 := ⟨([mw0,mw281,mw3,mw5,mw1,mw2,mw4],me488),by decide +kernel⟩
def q1139 : Closed 5 7 := ⟨([mw0,mw281,mw3,mw5,mw20,mw1,mw2,mw4],me488),by decide +kernel⟩
def q1140 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw293,mw4],me488),by decide +kernel⟩
def q1141 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw284,mw1,mw2,mw4],me488),by decide +kernel⟩
def q1142 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw284,mw20,mw1,mw2,mw4],me488),by decide +kernel⟩
def q1143 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw284,mw1,mw2,mw15,mw4],me488),by decide +kernel⟩
def q1144 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw294,mw1,mw2,mw4],me488),by decide +kernel⟩
def q1145 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw294,mw1,mw2,mw15,mw4],me488),by decide +kernel⟩
def q1146 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw64,mw2,mw15,mw4],me489),by decide +kernel⟩
def q1147 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw64,mw20,mw2,mw15,mw4],me489),by decide +kernel⟩
def q1148 : Closed 5 7 := ⟨([mw0,mw102,mw3,mw5,mw1,mw2,mw15,mw4],me443),by decide +kernel⟩
def q1149 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw15,mw4,mw103],me443),by decide +kernel⟩
def q1150 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw42,mw1,mw2,mw15,mw4],me444),by decide +kernel⟩
def q1151 : Closed 5 7 := ⟨([mw0,mw3,mw5,mw1,mw2,mw15,mw4,mw97],me444),by decide +kernel⟩
def b0 := link 5 8 ([mw25,mw3,mw0,mw1,mw2,mw4,mw5],me14) [q0] (by decide +kernel)
def b1 := link 5 8 ([mw26,mw3,mw0,mw1,mw2,mw4,mw5],me14) [q1,q2,q3,q4,q5,q6] (by decide +kernel)
def b2 := link 5 8 ([mw27,mw4,mw0,mw1,mw2,mw3,mw5],me15) [q7] (by decide +kernel)
def b3 := link 5 8 ([mw28,mw4,mw0,mw1,mw2,mw3,mw5],me15) [q8,q9,q10,q11,q12,q13] (by decide +kernel)
def b4 := link 5 8 ([mw29,mw5,mw0,mw1,mw2,mw3,mw4],me16) [q14,q15,q16] (by decide +kernel)
def b5 := link 5 8 ([mw30,mw5,mw0,mw1,mw2,mw3,mw4],me16) [q17,q18,q19,q20,q21,q22,q23,q24,q25,q26] (by decide +kernel)
def b6 := link 5 8 ([mw31,mw5,mw0,mw1,mw2,mw3,mw4],me16) [q27,q28,q29,q30] (by decide +kernel)
def b7 := link 5 8 ([mw32,mw5,mw0,mw1,mw2,mw3,mw4],me16) [q31] (by decide +kernel)
def b8 := link 5 8 ([mw11,mw5,mw6,mw1,mw2,mw3,mw4],me17) [q32,q33,q34,q35,q24,q36,q37,q3,q10,q38] (by decide +kernel)
def b9 := link 5 8 ([mw12,mw3,mw6,mw0,mw2,mw4,mw5],me18) [q39,q11] (by decide +kernel)
def b10 := link 5 8 ([mw13,mw4,mw6,mw0,mw2,mw3,mw5],me19) [q40,q4] (by decide +kernel)
def b11 := link 5 8 ([mw15,mw5,mw6,mw0,mw2,mw3,mw4],me20) [q41,q42,q25,q5,q12,q43] (by decide +kernel)
def b12 := link 5 8 ([mw20,mw3,mw4,mw6,mw0,mw1,mw2,mw5],me21) [q44,q45,q46,q47,q48,q49,q50,q51,q52,q53,q54,q55,q56,q16,q26,q30,q31,q38,q43] (by decide +kernel)
def b13 := link 5 8 ([mw22,mw3,mw5,mw6,mw0,mw1,mw2,mw4],me22) [q57,q58,q59,q60,q61,q62,q55,q36,q63,q13] (by decide +kernel)
def b14 := link 5 8 ([mw24,mw4,mw5,mw6,mw0,mw1,mw2,mw3],me23) [q64,q65,q66,q67,q68,q69,q56,q37,q63,q6] (by decide +kernel)
def b15 := link 5 8 ([mw25,mw1,mw0,mw3,mw2,mw4,mw5],me24) [q70,q71,q72,q73,q74,q75,q76,q77,q78,q79,q80,q81] (by decide +kernel)
def b16 := link 5 8 ([mw25,mw8,mw1,mw0,mw3,mw2,mw4,mw5],me24) [q82,q83,q84,q85,q86,q87,q88,q89,q90,q91,q92,q93,q94,q95] (by decide +kernel)
def b17 := link 5 8 ([mw40,mw1,mw0,mw3,mw2,mw4,mw5],me24) [q96,q97,q98,q99,q100,q101,q102] (by decide +kernel)
def b18 := link 5 8 ([mw33,mw2,mw0,mw3,mw1,mw4,mw5],me25) [q103,q104,q105,q106,q107,q108,q109,q110,q111,q112,q113,q114] (by decide +kernel)
def b19 := link 5 8 ([mw33,mw8,mw2,mw0,mw3,mw1,mw4,mw5],me25) [q115,q116,q117,q118,q119,q120,q121,q122,q123,q124,q125,q126,q127,q128] (by decide +kernel)
def b20 := link 5 8 ([mw41,mw2,mw0,mw3,mw1,mw4,mw5],me25) [q129,q130,q131,q132,q133,q134,q135] (by decide +kernel)
def b21 := link 5 8 ([mw42,mw4,mw0,mw3,mw1,mw2,mw5],me26) [q136,q137,q138,q139,q140,q141,q142,q143,q144,q145,q146,q147,q148,q149,q150,q151,q152,q153,q154,q155,q156,q157,q158] (by decide +kernel)
def b22 := link 5 8 ([mw42,mw8,mw4,mw0,mw3,mw1,mw2,mw5],me26) [q159,q160,q161,q162,q163,q164,q165,q166,q88,q121,q167,q168,q169,q170,q171] (by decide +kernel)
def b23 := link 5 8 ([mw43,mw4,mw0,mw3,mw1,mw2,mw5],me26) [q172,q173,q174,q175,q176,q177,q178,q179,q180,q181,q182,q183,q184] (by decide +kernel)
def b24 := link 5 8 ([mw44,mw5,mw0,mw3,mw1,mw2,mw4],me27) [q185,q186,q187,q188,q189,q190,q191,q192,q193,q194,q195,q196,q197,q198] (by decide +kernel)
def b25 := link 5 8 ([mw44,mw8,mw5,mw0,mw3,mw1,mw2,mw4],me27) [q199,q200,q201,q202,q203,q204,q205,q206,q207,q208,q209,q210,q200,q167,q211,q212,q213,q214,q215,q216] (by decide +kernel)
def b26 := link 5 8 ([mw45,mw5,mw0,mw3,mw1,mw2,mw4],me27) [q217,q218,q219,q220,q221,q222,q223,q224,q225,q226,q227,q228,q229,q230,q231] (by decide +kernel)
def b27 := link 5 8 ([mw46,mw5,mw0,mw3,mw1,mw2,mw4],me27) [q232,q233,q234,q235,q236,q237,q238,q239,q240,q241,q242,q243,q244,q245,q246,q247,q248,q249,q250,q251,q252,q253,q254,q255,q256,q257,q258,q259,q260,q261] (by decide +kernel)
def b28 := link 5 8 ([mw46,mw8,mw5,mw0,mw3,mw1,mw2,mw4],me27) [q217,q200,q262,q263,q264,q265,q266,q267,q268,q269,q270,q271,q272,q273,q274,q275,q200,q276,q89,q122,q168,q277,q278,q279,q280,q281,q282] (by decide +kernel)
def b29 := link 5 8 ([mw47,mw5,mw0,mw3,mw1,mw2,mw4],me27) [q199,q283,q284,q285,q286,q287,q288,q289,q290,q291,q292,q293,q294,q295] (by decide +kernel)
def b30 := link 5 8 ([mw9,mw4,mw8,mw3,mw1,mw2,mw5],me28) [q296,q297,q298,q299,q300,q301,q302,q303,q92,q125,q215,q258,q281,q292,q304,q305,q306,q307,q308] (by decide +kernel)
def b31 := link 5 8 ([mw11,mw5,mw8,mw3,mw1,mw2,mw4],me29) [q194,q211,q309,q310,q311,q312,q313,q314,q315,q316,q317,q194,q211,q277,q227,q228,q318,q319,q320,q321,q322,q323,q324,q325,q326,q327,q79,q93,q100,q112,q126,q133,q153,q170,q179,q328,q329,q330] (by decide +kernel)
def b32 := link 5 8 ([mw20,mw4,mw8,mw0,mw1,mw2,mw5],me30) [q331,q332,q333,q334,q335,q336,q302,q337,q94,q127,q216,q259,q282,q293,q328,q338,q339,q340,q341] (by decide +kernel)
def b33 := link 5 8 ([mw22,mw5,mw8,mw0,mw1,mw2,mw4],me31) [q195,q212,q342,q343,q344,q345,q346,q347,q348,q349,q350,q195,q212,q278,q229,q230,q318,q319,q351,q352,q353,q354,q355,q356,q357,q358,q80,q95,q101,q113,q128,q134,q154,q171,q180,q304,q359,q360] (by decide +kernel)
def b34 := link 5 8 ([mw13,mw1,mw4,mw8,mw0,mw3,mw2,mw5],me32) [q44,q361,q362,q363,q364,q365,q366,q367,q368,q369,q77,q90,q370,q176,q371,q260,q294,q329,q359] (by decide +kernel)
def b35 := link 5 8 ([mw14,mw1,mw5,mw8,mw0,mw3,mw2,mw4],me33) [q372,q373,q374,q375,q376,q377,q378,q379,q380,q381,q382,q383,q384,q385,q386,q372,q250,q286,q320,q351,q155,q181,q305,q338] (by decide +kernel)
def b36 := link 5 8 ([mw15,mw1,mw5,mw8,mw0,mw3,mw2,mw4],me33) [q372,q387,q388,q389,q390,q391,q392,q393,q394,q395,q396,q397,q398,q372,q78,q91,q370,q251,q287,q321,q352,q156,q182,q306,q339] (by decide +kernel)
def b37 := link 5 8 ([mw17,mw2,mw4,mw8,mw0,mw3,mw1,mw5],me34) [q399,q400,q401,q402,q403,q404,q405,q406,q407,q408,q110,q123,q409,q177,q410,q261,q295,q330,q360] (by decide +kernel)
def b38 := link 5 8 ([mw18,mw2,mw5,mw8,mw0,mw3,mw1,mw4],me35) [q411,q412,q413,q414,q415,q416,q417,q418,q419,q420,q421,q422,q423,q424,q425,q411,q252,q288,q322,q353,q157,q183,q307,q340] (by decide +kernel)
def b39 := link 5 8 ([mw19,mw2,mw5,mw8,mw0,mw3,mw1,mw4],me35) [q411,q426,q427,q428,q429,q430,q431,q432,q433,q434,q435,q436,q437,q411,q111,q124,q409,q253,q289,q323,q354,q158,q184,q308,q341] (by decide +kernel)
def b40 := link 5 8 ([mw23,mw4,mw5,mw8,mw0,mw3,mw1,mw2],me36) [q438,q439,q440,q441,q442,q443,q444,q445,q446,q447,q448,q449,q450,q451,q452,q453,q454,q438,q178,q196,q213,q254,q255,q279,q290,q324,q325,q355,q356] (by decide +kernel)
def b41 := link 5 8 ([mw24,mw4,mw5,mw8,mw0,mw3,mw1,mw2],me36) [q438,q455,q456,q457,q458,q459,q460,q461,q462,q463,q464,q465,q466,q467,q468,q469,q470,q471,q472,q438,q152,q169,q303,q337,q371,q410,q197,q198,q214,q256,q257,q280,q231,q291,q326,q327,q357,q358,q81,q102,q114,q135] (by decide +kernel)
def b42 := link 5 8 ([mw11,mw10,mw5,mw1,mw2,mw3,mw4],me37) [q473,q474,q475,q476,q477,q478,q479,q480,q481] (by decide +kernel)
def b43 := link 5 8 ([mw29,mw1,mw0,mw5,mw2,mw3,mw4],me38) [q482,q483,q484] (by decide +kernel)
def b44 := link 5 8 ([mw55,mw1,mw0,mw5,mw2,mw3,mw4],me38) [q485,q486,q487,q488] (by decide +kernel)
def b45 := link 5 8 ([mw37,mw2,mw0,mw5,mw1,mw3,mw4],me39) [q489,q490,q491] (by decide +kernel)
def b46 := link 5 8 ([mw56,mw2,mw0,mw5,mw1,mw3,mw4],me39) [q492,q493,q494,q495] (by decide +kernel)
def b47 := link 5 8 ([mw44,mw3,mw0,mw5,mw1,mw2,mw4],me40) [q496,q497] (by decide +kernel)
def b48 := link 5 8 ([mw57,mw3,mw0,mw5,mw1,mw2,mw4],me40) [q498,q499,q500,q501,q502,q477,q503,q504,q505] (by decide +kernel)
def b49 := link 5 8 ([mw57,mw10,mw3,mw0,mw5,mw1,mw2,mw4],me40) [q506,q507,q477,q508,q509,q510] (by decide +kernel)
def b50 := link 5 8 ([mw51,mw4,mw0,mw5,mw1,mw2,mw3],me41) [q511,q512] (by decide +kernel)
def b51 := link 5 8 ([mw58,mw4,mw0,mw5,mw1,mw2,mw3],me41) [q513,q514,q515,q516,q517,q478,q518,q519,q520] (by decide +kernel)
def b52 := link 5 8 ([mw58,mw10,mw4,mw0,mw5,mw1,mw2,mw3],me41) [q521,q522,q478,q508,q523,q524] (by decide +kernel)
def b53 := link 5 8 ([mw11,mw5,mw10,mw1,mw2,mw3,mw4],me37) [q473,q474,q475,q476,q479,q480,q477,q478,q481] (by decide +kernel)
def b54 := link 5 8 ([mw21,mw3,mw10,mw0,mw1,mw2,mw4],me42) [q525,q518] (by decide +kernel)
def b55 := link 5 8 ([mw22,mw3,mw10,mw0,mw1,mw2,mw4],me42) [q526,q527,q528,q529,q530,q479,q512,q519,q524] (by decide +kernel)
def b56 := link 5 8 ([mw22,mw5,mw3,mw10,mw0,mw1,mw2,mw4],me42) [q531,q532,q479,q533,q534,q520] (by decide +kernel)
def b57 := link 5 8 ([mw23,mw4,mw10,mw0,mw1,mw2,mw3],me43) [q535,q503] (by decide +kernel)
def b58 := link 5 8 ([mw24,mw4,mw10,mw0,mw1,mw2,mw3],me43) [q536,q537,q538,q539,q540,q480,q497,q504,q510] (by decide +kernel)
def b59 := link 5 8 ([mw24,mw5,mw4,mw10,mw0,mw1,mw2,mw3],me43) [q541,q542,q480,q533,q543,q505] (by decide +kernel)
def b60 := link 5 8 ([mw20,mw3,mw4,mw10,mw0,mw5,mw1,mw2],me44) [q439,q544,q545,q546,q547,q548,q549,q550,q551,q552,q553,q554,q555,q556,q557,q502,q509,q530,q534,q517,q523,q540,q543,q481,q484,q488,q491,q495,q481] (by decide +kernel)
def b61 := link 5 8 ([mw10,mw11,mw5,mw1,mw2,mw3,mw4],me37) [q477,q478,q473,q474,q475,q476,q479,q480,q481] (by decide +kernel)
def b62 := link 5 8 ([mw31,mw1,mw0,mw5,mw2,mw3,mw4],me45) [q558,q559,q560,q561] (by decide +kernel)
def b63 := link 5 8 ([mw31,mw11,mw1,mw0,mw5,mw2,mw3,mw4],me45) [q562,q563,q564,q565,q566,q567,q568,q569,q310,q570,q571,q572] (by decide +kernel)
def b64 := link 5 8 ([mw59,mw1,mw0,mw5,mw2,mw3,mw4],me45) [q573,q574,q575] (by decide +kernel)
def b65 := link 5 8 ([mw59,mw11,mw1,mw0,mw5,mw2,mw3,mw4],me45) [q576,q577,q578,q579,q580,q581,q311,q582,q583,q584] (by decide +kernel)
def b66 := link 5 8 ([mw39,mw2,mw0,mw5,mw1,mw3,mw4],me46) [q585,q586,q587,q588] (by decide +kernel)
def b67 := link 5 8 ([mw39,mw11,mw2,mw0,mw5,mw1,mw3,mw4],me46) [q589,q590,q591,q592,q593,q594,q595,q596,q312,q597,q598,q599] (by decide +kernel)
def b68 := link 5 8 ([mw60,mw2,mw0,mw5,mw1,mw3,mw4],me46) [q600,q601,q602] (by decide +kernel)
def b69 := link 5 8 ([mw60,mw11,mw2,mw0,mw5,mw1,mw3,mw4],me46) [q603,q604,q605,q606,q607,q608,q313,q609,q610,q611] (by decide +kernel)
def b70 := link 5 8 ([mw46,mw3,mw0,mw5,mw1,mw2,mw4],me47) [q612,q613,q614,q615,q616,q617,q618,q619,q620,q621,q622,q623,q624,q625,q626,q627,q628,q629,q630,q631,q632,q633,q634,q635,q636,q637,q638,q639,q640,q641] (by decide +kernel)
def b71 := link 5 8 ([mw46,mw11,mw3,mw0,mw5,mw1,mw2,mw4],me47) [q642,q643,q644,q645,q646,q647,q648,q649,q650,q651,q652,q653,q654,q612,q642,q473,q566,q578,q593,q605,q655,q656,q657,q473,q32,q658,q659,q660,q661] (by decide +kernel)
def b72 := link 5 8 ([mw61,mw3,mw0,mw5,mw1,mw2,mw4],me47) [q612,q662,q663,q664,q665,q666,q667,q668,q669,q670,q671,q672,q673,q674,q675,q676,q677,q678,q679,q680,q681,q682,q683,q684,q685] (by decide +kernel)
def b73 := link 5 8 ([mw61,mw11,mw3,mw0,mw5,mw1,mw2,mw4],me47) [q642,q194,q686,q687,q688,q689,q690,q691,q692,q612,q642,q474,q567,q579,q594,q606,q693,q694,q309,q695,q696,q474,q33,q697,q698,q699,q700] (by decide +kernel)
def b74 := link 5 8 ([mw53,mw4,mw0,mw5,mw1,mw2,mw3],me48) [q701,q702,q703,q704,q705,q706,q707,q708,q709,q710,q711,q712,q713,q714,q715,q716,q717,q718,q719,q314,q720,q721,q722,q723,q724,q725,q726,q727,q728,q729] (by decide +kernel)
def b75 := link 5 8 ([mw53,mw11,mw4,mw0,mw5,mw1,mw2,mw3],me48) [q730,q731,q732,q733,q734,q735,q736,q737,q738,q739,q740,q741,q742,q701,q730,q475,q568,q580,q595,q607,q655,q693,q743,q475,q34,q744,q315,q745,q746] (by decide +kernel)
def b76 := link 5 8 ([mw62,mw4,mw0,mw5,mw1,mw2,mw3],me48) [q701,q747,q748,q749,q750,q751,q752,q753,q754,q755,q756,q757,q758,q759,q316,q760,q761,q762,q763,q764,q765,q766,q767,q768,q769] (by decide +kernel)
def b77 := link 5 8 ([mw62,mw11,mw4,mw0,mw5,mw1,mw2,mw3],me48) [q730,q770,q771,q772,q773,q774,q775,q776,q777,q701,q730,q476,q569,q581,q596,q608,q656,q694,q778,q779,q780,q476,q35,q781,q317,q782,q783] (by decide +kernel)
def b78 := link 5 8 ([mw10,mw5,mw11,mw1,mw2,mw3,mw4],me37) [q477,q478,q479,q480,q473,q474,q475,q476,q481] (by decide +kernel)
def b79 := link 5 8 ([mw6,mw1,mw11,mw5,mw2,mw3,mw4],me17) [q24,q3,q10,q32,q33,q34,q35,q36,q37,q38] (by decide +kernel)
def b80 := link 5 8 ([mw7,mw2,mw11,mw5,mw1,mw3,mw4],me49) [q784,q785,q786,q658,q697,q744,q781,q787,q788,q789] (by decide +kernel)
def b81 := link 5 8 ([mw8,mw3,mw11,mw5,mw1,mw2,mw4],me29) [q194,q211,q194,q211,q227,q228,q277,q79,q93,q100,q112,q126,q133,q153,q170,q179,q309,q318,q319,q328,q310,q311,q312,q313,q314,q315,q316,q317,q320,q321,q322,q323,q324,q325,q326,q327,q329,q330] (by decide +kernel)
def b82 := link 5 8 ([mw9,mw4,mw11,mw5,mw1,mw2,mw3],me50) [q770,q790,q770,q790,q791,q792,q793,q794,q795,q796,q797,q798,q799,q800,q801,q802,q778,q803,q804,q805,q570,q582,q597,q609,q631,q659,q675,q698,q806,q807,q808,q809,q810,q811,q812,q813,q814,q815] (by decide +kernel)
def b83 := link 5 8 ([mw14,mw5,mw1,mw11,mw0,mw2,mw3,mw4],me51) [q816,q817,q818,q819,q632,q676,q720,q760,q320,q806] (by decide +kernel)
def b84 := link 5 8 ([mw15,mw5,mw1,mw11,mw0,mw2,mw3,mw4],me51) [q820,q821,q822,q823,q824,q825,q633,q677,q721,q761,q321,q807] (by decide +kernel)
def b85 := link 5 8 ([mw18,mw5,mw2,mw11,mw0,mw1,mw3,mw4],me52) [q826,q827,q828,q829,q634,q678,q722,q762,q322,q808] (by decide +kernel)
def b86 := link 5 8 ([mw19,mw5,mw2,mw11,mw0,mw1,mw3,mw4],me52) [q830,q831,q832,q833,q834,q835,q635,q679,q723,q763,q323,q809] (by decide +kernel)
def b87 := link 5 8 ([mw21,mw3,mw11,mw0,mw1,mw2,mw4],me42) [q836,q837,q838,q839,q724,q745,q764,q782,q810] (by decide +kernel)
def b88 := link 5 8 ([mw21,mw5,mw3,mw11,mw0,mw1,mw2,mw4],me42) [q840,q836,q841,q725,q765,q811] (by decide +kernel)
def b89 := link 5 8 ([mw22,mw3,mw11,mw0,mw1,mw2,mw4],me42) [q836,q842,q843,q844,q845,q846,q847,q848,q849,q850,q695,q318,q851,q852,q853,q479,q571,q583,q598,q610,q726,q746,q766,q783,q36,q787,q812,q854,q855] (by decide +kernel)
def b90 := link 5 8 ([mw22,mw5,mw3,mw11,mw0,mw1,mw2,mw4],me42) [q856,q857,q858,q859,q836,q479,q818,q824,q828,q834,q860,q861,q674,q696,q319,q862,q727,q767,q813] (by decide +kernel)
def b91 := link 5 8 ([mw23,mw4,mw11,mw0,mw1,mw2,mw3],me43) [q863,q864,q865,q866,q636,q660,q680,q699,q324] (by decide +kernel)
def b92 := link 5 8 ([mw23,mw5,mw4,mw11,mw0,mw1,mw2,mw3],me43) [q867,q863,q860,q637,q681,q325] (by decide +kernel)
def b93 := link 5 8 ([mw24,mw4,mw11,mw0,mw1,mw2,mw3],me43) [q863,q868,q869,q870,q871,q872,q873,q874,q875,q876,q779,q803,q877,q878,q879,q480,q572,q584,q599,q611,q638,q661,q682,q700,q37,q788,q326,q880,q881] (by decide +kernel)
def b94 := link 5 8 ([mw24,mw5,mw4,mw11,mw0,mw1,mw2,mw3],me43) [q882,q883,q884,q885,q863,q480,q819,q825,q829,q835,q841,q861,q759,q780,q804,q886,q639,q683,q327] (by decide +kernel)
def b95 := link 5 8 ([mw12,mw1,mw3,mw11,mw0,mw5,mw2,mw4],me53) [q887,q888,q889,q890,q891,q851,q728,q768,q814,q880] (by decide +kernel)
def b96 := link 5 8 ([mw13,mw1,mw4,mw11,mw0,mw5,mw2,mw3],me54) [q892,q893,q894,q895,q896,q877,q640,q684,q329,q854] (by decide +kernel)
def b97 := link 5 8 ([mw16,mw2,mw3,mw11,mw0,mw5,mw1,mw4],me55) [q897,q898,q899,q900,q901,q852,q729,q769,q815,q881] (by decide +kernel)
def b98 := link 5 8 ([mw17,mw2,mw4,mw11,mw0,mw5,mw1,mw3],me56) [q902,q903,q904,q905,q906,q878,q641,q685,q330,q855] (by decide +kernel)
def b99 := link 5 8 ([mw20,mw3,mw4,mw11,mw0,mw5,mw1,mw2],me44) [q455,q907,q908,q909,q910,q911,q912,q913,q914,q915,q916,q917,q918,q919,q920,q921,q922,q923,q924,q925,q926,q927,q928,q929,q630,q657,q328,q853,q862,q719,q743,q805,q879,q886,q481,q561,q575,q588,q602,q481,q38,q789] (by decide +kernel)
def b100 := link 5 8 ([mw15,mw14,mw5,mw0,mw2,mw3,mw4],me57) [q930,q931,q932,q372,q933,q934] (by decide +kernel)
def b101 := link 5 8 ([mw29,mw0,mw1,mw5,mw2,mw3,mw4],me58) [q935,q936,q937] (by decide +kernel)
def b102 := link 5 8 ([mw75,mw0,mw1,mw5,mw2,mw3,mw4],me58) [q938,q939,q940,q941,q942,q943,q944,q945,q381,q946,q930,q947,q948,q949] (by decide +kernel)
def b103 := link 5 8 ([mw75,mw14,mw0,mw1,mw5,mw2,mw3,mw4],me58) [q950,q951,q952,q953,q930,q954,q955,q382,q956] (by decide +kernel)
def b104 := link 5 8 ([mw66,mw3,mw1,mw5,mw0,mw2,mw4],me59) [q957,q958,q959] (by decide +kernel)
def b105 := link 5 8 ([mw76,mw3,mw1,mw5,mw0,mw2,mw4],me59) [q960,q961,q962,q963,q964,q965,q966,q967,q383,q968,q931,q816,q969,q970] (by decide +kernel)
def b106 := link 5 8 ([mw76,mw14,mw3,mw1,mw5,mw0,mw2,mw4],me59) [q971,q972,q973,q974,q931,q954,q975,q384,q976] (by decide +kernel)
def b107 := link 5 8 ([mw71,mw4,mw1,mw5,mw0,mw2,mw3],me60) [q977,q978,q385] (by decide +kernel)
def b108 := link 5 8 ([mw77,mw4,mw1,mw5,mw0,mw2,mw3],me60) [q979,q980,q981,q982,q983,q984,q985,q986,q987,q988,q932,q817,q989,q386] (by decide +kernel)
def b109 := link 5 8 ([mw77,mw14,mw4,mw1,mw5,mw0,mw2,mw3],me60) [q990,q991,q992,q993,q932,q955,q975,q994,q995] (by decide +kernel)
def b110 := link 5 8 ([mw15,mw5,mw14,mw0,mw2,mw3,mw4],me57) [q930,q931,q932,q372,q933,q934] (by decide +kernel)
def b111 := link 5 8 ([mw11,mw5,mw0,mw14,mw1,mw2,mw3,mw4],me51) [q632,q676,q720,q760,q818,q819,q320,q806,q816,q817] (by decide +kernel)
def b112 := link 5 8 ([mw22,mw5,mw3,mw14,mw1,mw0,mw2,mw4],me61) [q996,q997,q998,q999,q818,q1000,q351,q1001,q947,q989] (by decide +kernel)
def b113 := link 5 8 ([mw24,mw5,mw4,mw14,mw1,mw0,mw2,mw3],me62) [q1002,q1003,q1004,q1005,q819,q1000,q1006,q1007,q948,q969] (by decide +kernel)
def b114 := link 5 8 ([mw8,mw0,mw3,mw14,mw1,mw5,mw2,mw4],me33) [q373,q374,q378,q375,q377,q376,q379,q380,q250,q286,q155,q181,q381,q382,q320,q305,q383,q384,q351,q338,q372,q385,q386,q372] (by decide +kernel)
def b115 := link 5 8 ([mw9,mw0,mw4,mw14,mw1,mw5,mw2,mw3],me63) [q1008,q1009,q1010,q1011,q1012,q1013,q1014,q1015,q1016,q1017,q1018,q1019,q946,q956,q806,q305,q987,q994,q1006,q1020,q933,q959,q970,q933] (by decide +kernel)
def b116 := link 5 8 ([mw20,mw3,mw4,mw14,mw1,mw5,mw0,mw2],me64) [q1021,q1022,q1023,q1024,q1025,q1026,q1027,q1028,q1029,q1030,q1031,q1032,q968,q976,q1001,q338,q988,q995,q1007,q1020,q934,q937,q949,q934] (by decide +kernel)
def b117 := link 5 8 ([mw14,mw15,mw5,mw0,mw2,mw3,mw4],me57) [q930,q931,q932,q372,q933,q934] (by decide +kernel)
def b118 := link 5 8 ([mw31,mw0,mw1,mw5,mw2,mw3,mw4],me65) [q1033,q1034,q1035,q1036] (by decide +kernel)
def b119 := link 5 8 ([mw78,mw0,mw1,mw5,mw2,mw3,mw4],me65) [q1037,q1038,q1039,q1040,q1041,q1042,q1043,q1044,q820,q1045,q1046,q1047,q1048,q1049] (by decide +kernel)
def b120 := link 5 8 ([mw78,mw15,mw0,mw1,mw5,mw2,mw3,mw4],me65) [q1050,q1051,q1052,q1053,q1054,q1055,q1056] (by decide +kernel)
def b121 := link 5 8 ([mw79,mw1,mw5,mw0,mw3,mw4],me66) [q821,q1057,q1058,q395,q1059,q1060] (by decide +kernel)
def b122 := link 5 8 ([mw79,mw15,mw1,mw5,mw0,mw3,mw4],me66) [q1054,q1061,q1062,q396,q1063,q1064] (by decide +kernel)
def b123 := link 5 8 ([mw68,mw3,mw1,mw5,mw0,mw2,mw4],me67) [q1065,q1066,q1067,q1068] (by decide +kernel)
def b124 := link 5 8 ([mw80,mw3,mw1,mw5,mw0,mw2,mw4],me67) [q1069,q1070,q1071,q1072,q1073,q1074,q1075,q1076,q1077,q41,q1078,q822,q1079,q1080] (by decide +kernel)
def b125 := link 5 8 ([mw80,mw15,mw3,mw1,mw5,mw0,mw2,mw4],me67) [q1081,q1082,q1083,q1084,q1055,q1061,q1085] (by decide +kernel)
def b126 := link 5 8 ([mw73,mw4,mw1,mw5,mw0,mw2,mw3],me68) [q1086,q1087,q1088,q397] (by decide +kernel)
def b127 := link 5 8 ([mw81,mw4,mw1,mw5,mw0,mw2,mw3],me68) [q1089,q1090,q1091,q1092,q1093,q1094,q1095,q1096,q1097,q42,q1098,q823,q1099,q398] (by decide +kernel)
def b128 := link 5 8 ([mw81,mw15,mw4,mw1,mw5,mw0,mw2,mw3],me68) [q1100,q1101,q1102,q1103,q1056,q1062,q1085] (by decide +kernel)
def b129 := link 5 8 ([mw14,mw5,mw15,mw0,mw2,mw3,mw4],me57) [q930,q931,q932,q372,q933,q934] (by decide +kernel)
def b130 := link 5 8 ([mw6,mw0,mw15,mw5,mw2,mw3,mw4],me20) [q25,q5,q12,q41,q42,q43] (by decide +kernel)
def b131 := link 5 8 ([mw12,mw3,mw15,mw5,mw0,mw2,mw4],me69) [q1104,q1105,q1106,q1045,q1098,q1107] (by decide +kernel)
def b132 := link 5 8 ([mw13,mw4,mw15,mw5,mw0,mw2,mw3],me70) [q1108,q1109,q1110,q1046,q1078,q370] (by decide +kernel)
def b133 := link 5 8 ([mw11,mw5,mw0,mw15,mw1,mw2,mw3,mw4],me51) [q633,q677,q721,q761,q824,q825,q820,q321,q807,q821,q822,q823] (by decide +kernel)
def b134 := link 5 8 ([mw22,mw5,mw3,mw15,mw1,mw0,mw2,mw4],me61) [q1111,q1112,q1113,q1114,q824,q1115,q1077,q352,q1116,q1047,q1057,q1099] (by decide +kernel)
def b135 := link 5 8 ([mw24,mw5,mw4,mw15,mw1,mw0,mw2,mw3],me62) [q1117,q1118,q1119,q1120,q825,q1115,q1097,q1121,q1122,q1048,q1058,q1079] (by decide +kernel)
def b136 := link 5 8 ([mw8,mw0,mw3,mw15,mw1,mw5,mw2,mw4],me33) [q387,q388,q392,q389,q391,q390,q393,q394,q78,q91,q251,q287,q156,q182,q321,q306,q352,q339,q372,q395,q396,q397,q398,q372,q370] (by decide +kernel)
def b137 := link 5 8 ([mw9,mw0,mw4,mw15,mw1,mw5,mw2,mw3],me63) [q1123,q1124,q1125,q1126,q1127,q1128,q1129,q1130,q1131,q1132,q1133,q1134,q1135,q1136,q807,q306,q1121,q1137,q933,q1059,q1063,q1068,q1080,q933,q1107] (by decide +kernel)
def b138 := link 5 8 ([mw20,mw3,mw4,mw15,mw1,mw5,mw0,mw2],me64) [q1138,q1139,q1140,q1141,q1142,q1143,q1144,q1145,q1146,q1147,q1148,q1149,q1150,q1151,q1116,q339,q1122,q1137,q934,q1036,q1049,q1060,q1064,q934,q43] (by decide +kernel)
def r0 := link 6 9 ([mw6,mw0,mw1,mw2,mw3,mw4,mw5],me0) [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14] (by decide +kernel)
def r2 := link 6 9 ([mw8,mw0,mw3,mw1,mw2,mw4,mw5],me2) [b15,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41] (by decide +kernel)
def r4 := link 6 9 ([mw10,mw0,mw5,mw1,mw2,mw3,mw4],me4) [b42,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60] (by decide +kernel)
def r5 := link 6 9 ([mw11,mw0,mw5,mw1,mw2,mw3,mw4],me4) [b61,b62,b63,b64,b65,b66,b67,b68,b69,b70,b71,b72,b73,b74,b75,b76,b77,b78,b79,b80,b81,b82,b83,b84,b85,b86,b87,b88,b89,b90,b91,b92,b93,b94,b95,b96,b97,b98,b99] (by decide +kernel)
def r8 := link 6 9 ([mw14,mw1,mw5,mw0,mw2,mw3,mw4],me7) [b100,b101,b102,b103,b104,b105,b106,b107,b108,b109,b110,b111,b112,b113,b114,b115,b116] (by decide +kernel)
def r9 := link 6 9 ([mw15,mw1,mw5,mw0,mw2,mw3,mw4],me7) [b117,b118,b119,b120,b121,b122,b123,b124,b125,b126,b127,b128,b129,b130,b131,b132,b133,b134,b135,b136,b137,b138] (by decide +kernel)
lemma shroot0 : searchShared 7 9 [mw6,mw0,mw1,mw2,mw3,mw4,mw5] me0 = false := r0.property
lemma shroot2 : searchShared 7 9 [mw8,mw0,mw3,mw1,mw2,mw4,mw5] me2 = false := r2.property
lemma shroot4 : searchShared 7 9 [mw10,mw0,mw5,mw1,mw2,mw3,mw4] me4 = false := r4.property
lemma shroot5 : searchShared 7 9 [mw11,mw0,mw5,mw1,mw2,mw3,mw4] me4 = false := r5.property
lemma shroot8 : searchShared 7 9 [mw14,mw1,mw5,mw0,mw2,mw3,mw4] me7 = false := r8.property
lemma shroot9 : searchShared 7 9 [mw15,mw1,mw5,mw0,mw2,mw3,mw4] me7 = false := r9.property
lemma root0 : search 7 9 [mw6,mw0,mw1,mw2,mw3,mw4,mw5] me0 = false := (searchShared_eq _ _ _ _).symm.trans shroot0
lemma root2 : search 7 9 [mw8,mw0,mw3,mw1,mw2,mw4,mw5] me2 = false := (searchShared_eq _ _ _ _).symm.trans shroot2
lemma root4 : search 7 9 [mw10,mw0,mw5,mw1,mw2,mw3,mw4] me4 = false := (searchShared_eq _ _ _ _).symm.trans shroot4
lemma root5 : search 7 9 [mw11,mw0,mw5,mw1,mw2,mw3,mw4] me4 = false := (searchShared_eq _ _ _ _).symm.trans shroot5
lemma root8 : search 7 9 [mw14,mw1,mw5,mw0,mw2,mw3,mw4] me7 = false := (searchShared_eq _ _ _ _).symm.trans shroot8
lemma root9 : search 7 9 [mw15,mw1,mw5,mw0,mw2,mw3,mw4] me7 = false := (searchShared_eq _ _ _ _).symm.trans shroot9
end L122232Numeric

private def AtRows (pick : Row → Fin 64) (V : ℕ → Table) (i : ℕ) : Table :=
  fun x => V i (asRow (pick x))

private def broaden : ℕ → ℕ → ℕ
  | 0,x => x
  | k+1,x =>
    let y := broaden k x
    y ||| (y >>> (2^k))

private lemma broadenHit (k x base j : ℕ) (hj : j < 2^k)
    (hit : x.testBit (base+j) = true) : (broaden k x).testBit base = true := by
  induction k generalizing base j with
  | zero =>
    have e : j = 0 := by simpa using hj
    simpa [broaden,e] using hit
  | succ k ih =>
    simp only [broaden,Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true]
    by_cases lo : j < 2^k
    · exact Or.inl (ih base j lo hit)
    · rw [Nat.pow_succ] at hj
      apply Or.inr (ih _ (j-2^k) (by omega) ?_)
      simpa only [show 2^k+base+(j-2^k) = base+j by omega] using hit

private lemma laneOn : ∀ h : Fin 26, L122232Numeric.lanes.testBit (64*h.val) = true := by decide

private lemma spreadHit (x : ℕ) (h : Fin 26) (r : Fin 64)
    (hit : x.testBit (64*h.val + r.val) = true) :
    (L122232Numeric.spread x).testBit (64*h.val) = true := by
  change (broaden 6 x &&& L122232Numeric.lanes).testBit _ = true
  rw [Nat.testBit_and,laneOn,broadenHit _ _ _ r.val r.isLt hit]
  rfl

private lemma redSign (x y : ℕ) (h : Fin 26)
    (flag : (L122232Numeric.red x y).testBit (64*h.val) = true) :
    ∃ q : Bool, ∀ r : Fin 64, L122232Numeric.allBits.testBit (64*h.val+r.val) = true →
      x.testBit (64*h.val+r.val) = xor (y.testBit (64*h.val+r.val)) q := by
  let d := x ^^^ y
  have hf :
      ¬ ((L122232Numeric.spread d).testBit (64*h.val) = true ∧
         (L122232Numeric.spread (d ^^^ L122232Numeric.allBits)).testBit (64*h.val) = true) := by
    intro ⟨a,b⟩
    change (L122232Numeric.lanes ^^^ (L122232Numeric.spread d &&&
      L122232Numeric.spread (d ^^^ L122232Numeric.allBits))).testBit (64*h.val) = true at flag
    simp [Nat.testBit_xor,Nat.testBit_and,laneOn,a,b] at flag
  by_cases dx : (L122232Numeric.spread d).testBit (64*h.val) = true
  · refine ⟨true,?_⟩
    intro r hm
    by_contra no
    have flip : (d ^^^ L122232Numeric.allBits).testBit (64*h.val+r.val) = true := by
      simp only [d,Nat.testBit_xor,hm]
      cases a : x.testBit (64*h.val+r.val) <;> cases b : y.testBit (64*h.val+r.val) <;> simp_all
    exact hf ⟨dx,spreadHit _ h r flip⟩
  · refine ⟨false,?_⟩
    intro r _
    by_contra no
    have flip : d.testBit (64*h.val+r.val) = true := by
      simp only [d,Nat.testBit_xor]
      cases a : x.testBit (64*h.val+r.val) <;> cases b : y.testBit (64*h.val+r.val) <;> simp_all
    exact dx (spreadHit _ h r flip)

private def LaneAgreement (h : Fin 26) (w : ℕ) (v : Table) (p : Bool) : Prop :=
  ∀ r : Fin 64, L122232Numeric.allBits.testBit (64*h.val+r.val) = true →
    w.testBit (64*h.val+r.val) = xor (v (asRow r.val)) p

private lemma unphase : ∀ a b p q f : Bool, xor a p = xor (xor b q) f →
    a = xor b (xor p (xor q f)) := by decide

private lemma laneAlias {pick : Row → Fin 64} {V : ℕ → Table} {h : Fin 26} {w z i j : ℕ}
    {p q : Bool} (image : ∀ x, L122232Numeric.allBits.testBit (64*h.val+(pick x).val) = true)
    (hw : LaneAgreement h w (V i) p) (hz : LaneAgreement h z (V j) q)
    (same : (L122232Numeric.red w z).testBit (64*h.val) = true) :
    ∃ s : Bool, AtRows pick V i = signed s (AtRows pick V j) := by
  obtain ⟨f,eq⟩ := redSign _ _ h same
  refine ⟨xor p (xor q f),?_⟩
  funext x
  have e := eq (pick x) (image x)
  rw [hw _ (image x), hz _ (image x)] at e
  exact unphase _ _ _ _ _ e

private lemma laneConst {pick : Row → Fin 64} {V : ℕ → Table} {h : Fin 26} {w i : ℕ} {p : Bool}
    (image : ∀ x, L122232Numeric.allBits.testBit (64*h.val+(pick x).val) = true)
    (hw : LaneAgreement h w (V i) p)
    (zero : (L122232Numeric.red w 0).testBit (64*h.val) = true) : IsConst (AtRows pick V i) := by
  obtain ⟨f,eq⟩ := redSign _ _ h zero
  refine ⟨xor p f,?_⟩
  funext x
  have e := eq (pick x) (image x)
  rw [hw _ (image x)] at e
  have hp : ∀ a p f : Bool, xor a p = f → a = xor p f := by decide
  exact hp (V i (asRow (pick x))) p f (by simpa using e)

private lemma advanceCredit (V : ℕ → Table) (n E : ℕ) (pre : List Node) (g : Node) (bit : Bool)
    (old : E ≤ freeCount V n pre)
    (valid : bit = true → PrefixFree V (n+pre.length)) :
    E+bit.toNat ≤ freeCount V n (pre++[g]) := by
  rw [freeSplit]
  simp only [freeCount,Nat.add_zero]
  cases bit with
  | false => simp; omega
  | true => have := savingOne (valid rfl); simp; omega

private def laneTags : List (List ℕ) := [[6, 0, 1, 2, 3, 4], [7, 0, 1, 2, 3, 4], [0, 6, 1, 2, 3, 4], [0, 7, 1, 2, 3, 4], [0, 1, 6, 2, 3, 4], [0, 1, 7, 2, 3, 4], [0, 1, 2, 6, 3, 4], [0, 1, 2, 7, 3, 4], [0, 1, 2, 3, 6, 4], [0, 1, 2, 3, 7, 4], [0, 1, 2, 3, 4, 6], [0, 1, 2, 3, 4, 7], [6, 6, 0, 1, 2, 3], [6, 0, 6, 1, 2, 3], [6, 0, 1, 6, 2, 3], [6, 0, 1, 2, 6, 3], [0, 6, 6, 1, 2, 3], [0, 6, 7, 1, 2, 3], [0, 7, 6, 1, 2, 3], [0, 6, 1, 6, 2, 3], [0, 6, 1, 2, 6, 3], [0, 7, 1, 2, 3, 6], [0, 1, 6, 6, 2, 3], [0, 1, 6, 2, 6, 3], [0, 1, 7, 2, 3, 6], [0, 1, 2, 6, 6, 3]]

private def laneRows : List (List ℕ) := [[0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62], [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63], [0, 1, 4, 5, 8, 9, 12, 13, 16, 17, 20, 21, 24, 25, 28, 29, 32, 33, 36, 37, 40, 41, 44, 45, 48, 49, 52, 53, 56, 57, 60, 61], [2, 3, 6, 7, 10, 11, 14, 15, 18, 19, 22, 23, 26, 27, 30, 31, 34, 35, 38, 39, 42, 43, 46, 47, 50, 51, 54, 55, 58, 59, 62, 63], [0, 1, 2, 3, 8, 9, 10, 11, 16, 17, 18, 19, 24, 25, 26, 27, 32, 33, 34, 35, 40, 41, 42, 43, 48, 49, 50, 51, 56, 57, 58, 59], [4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31, 36, 37, 38, 39, 44, 45, 46, 47, 52, 53, 54, 55, 60, 61, 62, 63], [0, 1, 2, 3, 4, 5, 6, 7, 16, 17, 18, 19, 20, 21, 22, 23, 32, 33, 34, 35, 36, 37, 38, 39, 48, 49, 50, 51, 52, 53, 54, 55], [8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 26, 27, 28, 29, 30, 31, 40, 41, 42, 43, 44, 45, 46, 47, 56, 57, 58, 59, 60, 61, 62, 63], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47], [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63], [0, 4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56, 60, 0, 4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56, 60], [0, 2, 8, 10, 16, 18, 24, 26, 32, 34, 40, 42, 48, 50, 56, 58, 0, 2, 8, 10, 16, 18, 24, 26, 32, 34, 40, 42, 48, 50, 56, 58], [0, 2, 4, 6, 16, 18, 20, 22, 32, 34, 36, 38, 48, 50, 52, 54, 0, 2, 4, 6, 16, 18, 20, 22, 32, 34, 36, 38, 48, 50, 52, 54], [0, 2, 4, 6, 8, 10, 12, 14, 32, 34, 36, 38, 40, 42, 44, 46, 0, 2, 4, 6, 8, 10, 12, 14, 32, 34, 36, 38, 40, 42, 44, 46], [0, 1, 8, 9, 16, 17, 24, 25, 32, 33, 40, 41, 48, 49, 56, 57, 0, 1, 8, 9, 16, 17, 24, 25, 32, 33, 40, 41, 48, 49, 56, 57], [4, 5, 12, 13, 20, 21, 28, 29, 36, 37, 44, 45, 52, 53, 60, 61, 4, 5, 12, 13, 20, 21, 28, 29, 36, 37, 44, 45, 52, 53, 60, 61], [2, 3, 10, 11, 18, 19, 26, 27, 34, 35, 42, 43, 50, 51, 58, 59, 2, 3, 10, 11, 18, 19, 26, 27, 34, 35, 42, 43, 50, 51, 58, 59], [0, 1, 4, 5, 16, 17, 20, 21, 32, 33, 36, 37, 48, 49, 52, 53, 0, 1, 4, 5, 16, 17, 20, 21, 32, 33, 36, 37, 48, 49, 52, 53], [0, 1, 4, 5, 8, 9, 12, 13, 32, 33, 36, 37, 40, 41, 44, 45, 0, 1, 4, 5, 8, 9, 12, 13, 32, 33, 36, 37, 40, 41, 44, 45], [2, 3, 6, 7, 10, 11, 14, 15, 18, 19, 22, 23, 26, 27, 30, 31, 2, 3, 6, 7, 10, 11, 14, 15, 18, 19, 22, 23, 26, 27, 30, 31], [0, 1, 2, 3, 16, 17, 18, 19, 32, 33, 34, 35, 48, 49, 50, 51, 0, 1, 2, 3, 16, 17, 18, 19, 32, 33, 34, 35, 48, 49, 50, 51], [0, 1, 2, 3, 8, 9, 10, 11, 32, 33, 34, 35, 40, 41, 42, 43, 0, 1, 2, 3, 8, 9, 10, 11, 32, 33, 34, 35, 40, 41, 42, 43], [4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31, 4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31], [0, 1, 2, 3, 4, 5, 6, 7, 32, 33, 34, 35, 36, 37, 38, 39, 0, 1, 2, 3, 4, 5, 6, 7, 32, 33, 34, 35, 36, 37, 38, 39]]

private def laneArity (h : Fin 26) : ℕ := if h.val < 12 then 5 else 4

private def laneLower (h : Fin 26) : ℕ := ([8, 4, 8, 6, 8, 6, 8, 4, 8, 4, 6, 4, 5, 5, 5, 5, 7, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ).getD h.val 0

private def rowFive (x : Row) : Fin 32 :=
  ⟨(∑ i : Fin 5, if raw i x then 2^i.val else 0) % 32, by omega⟩

private def pickedNumber (h : Fin 26) (r : Fin 32) : Fin 64 :=
  ⟨((laneRows.getD h.val []).getD r.val 0) % 64,by omega⟩

private def lanePick (h : Fin 26) (x : Row) : Fin 64 := pickedNumber h (rowFive x)

private def laneTarget (h : Fin 26) (x : Row) : Bool := t6 (asRow (lanePick h x))

private def tag (h : Fin 26) (i : Fin 6) : ℕ := (laneTags.getD h.val []).getD i.val 6

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma numberedSelected : ∀ h : Fin 26, ∀ r : Fin 32,
    L122232Numeric.allBits.testBit (64*h.val+(pickedNumber h r).val) = true := by decide +kernel

private lemma laneSelected (h : Fin 26) (x : Row) :
    L122232Numeric.allBits.testBit (64*h.val+(lanePick h x).val) = true :=
  numberedSelected h (rowFive x)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma numberedBits : ∀ h : Fin 26, ∀ r : Fin 32, ∀ i : Fin 6,
    (pickedNumber h r).val.testBit i.val =
      (if tag h i < laneArity h then r.val.testBit (tag h i) else decide (tag h i = 7)) := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma rowFiveBits : ∀ x : Row, ∀ j : Fin 5, (rowFive x).val.testBit j.val = raw j x := by
  decide +kernel

private lemma laneSeed (h : Fin 26) (i : ℕ) (hi : i < 6) :
    Encodes (basis (laneArity h)) [] (fun x => raw i (asRow (lanePick h x))) := by
  let k := tag h ⟨i,hi⟩
  have e (x : Row) : raw i (asRow (lanePick h x)) =
      (if k < laneArity h then (rowFive x).val.testBit k else decide (k = 7)) := by
    simpa only [raw,show i < 8 by omega,dite_true,asRow,lanePick,k] using
      numberedBits h (rowFive x) ⟨i,hi⟩
  by_cases hp : k < laneArity h
  · have bound : k < 5 := by unfold laneArity at hp; split at hp <;> omega
    have eq : (fun x => raw i (asRow (lanePick h x))) = raw k := by
      funext x
      rw [e,if_pos hp]
      exact rowFiveBits x ⟨k,bound⟩
    exact eq ▸ seed _ _ hp
  · have eq : (fun x => raw i (asRow (lanePick h x))) = (fun _ => decide (k=7)) := by
      funext x
      rw [e,if_neg hp]
    exact eq ▸ encodesConstant [] _

private def digitPack : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => 2^64 * digitPack n (fun i => f (i+1)) + f 0

private lemma digitPackCongr (n : ℕ) (f g : ℕ → ℕ) (h : ∀ i < n, f i = g i) :
    digitPack n f = digitPack n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [digitPack,h 0 (by omega),ih _ (fun i => g (i+1)) (fun i hi => h _ (by omega))]

private lemma digitPackAdd (n : ℕ) (f g : ℕ → ℕ) :
    digitPack n f + digitPack n g = digitPack n (fun i => f i + g i) := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [digitPack]
    rw [← ih (fun i => f (i+1)) (fun i => g (i+1)), Nat.mul_add]
    omega

private lemma digitPackBit (n : ℕ) (f : ℕ → ℕ) (bounded : ∀ i < n, f i < 2^64)
    (h r : ℕ) (hr : r < 64) :
    (digitPack n f).testBit (64*h+r) = (if h < n then (f h).testBit r else false) := by
  induction n generalizing f h with
  | zero => simp [digitPack]
  | succ n ih =>
    rw [digitPack,Nat.testBit_two_pow_mul_add _ (bounded 0 (by omega))]
    cases h with
    | zero => simp [hr]
    | succ h =>
      have big : ¬ 64*(h+1)+r < 64 := by omega
      simp only [big,ite_false,show 64*(h+1)+r-64=64*h+r by omega,Nat.succ_lt_succ_iff]
      exact ih (fun i => f (i+1)) (fun i hi => bounded _ (by omega)) h

private def packVector (f : Fin 26 → ℕ) : ℕ :=
  digitPack 26 (fun i => if h : i < 26 then f ⟨i,h⟩ else 0)

private lemma packAdd (f g : Fin 26 → ℕ) :
    packVector f + packVector g = packVector (fun h => f h + g h) := by
  unfold packVector
  rw [digitPackAdd]
  apply digitPackCongr
  intro i hi
  simp only [hi,dite_true]

private lemma vectorBit (f : Fin 26 → ℕ) (bound : ∀ h, f h < 2^64) (h r : ℕ) (hr : r < 64) :
    (packVector f).testBit (64*h+r) = if lt : h < 26 then (f ⟨h,lt⟩).testBit r else false := by
  unfold packVector
  rw [digitPackBit _ _ (fun i hi => by simpa only [hi,dite_true] using bound ⟨i,hi⟩) h r hr]
  by_cases hh : h < 26 <;> simp [hh]

private lemma packZero : packVector (fun _ => 0) = 0 := by decide
private lemma packLanes : L122232Numeric.lanes = packVector (fun _ => 1) := by decide
private lemma packFlags : L122232Numeric.flags = packVector (fun _ => 32) := by decide
private lemma packBias : L122232Numeric.bias = packVector (fun h => 21+laneLower h) := by decide

private def SparseFlags (z : ℕ) : Prop :=
  ∀ j, L122232Numeric.lanes.testBit j = false → z.testBit j = false

private lemma sparseZero : SparseFlags 0 := by intro j _; simp

private lemma sparseOr {a b : ℕ} (ha : SparseFlags a) (hb : SparseFlags b) : SparseFlags (a ||| b) := by
  intro j hj
  simp [Nat.testBit_or,ha _ hj,hb _ hj]

private lemma sparseRed (x y : ℕ) : SparseFlags (L122232Numeric.red x y) := by
  intro j hj
  simp only [L122232Numeric.red,Nat.testBit_xor,Nat.testBit_and,hj,L122232Numeric.spread,
    Bool.and_false,Bool.false_and,Bool.false_xor]

private lemma packSparse (z : ℕ) (sparse : SparseFlags z) :
    z = packVector (fun h => (z.testBit (64*h.val)).toNat) := by
  apply Nat.eq_of_testBit_eq
  intro i
  let h := i/64
  let r := i%64
  have hr : r < 64 := Nat.mod_lt _ (by decide)
  have decomp : i = 64*h+r := (Nat.div_add_mod i 64).symm
  rw [decomp,vectorBit _ (fun j => by cases z.testBit (64*j.val) <;> decide) _ _ hr]
  by_cases hh : h < 26
  · simp only [hh,dite_true]
    by_cases zero : r = 0
    · simp only [zero,Nat.add_zero]
      cases z.testBit (64*h) <;> decide
    · have one : (1 : ℕ).testBit r = false :=
        (Nat.testBit_two_pow (n := 0) (m := r)).trans (by simp [Ne.symm zero])
      have low : L122232Numeric.lanes.testBit (64*h+r) = false := by
        rw [packLanes,vectorBit _ (fun _ => by decide) _ _ hr]
        simp [hh,one]
      rw [sparse _ low]
      cases z.testBit (64*h) <;> simp [one]
  · simp only [hh,dite_false]
    apply sparse
    rw [packLanes,vectorBit _ (fun _ => by decide) _ _ hr]
    simp [hh]

private lemma underFlag (f : Fin 26 → ℕ) (bound : ∀ h, f h < 32) :
    (packVector f &&& L122232Numeric.flags) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  let h := i/64
  let r := i%64
  have hr : r < 64 := Nat.mod_lt _ (by decide)
  have decomp : i = 64*h+r := (Nat.div_add_mod i 64).symm
  rw [Nat.testBit_and,decomp,packFlags,vectorBit _ (fun j => by have := bound j; omega) _ _ hr,
    vectorBit _ (fun _ => by decide) _ _ hr]
  by_cases hh : h < 26
  · simp only [hh,dite_true,Nat.zero_testBit]
    by_cases e : r = 5
    · rw [e,Nat.testBit_lt_two_pow (bound ⟨h,hh⟩)]
      rfl
    · have z : (32 : ℕ).testBit r = false := by
        exact (Nat.testBit_two_pow (n := 5) (m := r)).trans (by simp [Ne.symm e])
      simp [z]
  · simp [hh]

private lemma packedGuard (E C : Fin 26 → ℕ) (e c : ℕ) (he : e = packVector E)
    (hc : c = packVector C) (bound : ∀ h, E h + C h + laneLower h ≤ 10) :
    ((e+c+L122232Numeric.bias) &&& L122232Numeric.flags) = 0 := by
  rw [he,hc,packBias,packAdd,packAdd]
  apply underFlag
  intro h
  have := bound h
  omega

private def edgePairs : List (ℕ × ℕ) := [(6, 4), (6, 2), (7, 5), (7, 3), (9, 8), (9, 1), (11, 10), (11, 3), (13, 12), (13, 5), (14, 12), (14, 10), (17, 16), (17, 1), (19, 18), (19, 3), (21, 20), (21, 5), (22, 20), (22, 18), (24, 16), (24, 8), (26, 18), (26, 10), (28, 20), (28, 12), (33, 32), (33, 1), (34, 32), (34, 2), (35, 3), (36, 32), (36, 4), (37, 5), (40, 32), (40, 8), (42, 10), (44, 12), (48, 32), (48, 16), (50, 18), (52, 20)]

private def bitRow (j : ℕ) : ℕ :=
  if j < 1664 then j%64 else if j < 1706 then (edgePairs.getD (j-1664) (0,0)).1
  else (edgePairs.getD (j-1706) (0,0)).2

private def packWord (v : Table) : ℕ :=
  (BitVec.ofBoolListLE (List.ofFn fun j : Fin 1748 =>
    L122232Numeric.allBits.testBit j.val && v (asRow (bitRow j.val)))).toNat

set_option maxRecDepth 10000 in
private lemma wordBit (v : Table) (i : ℕ) :
    (packWord v).testBit i = (L122232Numeric.allBits.testBit i && v (asRow (bitRow i))) := by
  unfold packWord
  change (BitVec.ofBoolListLE _).getLsbD i = _
  rw [BitVec.getLsbD_ofBoolListLE]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  by_cases h : i < 1748
  · simp only [h,dite_true,Option.getD_some]
  · have hbig : L122232Numeric.allBits < 2^i := lt_of_lt_of_le (by decide +kernel : L122232Numeric.allBits < 2^1748)
        (Nat.pow_le_pow_right (by decide) (by omega))
    simp only [h,dite_false, Option.getD_none,Nat.testBit_lt_two_pow hbig,Bool.false_and]

private def signWord (b : Bool) (w : ℕ) : ℕ := if b then w ^^^ L122232Numeric.allBits else w

private lemma packedGateWords (a b : Table) (p q : Bool) :
    packWord (fun r => signed p a r && signed q b r) =
      signWord p (packWord a) &&& signWord q (packWord b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [wordBit,Nat.testBit_and]
  cases p <;> cases q <;> simp only [signWord,Bool.false_eq_true,ite_false,ite_true,
    Nat.testBit_xor,wordBit,signed] <;> cases L122232Numeric.allBits.testBit i <;> simp

private lemma packedMatches (h : Fin 26) (v : Table) : LaneAgreement h (packWord v) v false := by
  intro r selected
  rw [wordBit]
  have hi : 64*h.val+r.val < 1664 := by omega
  have hr : (64*h.val+r.val)%64 = r.val := by omega
  simp [selected,bitRow,hi,hr]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma packedPrim : L122232Numeric.prim = (List.range 6).map fun i => packWord (raw i) := by
  decide +kernel

private lemma edgeSelected : ∀ r : Fin 42, L122232Numeric.allBits.testBit (1664+r.val) = true ∧
    L122232Numeric.allBits.testBit (1706+r.val) = true ∧
    L122232Numeric.pairMask.testBit r.val = true ∧
    t6 (asRow (edgePairs.getD r.val (0,0)).1) ≠ t6 (asRow (edgePairs.getD r.val (0,0)).2) := by
  decide +kernel

private lemma wireSeparator (v : Table) (r : Fin 42)
    (diff : v (asRow (edgePairs.getD r.val (0,0)).1) ≠ v (asRow (edgePairs.getD r.val (0,0)).2)) :
    (L122232Numeric.mk (packWord v)).2.2.testBit r.val = true := by
  obtain ⟨a,b,c,_⟩ := edgeSelected r
  change (((packWord v >>> 1664) ^^^ (packWord v >>> 1706)) &&& L122232Numeric.pairMask).testBit r.val = true
  have h1 : ¬1664+r.val < 1664 := by omega
  have h2 : 1664+r.val < 1706 := by omega
  have h3 : ¬1706+r.val < 1664 := by omega
  have h4 : ¬1706+r.val < 1706 := by omega
  simpa [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_shiftRight,wordBit,a,b,c,bitRow,h1,h2,h3,h4] using diff

private lemma clipSep (v : Table) (i : ℕ) (hi : ¬i < 42) :
    (L122232Numeric.mk (packWord v)).2.2.testBit i = false := by
  have z : L122232Numeric.pairMask.testBit i = false :=
    (Nat.testBit_two_pow_sub_one 42 i).trans (by simp [hi])
  simp [L122232Numeric.mk,Nat.testBit_and,z]

private abbrev NumWire := L122232Numeric.Wire
private def wireOf (V : ℕ → Table) (i : ℕ) : NumWire := L122232Numeric.mk (packWord (V i))

private def constTotal (s : List NumWire) : ℕ := (s.map fun w => w.2.1).sum
private def constCount (s : List NumWire) (h : Fin 26) : ℕ :=
  (s.map fun w => (w.2.1.testBit (64*h.val)).toNat).sum
private def sepUnion (s : List NumWire) : ℕ := s.foldr (fun w a => w.2.2 ||| a) 0

private lemma packedConstants (s : List NumWire) (good : ∀ w ∈ s, SparseFlags w.2.1) :
    constTotal s = packVector (constCount s) := by
  induction s with
  | nil => exact packZero.symm
  | cons w ws ih =>
    have e := packSparse w.2.1 (good w (by simp))
    change w.2.1 + constTotal ws = _
    rw [e,ih (fun w hw => good w (List.mem_cons_of_mem _ hw)),packAdd]
    rfl

private lemma countWireConstants (V : ℕ → Table) (h : Fin 26) (ids : List ℕ) :
    constCount (ids.map (wireOf V)) h =
      (ids.filter (fun i => (wireOf V i).2.1.testBit (64*h.val))).length := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    change ((wireOf V i).2.1.testBit (64*h.val)).toNat + constCount (ids.map (wireOf V)) h = _
    rw [ih]
    cases b : (wireOf V i).2.1.testBit (64*h.val) <;> simp [b,Nat.add_comm]

private lemma constantBound {V : ℕ → Table} {h : Fin 26} {s : List NumWire} {ids : Finset ℕ}
    (perm : s.Perm (ids.toList.map (wireOf V))) :
    constCount s h ≤ (constIds (AtRows (lanePick h) V) ids).card := by
  classical
  let t := ids.toList.filter (fun i => (wireOf V i).2.1.testBit (64*h.val))
  have first : constCount s h = constCount (ids.toList.map (wireOf V)) h :=
    (perm.map (fun w : NumWire => (w.2.1.testBit (64*h.val)).toNat)).sum_eq
  have eq : constCount s h = t.length := first.trans (countWireConstants V h _)
  rw [eq]
  have sub : t.toFinset ⊆ constIds (AtRows (lanePick h) V) ids := by
    intro i hi
    obtain ⟨hin,hbool⟩ := List.mem_filter.mp (List.mem_toFinset.mp hi)
    have hc := laneConst (V := V) (i := i) (laneSelected h) (packedMatches h (V i)) hbool
    exact Finset.mem_filter.mpr ⟨Finset.mem_toList.mp hin,hc⟩
  have nd : t.Nodup := ids.nodup_toList.filter _
  simpa [List.toFinset_card_of_nodup nd] using Finset.card_le_card sub

private lemma sepUnionBit (s : List NumWire) (i : ℕ) :
    (sepUnion s).testBit i = true ↔ ∃ w ∈ s, w.2.2.testBit i = true := by
  induction s with
  | nil => simp [sepUnion]
  | cons w ws ih =>
    change (w.2.2 ||| sepUnion ws).testBit i = true ↔ _
    simp only [Nat.testBit_or,Bool.or_eq_true,ih,List.mem_cons]
    grind

private lemma wireOrdering (G : List Node) (b : ℕ) (bounds : Bounds b G) :
    LmetaNeeded.ordered b (G.map gateRefs) := by
  induction G generalizing b with
  | nil => trivial
  | cons g G ih =>
    obtain ⟨ab,bb,t⟩ := tailBounds bounds
    exact ⟨ab.trans bb,bb,ab.ne,ih (b+1) t⟩

private lemma pairDeps (G : List Node) (V : ℕ → Table) (b : ℕ) (facts : NetFacts V b G)
    (r s : Row) : LmetaNeeded.dependencies (fun i => V i r) (fun i => V i s) b (G.map gateRefs) := by
  induction G generalizing b with
  | nil => trivial
  | cons g gs ih =>
    obtain ⟨op,rest⟩ := facts
    refine ⟨?_,ih (b+1) rest⟩
    change V g.1.1 r = V g.1.1 s → V g.2.1 r = V g.2.1 s → V b r = V b s
    intro a c
    rw [op]
    simp [signed,a,c]

private lemma numericCover (G : List Node) (V : ℕ → Table) (b o : ℕ) (q : Bool)
    (facts : NetFacts V b G) (out : signed q (V o) = t6) (s : List NumWire)
    (perm : s.Perm ((LmetaNeeded.needed b o (G.map gateRefs)).toList.map (wireOf V))) :
    sepUnion s = L122232Numeric.pairMask := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 42
  · let k : Fin 42 := ⟨i,hi⟩
    obtain ⟨_,_,mask,different⟩ := edgeSelected k
    rw [show L122232Numeric.pairMask.testBit i = true from mask]
    apply (sepUnionBit s i).mpr
    let a := asRow (edgePairs.getD i (0,0)).1
    let d := asRow (edgePairs.getD i (0,0)).2
    have sep : V o a ≠ V o d := by
      intro e
      apply different
      rw [← out]
      exact congrArg (fun z => xor z q) e
    obtain ⟨j,hj,ne⟩ := LmetaNeeded.separates b o _ (pairDeps G V b facts a d) sep
    exact ⟨wireOf V j,perm.mem_iff.mpr (List.mem_map.mpr ⟨j,Finset.mem_toList.mpr hj,rfl⟩),
      wireSeparator _ k ne⟩
  · have z : L122232Numeric.pairMask.testBit i = false :=
      (Nat.testBit_two_pow_sub_one 42 i).trans (by simp [hi])
    rw [z]
    by_contra bad
    obtain ⟨w,hw,hit⟩ := (sepUnionBit s i).mp (Bool.eq_true_of_not_eq_false bad)
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp (perm.mem_iff.mp hw)
    exact Bool.noConfusion (hit.symm.trans (clipSep _ i hi))

private def creditFlags (x a b : ℕ) : ℕ :=
  L122232Numeric.red x 0 ||| L122232Numeric.red x a ||| L122232Numeric.red x b

private lemma newCredit (V : ℕ → Table) (n : ℕ) (pre : List Node) (g : Node) (h : Fin 26)
    (bounds : g.1.1 < n+pre.length ∧ g.2.1 < n+pre.length)
    (E : Fin 26 → ℕ) (old : E h ≤ freeCount (AtRows (lanePick h) V) n pre) :
    E h + ((creditFlags (packWord (V (n+pre.length))) (packWord (V g.1.1))
      (packWord (V g.2.1))).testBit (64*h.val)).toNat ≤
      freeCount (AtRows (lanePick h) V) n (pre++[g]) := by
  apply advanceCredit _ _ _ _ _ _ old
  intro flag
  simp only [creditFlags,Nat.testBit_or,Bool.or_eq_true] at flag
  rcases flag with (hc | ha) | hb
  · exact Or.inl (laneConst (V := V) (laneSelected h) (packedMatches _ _) hc)
  · exact Or.inr ⟨g.1.1,bounds.1,laneAlias (V := V) (laneSelected h)
      (packedMatches _ _) (packedMatches _ _) ha⟩
  · exact Or.inr ⟨g.2.1,bounds.2,laneAlias (V := V) (laneSelected h)
      (packedMatches _ _) (packedMatches _ _) hb⟩

private lemma laneNonconstant : ∀ h : Fin 26, ∀ c : Bool, laneTarget h ≠ fun _ => c := by
  decide +kernel

private lemma numericGuard (V : ℕ → Table) (pre suf : List Node) (o : ℕ) (q : Bool)
    (bounds : Bounds 6 (pre++suf)) (facts : NetFacts V 6 (pre++suf))
    (primary : ∀ i < 6, ∃ j < 6, V i = raw j) (out : signed q (V o) = t6)
    (hout : o < 6 + (pre++suf).length) (limit : (pre++suf).length ≤ 10)
    (E : Fin 26 → ℕ) (saved : ∀ h, E h ≤ freeCount (AtRows (lanePick h) V) 6 pre)
    (s : List NumWire) (state : s.Perm ((LmetaNeeded.needed (6+pre.length) o (suf.map gateRefs)).toList.map (wireOf V)))
    (lb : ∀ h cost, HasNet (laneArity h) (laneTarget h) cost → laneLower h ≤ cost) :
    ((packVector E + constTotal s + L122232Numeric.bias) &&& L122232Numeric.flags) = 0 := by
  apply packedGuard E (constCount s) _ _ rfl
  · apply packedConstants
    intro w hw
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp (state.mem_iff.mp hw)
    exact sparseRed _ _
  · intro h
    let W := AtRows (lanePick h) V
    have hFacts : NetFacts W 6 (pre++suf) :=
      restrictFacts _ _ _ (fun x => asRow (lanePick h x)) facts
    have hOut : signed q (W o) = laneTarget h := by
      funext x
      exact congrFun out (asRow (lanePick h x))
    have notC : ¬IsConst (W o) := by
      rintro ⟨c,eq⟩
      apply laneNonconstant h (xor c q)
      rw [← hOut,eq]
      rfl
    have seeded (i : ℕ) (hi : i < 6) : Encodes (basis (laneArity h)) [] (W i) := by
      change Encodes (basis (laneArity h)) [] (fun x => V i (asRow (lanePick h x)))
      obtain ⟨j,hj,eq⟩ := primary i hi
      rw [eq]
      exact laneSeed h j hj
    have bound := prefixEliminate pre suf W 6 (laneArity h) o (E h) (laneLower h) 10
      (laneTarget h) q bounds hFacts seeded hOut hout notC (lb h) limit (saved h)
    have c := constantBound (h := h) state
    change constCount s h ≤ (constIds W _).card at c
    omega

private lemma equivalConstSum (s : List NumWire) : L122232Numeric.consts s = constTotal s := by
  induction s with
  | nil => rfl
  | cons w s ih => simpa only [L122232Numeric.consts_cons,constTotal,List.map_cons,List.sum_cons] using congrArg (w.2.1 + ·) ih

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma pathAccept (V : ℕ → Table) (G : List Node) (o : ℕ) (q : Bool)
    (bounds : Bounds 6 G) (facts : NetFacts V 6 G)
    (primary : ∀ i < 6, ∃ j < 6, V i = raw j) (out : signed q (V o) = t6)
    (hout : o < 6 + G.length) (limit : G.length ≤ 10)
    (lb : ∀ h cost, HasNet (laneArity h) (laneTarget h) cost → laneLower h ≤ cost)
    (pre suf : List Node) (d left : ℕ) (s : List NumWire) (E : Fin 26 → ℕ)
    (splitG : pre++suf = G) (budget : suf.length ≤ left)
    (saved : ∀ h, E h ≤ freeCount (AtRows (lanePick h) V) 6 pre)
    (state : s.Perm ((LmetaNeeded.needed (6+pre.length) o (suf.map gateRefs)).toList.map (wireOf V))) :
    L122232Numeric.search d left s (packVector E) = true := by
  induction suf generalizing pre d left s E with
  | nil =>
    have size := state.length_eq
    simp [LmetaNeeded.needed] at size
    cases d <;> simp [L122232Numeric.search,size]
  | cons g suf ih =>
    let b := 6+pre.length
    let pre' := pre++[g]
    have hpre : 6+pre'.length = b+1 := by simp [pre',b,Nat.add_assoc]
    have intact : pre'++suf = G := by simpa [pre',List.append_assoc] using splitG
    have ⟨boundHere, factHere⟩ := suffixSetup pre (g::suf) V 6 (splitG ▸ bounds) (splitG ▸ facts)
    obtain ⟨ab,bb,bt⟩ := tailBounds boundHere
    obtain ⟨op,ft⟩ := factHere
    let future := LmetaNeeded.needed (b+1) o (suf.map gateRefs)
    by_cases used : b ∈ future
    · cases d with
      | zero => rfl
      | succ d =>
        let ia := g.1.1
        let ib := g.2.1
        let a := wireOf V ia
        let c := wireOf V ib
        let restIds := ((future.erase b).erase ia).erase ib
        let kx := decide (ia ∈ future)
        let ky := decide (ib ∈ future)
        let newWord := packWord (V b)
        let rs := restIds.toList.map (wireOf V)
        let next := L122232Numeric.mk newWord :: (L122232Numeric.keep kx a ++ L122232Numeric.keep ky c ++ rs)
        have hd : ia ≠ ib := ab.ne
        obtain ⟨before,after⟩ := LmetaSearch.decompositions future b ia ib used
          (Nat.ne_of_lt (ab.trans bb)) (Nat.ne_of_lt bb) hd
        have start : s.Perm (a::c::rs) := by
          apply state.trans
          simpa only [List.map_cons,LmetaNeeded.needed,show gateRefs g = (ia,ib) from rfl,
            show 6+pre.length = b from rfl,show LmetaNeeded.needed (b+1) o (suf.map gateRefs) = future from rfl,
            used,ite_true] using before.map (wireOf V)
        have mapped (k : Bool) (i : ℕ) :
            (LmetaSearch.keep k i).map (wireOf V) = L122232Numeric.keep k (wireOf V i) := by
          cases k <;> simp [LmetaSearch.keep,L122232Numeric.keep]
        have hnext : next.Perm (future.toList.map (wireOf V)) := by
          apply List.Perm.symm
          change (future.toList.map (wireOf V)).Perm (wireOf V b ::
            (L122232Numeric.keep (decide (ia∈future)) (wireOf V ia) ++
             L122232Numeric.keep (decide (ib∈future)) (wireOf V ib) ++ restIds.toList.map (wireOf V)))
          simpa only [List.map_cons,List.map_append,mapped] using after.map (wireOf V)
        have nextState : next.Perm ((LmetaNeeded.needed (6+pre'.length) o (suf.map gateRefs)).toList.map (wireOf V)) := by
          simpa only [hpre] using hnext
        have gate : newWord = L122232Numeric.inv g.1.2 a &&& L122232Numeric.inv g.2.2 c := by
          change packWord (V b) = signWord g.1.2 (packWord (V g.1.1)) &&&
            signWord g.2.2 (packWord (V g.2.1))
          exact (congrArg packWord op).trans (packedGateWords (V g.1.1) (V g.2.1) g.1.2 g.2.2)
        let credit := creditFlags newWord a.1 c.1
        let up : Fin 26 → ℕ := fun h => E h + (credit.testBit (64*h.val)).toNat
        have inc : SparseFlags credit := sparseOr (sparseOr (sparseRed _ _) (sparseRed _ _)) (sparseRed _ _)
        have newE : packVector up = L122232Numeric.newE newWord a c (packVector E) := by
          change packVector (fun h => E h + (credit.testBit (64*h.val)).toNat) = packVector E + credit
          rw [← packAdd,← packSparse credit inc]
        have updated (h : Fin 26) : up h ≤ freeCount (AtRows (lanePick h) V) 6 pre' :=
          newCredit V 6 pre g h ⟨ab.trans bb,bb⟩ E (saved h)
        apply L122232Numeric.step_accepts g.1.2 g.2.2 kx ky start newWord gate next rfl (packVector up) newE
        · have hlen := hnext.length_eq
          simp only [List.length_map,Finset.length_toList] at hlen
          have ord := wireOrdering suf (b+1) bt
          have h1 := LmetaNeeded.count (b+1) o (suf.map gateRefs) ord
          have h2 := LmetaNeeded.kept_le (b+1) o (suf.map gateRefs)
          change future.card + _ = _ at h1
          simp only [List.length_map] at h2
          simp only [List.length_cons] at budget
          omega
        · exact numericCover suf V (b+1) o q ft out next hnext
        · rw [equivalConstSum]
          exact numericGuard V pre' suf o q (intact ▸ bounds) (intact ▸ facts) primary out
            (intact ▸ hout) (intact ▸ limit) up updated next nextState lb
        · intro t ht
          exact ih pre' d (left-1) t up intact
            (by simp only [List.length_cons] at budget; omega) updated (ht.trans nextState)
    · have state' : s.Perm ((LmetaNeeded.needed (6+pre'.length) o (suf.map gateRefs)).toList.map
          (wireOf V)) := by
        rw [hpre]
        change s.Perm (future.toList.map (wireOf V))
        simpa only [List.map_cons,LmetaNeeded.needed,show 6+pre.length = b from rfl,
          show LmetaNeeded.needed (b+1) o (suf.map gateRefs) = future from rfl,used,ite_false] using state
      have updated (h : Fin 26) : E h ≤ freeCount (AtRows (lanePick h) V) 6 pre' := by
        rw [show pre' = pre++[g] from rfl,freeSplit]
        exact (saved h).trans (Nat.le_add_right _ _)
      exact ih pre' d left s E intact (by simp only [List.length_cons] at budget; omega) updated state'

private lemma composite6 : Composite 6 t6 := by
  have h : (∀ c : Bool, t6 ≠ fun _ => c) ∧ ∀ i : Fin 6, ∀ c : Bool,
      t6 ≠ signed c (raw i) := by decide +kernel
  exact ⟨h.1,fun i hi => h.2 ⟨i,hi⟩⟩

private lemma essentialSix : ∀ i : Fin 6, ∃ k : Fin 42, ∀ j : Fin 6,
    raw j (asRow (edgePairs.getD k.val (0,0)).1) ≠ raw j (asRow (edgePairs.getD k.val (0,0)).2) →
      j = i := by decide +kernel

private lemma rootState (V : ℕ → Table) (G : List Node) (o : ℕ) (q : Bool)
    (bounds : Bounds 6 G) (facts : NetFacts V 6 G)
    (primary : ∀ i < 6, V i = raw i) (out : signed q (V o) = t6) (hout : o < 6 + G.length) :
    L122232Numeric.start.Perm ((LmetaNeeded.needed 6 o (G.map gateRefs)).toList.map (wireOf V)) := by
  have ids : LmetaNeeded.needed 6 o (G.map gateRefs) = Finset.range 6 := by
    apply LmetaNeeded.all_inputs 6 o _ (wireOrdering G 6 bounds) (by simpa using hout)
    intro i hi
    obtain ⟨k,hk⟩ := essentialSix ⟨i,hi⟩
    let a := asRow (edgePairs.getD k.val (0,0)).1
    let c := asRow (edgePairs.getD k.val (0,0)).2
    have diff : V o a ≠ V o c := by
      intro e
      apply (edgeSelected k).2.2.2
      rw [←out]
      exact congrArg (fun z => xor z q) e
    refine ⟨fun i => V i a,fun i => V i c,pairDeps G V 6 facts a c,diff,?_⟩
    intro j hj h
    change V j a ≠ V j c at h
    rw [primary j hj] at h
    exact congrArg Fin.val (hk ⟨j,hj⟩ h)
  rw [ids]
  have num : (List.range 6).Perm (Finset.range 6).toList := by
    apply (List.perm_ext_iff_of_nodup List.nodup_range (Finset.nodup_toList _)).2
    simp
  rw [L122232Numeric.start,packedPrim,List.map_map]
  apply (num.map _).trans
  apply List.Perm.of_eq
  apply List.map_congr_left
  intro j hj
  have h := primary j (Finset.mem_range.mp (Finset.mem_toList.mp hj))
  simp only [wireOf,h,Function.comp_apply]

private lemma sixForcesSearch (hn : HasNet 6 t6 10)
    (lb : ∀ h cost, HasNet (laneArity h) (laneTarget h) cost → laneLower h ≤ cost) :
    L122232Numeric.search 8 10 L122232Numeric.start 0 = true := by
  obtain ⟨G,V,o,q,bounds,limit,_,hout,facts,primary,out⟩ := modelOfNet hn composite6
  have go := pathAccept V G o q bounds facts (fun i hi => ⟨i,hi,primary i hi⟩) out hout limit lb
    [] G 8 10 L122232Numeric.start (fun _ => 0) rfl limit (fun _ => Nat.zero_le _)
    (rootState V G o q bounds facts primary out hout)
  simpa only [packZero] using go

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private lemma laneTransport : ∀ h : Fin 26, laneTarget h = FiveCuts.naturalTarget h := by decide +kernel

private lemma allLaneCosts (h : Fin 26) (cost : ℕ)
    (hn : HasNet (laneArity h) (laneTarget h) cost) : laneLower h ≤ cost := by
  rw [laneTransport h] at hn
  exact FiveCuts.laneCost h cost hn

private lemma compileNeeded (G P : List Node) (V : ℕ → Table) (b o : ℕ)
    (bounds : Bounds b G) (facts : NetFacts V b G)
    (good : ValidNet inputs.length P)
    (prior : ∀ i ∈ LmetaNeeded.needed b o (G.map gateRefs), Encodes inputs P (V i)) :
    ∃ Q : List Node, ValidNet inputs.length Q ∧
      Q.length ≤ P.length + LmetaNeeded.kept b o (G.map gateRefs) ∧ Encodes inputs Q (V o) := by
  induction G generalizing b P with
  | nil => exact ⟨P,good,by simp [LmetaNeeded.kept],prior o (by simp [LmetaNeeded.needed])⟩
  | cons g G ih =>
    obtain ⟨ha,hb,bounds⟩ := tailBounds bounds
    obtain ⟨fact,facts⟩ := facts
    let f := LmetaNeeded.needed (b+1) o (G.map gateRefs)
    by_cases h : b ∈ f
    · have ha' : Encodes inputs P (V g.1.1) := prior _ (by simp [LmetaNeeded.needed,gateRefs,h,f] at *)
      have hb' : Encodes inputs P (V g.2.1) := prior _ (by simp [LmetaNeeded.needed,gateRefs,h,f] at *)
      obtain ⟨M,hm,ml,old,new⟩ := representAnd good (encodeSign ha' g.1.2) (encodeSign hb' g.2.2)
      have next (i : ℕ) (hi : i ∈ f) : Encodes inputs M (V i) := by
        by_cases eq : i = b
        · simpa only [eq,fact] using new
        · apply old _ (prior _ ?_)
          simpa [LmetaNeeded.needed,gateRefs,h,f,eq] using
            (show i = g.1.1 ∨ i = g.2.1 ∨ i ≠ b ∧ i ∈ f from Or.inr (Or.inr ⟨eq,hi⟩))
      obtain ⟨Q,hQ,sz,last⟩ := ih M (b+1) bounds facts hm next
      refine ⟨Q,hQ,?_,last⟩
      have hb : b ∈ LmetaNeeded.needed (b+1) o (G.map gateRefs) := h
      simp only [List.map_cons,LmetaNeeded.kept,hb,ite_true]
      omega
    · have hn : b ∉ LmetaNeeded.needed (b+1) o (G.map gateRefs) := h
      have next (i : ℕ) (hi : i ∈ f) : Encodes inputs P (V i) := by
        apply prior
        simpa [LmetaNeeded.needed,hn] using hi
      obtain ⟨Q,hQ,sz,last⟩ := ih P (b+1) bounds facts good next
      exact ⟨Q,hQ,by simpa [LmetaNeeded.kept,hn] using sz,last⟩

private lemma firstKept (g : Node) (G : List Node) (V : ℕ → Table) (o : ℕ) (q : Bool)
    (bounds : Bounds 6 (g::G)) (facts : NetFacts V 6 (g::G))
    (out : signed q (V o) = t6) (hout : o < 6+(g::G).length)
    (prim : ∀ i < 6, V i = raw i)
    (minimal : ∀ k, HasNet 6 t6 k → (g::G).length ≤ k) :
    6 ∈ LmetaNeeded.needed 7 o (G.map gateRefs) := by
  have good : ValidNet (basis 6).length [] := by intro i hi; simp at hi
  have prior (i : ℕ) (hi : i ∈ LmetaNeeded.needed 6 o ((g::G).map gateRefs)) :
      Encodes (basis 6) [] (V i) := by
    have lt := LmetaNeeded.needed_lt 6 o _ (wireOrdering _ 6 bounds) (by simpa using hout) i hi
    rw [prim i lt]
    exact seed _ _ lt
  obtain ⟨Q,ord,size,enc⟩ := compileNeeded (g::G) [] V 6 o bounds facts good prior
  have yes : HasNet 6 t6 Q.length :=
    ⟨Q,basisLen 6 ▸ ord,le_rfl,out ▸ encodeSign enc q⟩
  have low := minimal _ yes
  by_contra h
  have upper := LmetaNeeded.kept_le 7 o (G.map gateRefs)
  simp only [List.map_cons,LmetaNeeded.kept,h,ite_false,zero_add,List.length_nil] at size
  change Q.length ≤ LmetaNeeded.kept 7 o (G.map gateRefs) at size
  simp only [List.length_cons] at low
  simp only [List.length_map] at upper
  omega

private lemma minimalNet (hn : HasNet 6 t6 10) :
    ∃ k, HasNet 6 t6 k ∧ k ≤ 10 ∧ ∀ j, HasNet 6 t6 j → k ≤ j := by
  classical
  let h : ∃ k, HasNet 6 t6 k := ⟨10,hn⟩
  exact ⟨Nat.find h,Nat.find_spec h,Nat.find_min' h hn,fun _ hcost => Nat.find_min' h hcost⟩

private def twinPerms : List (List ℕ) := [[0, 1, 2, 3, 4, 5], [0, 1, 2, 4, 3, 5], [0, 2, 1, 3, 4, 5], [0, 2, 1, 4, 3, 5], [3, 1, 2, 0, 4, 5], [3, 1, 2, 4, 0, 5], [3, 2, 1, 0, 4, 5], [3, 2, 1, 4, 0, 5], [4, 1, 2, 0, 3, 5], [4, 1, 2, 3, 0, 5], [4, 2, 1, 0, 3, 5], [4, 2, 1, 3, 0, 5]]
private def choices : List ℕ := [0, 0, 2, 0, 1, 0, 0, 0, 0, 4, 5, 0, 2, 0, 2, 6, 7, 2, 0, 4, 6, 4, 8, 4, 1, 5, 7, 8, 5, 5, 0, 0, 2, 4, 5, 0]
private def ren (a b i : Fin 6) : Fin 6 :=
  ⟨((twinPerms.getD (choices.getD (6*a.val+b.val) 0) []).getD i 0)%6, by omega⟩

private def rootRho (a b : Fin 6) (x : Row) : Row := fun i =>
  if hi : i.val < 6 then raw (ren a b ⟨i.val,hi⟩) x else false

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private lemma preservesTarget : ∀ a b x, t6 (rootRho a b x) = t6 x := by decide +kernel

private lemma rootPrim : ∀ a b i : Fin 6, (fun x => raw i (rootRho a b x)) = raw (ren a b i) := by
  intro a b i
  funext x
  simp [raw,rootRho,i.isLt,show i.val < 8 by omega]

private def wp : List ℕ := [8, 8, 8, 10, 8, 12, 16, 8, 8, 16, 8, 32, 4, 5, 4, 4, 32, 4, 4, 12, 4, 20, 4, 32, 2, 3, 32, 2, 2, 2, 2, 10, 2, 18, 2, 32, 16, 1, 1, 3, 1, 5, 1, 1, 1, 16, 1, 32, 8, 1, 1, 3, 1, 5, 1, 8, 1, 1, 1, 32, 2, 1, 1, 2, 1, 4, 1, 8, 1, 16, 1, 1]
private def beg (i j : Fin 6) (bit : Bool) := wp.getD (12*i.val+2*j.val+bit.toNat) 0
private def lo (i j : Fin 6) (bit : Bool) : Row := asRow (beg i j bit)
private def hi (i j : Fin 6) (bit : Bool) : Row := asRow (beg i j bit + 2^i.val)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private lemma sensitiveSix : ∀ i j : Fin 6, ∀ z : Bool,
    let u := lo i j z
    let v := hi i j z
    t6 u ≠ t6 v ∧ (∀ k : Fin 6, k ≠ i → raw k u = raw k v) ∧
      (j ≠ i → raw j u = z ∧ raw j v = z) := by decide +kernel

private lemma stableFirst (a b i : Fin 6) (na nb : Bool) (hne : a ≠ b) :
    ∃ u v, t6 u ≠ t6 v ∧ (∀ k : Fin 6, k ≠ i → raw k u = raw k v) ∧
      ((signed na (raw a) u && signed nb (raw b) u) =
       (signed na (raw a) v && signed nb (raw b) v)) := by
  by_cases ha : i = a
  · subst i
    obtain ⟨h0,h1,h2⟩ := sensitiveSix a b nb
    obtain ⟨l,r⟩ := h2 hne.symm
    exact ⟨_,_,h0,h1,by simp [signed,l,r]⟩
  · by_cases hb : i = b
    · subst i
      obtain ⟨h0,h1,h2⟩ := sensitiveSix b a na
      obtain ⟨l,r⟩ := h2 hne
      exact ⟨_,_,h0,h1,by simp [signed,l,r]⟩
    · obtain ⟨h0,h1,_⟩ := sensitiveSix i i false
      exact ⟨_,_,h0,h1,by simp only [signed,h1 a (Ne.symm ha),h1 b (Ne.symm hb)]⟩

private lemma firstFull (g : Node) (G : List Node) (V : ℕ → Table) (o : ℕ) (q : Bool)
    (bounds : Bounds 6 (g::G)) (facts : NetFacts V 6 (g::G))
    (out : signed q (V o) = t6) (hout : o < 6+(g::G).length)
    (prim : ∀ i < 6, V i = raw i)
    (hk : 6 ∈ LmetaNeeded.needed 7 o (G.map gateRefs)) :
    LmetaNeeded.needed 7 o (G.map gateRefs) = Finset.range 7 := by
  obtain ⟨ab,br,tail⟩ := tailBounds bounds
  let a : Fin 6 := ⟨g.1.1,ab.trans br⟩
  let b : Fin 6 := ⟨g.2.1,br⟩
  have bound : ∀ x ∈ LmetaNeeded.needed 7 o (G.map gateRefs), x < 7 :=
    LmetaNeeded.needed_lt 7 o _ (wireOrdering _ _ tail) (by simp only [List.length_map]; simp at hout; omega)
  ext i
  constructor
  · exact fun hi => Finset.mem_range.mpr (bound i hi)
  · intro hi'
    have hi := Finset.mem_range.mp hi'
    by_cases h6 : i = 6
    · simpa [h6] using hk
    let j : Fin 6 := ⟨i,by omega⟩
    obtain ⟨u,v,hs,hp,hg⟩ := stableFirst a b j g.1.2 g.2.2 (fun e => ab.ne (congrArg Fin.val e))
    have sep : V o u ≠ V o v := by
      intro h
      apply hs
      rw [← out]
      exact congrArg (fun z => xor z q) h
    obtain ⟨w,hw,hd⟩ := LmetaNeeded.separates 7 o (G.map gateRefs) (pairDeps G V 7 facts.2 u v) sep
    have hw7 := bound w hw
    by_cases hnew : w = 6
    · subst w
      exfalso
      apply hd
      rw [facts.1,prim _ (ab.trans br),prim _ br]
      exact hg
    by_cases he : w = i
    · simpa only [he] using hw
    · exfalso
      apply hd
      rw [prim w (by omega)]
      exact hp ⟨w,by omega⟩ (fun e => he (congrArg Fin.val e))

private def pw (i : Fin 6) : L122232Numeric.Wire := L122232Numeric.mk (L122232Numeric.prim.getD i 0)
private def rootWord (a b : Fin 6) (p q : Bool) :=
  L122232Numeric.inv p (pw a) &&& L122232Numeric.inv q (pw b)
private def rootE (a b : Fin 6) (p q : Bool) :=
  L122232Numeric.newE (rootWord a b p q) (pw a) (pw b) 0
private def rootInputs (a b : Fin 6) (p q : Bool) : List L122232Numeric.Wire :=
  L122232Numeric.mk (rootWord a b p q) :: L122232Numeric.start
private def repCode : List (Fin 6 × Fin 6 × Bool × Bool) :=
  [(0,1,true,true),(0,3,true,true),(0,5,true,false),(0,5,true,true),
   (1,5,true,false),(1,5,true,true)]
private def repState (k : Fin 6) : List L122232Numeric.Wire :=
  let (a,b,p,q) := repCode.getD k (0,0,false,false)
  L122232Numeric.mk (rootWord a b p q) :: pw a :: pw b :: ((L122232Numeric.start.erase (pw a)).erase (pw b))
private def repE (k : Fin 6) : Nat :=
  let (a,b,p,q) := repCode.getD k (0,0,false,false)
  rootE a b p q

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma rootCover : ∀ i j : Fin 6, i < j → ∀ p q : Bool,
    let a := ren i j i
    let b := ren i j j
    let s := rootInputs a b p q
    let e := rootE a b p q
    ((e + L122232Numeric.consts s + L122232Numeric.bias) &&& L122232Numeric.flags) = 0 →
      ∃ k : Fin 6, (repState k).Perm s ∧ repE k = e := by decide +kernel

private lemma pw_eq (i : Fin 6) : pw i = L122232Numeric.mk (packWord (raw i)) := by
  unfold pw
  rw [packedPrim]
  simp [List.getD_eq_getElem?_getD,i.isLt]

private lemma inputPerm : ∀ a b : Fin 6,
    L122232Numeric.start.Perm ((List.range 6).map fun i => pw (ren a b ⟨i%6,by omega⟩)) := by
  decide +kernel

private lemma fullState (V : Nat → Table) (a b : Fin 6) (p q : Bool)
    (original : ∀ i : Fin 6, V i = raw (ren a b i))
    (gate : packWord (V 6) = rootWord (ren a b a) (ren a b b) p q) :
    (rootInputs (ren a b a) (ren a b b) p q).Perm
      ((Finset.range 7).toList.map (wireOf V)) := by
  have nums (n : Nat) : (List.range n).Perm (Finset.range n).toList := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_range) (Finset.nodup_toList _)).2
    simp
  have tail : L122232Numeric.start.Perm ((List.range 6).map (wireOf V)) := by
    apply (inputPerm a b).trans
    apply List.Perm.of_eq
    apply List.map_congr_left
    intro i hi
    have lt : i < 6 := List.mem_range.mp hi
    have e : (⟨i%6,by omega⟩ : Fin 6) = ⟨i,lt⟩ := Fin.ext (Nat.mod_eq_of_lt lt)
    rw [e,pw_eq]
    unfold wireOf
    rw [show V i = raw (ren a b ⟨i,lt⟩) from original ⟨i,lt⟩]
  apply List.Perm.trans _ ((nums 7).map _)
  unfold rootInputs
  rw [← gate]
  change (wireOf V 6 :: L122232Numeric.start).Perm ((List.range 7).map (wireOf V))
  apply (tail.cons _).trans
  rw [show List.range 7 = List.range 6 ++ [6] from List.range_succ]
  simp only [List.map_append,List.map_cons,List.map_nil]
  simpa using (List.perm_middle (l₁ := (List.range 6).map (wireOf V)) (l₂ := []) (a := wireOf V 6)).symm

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private lemma rootComposite : Composite 6 t6 := by
  have h : (∀ c : Bool, t6 ≠ fun _ => c) ∧ ∀ i : Fin 6, ∀ c : Bool, t6 ≠ signed c (raw i) := by decide +kernel
  exact ⟨h.1,fun i hi => h.2 ⟨i,hi⟩⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma noSixViaReps
    (lb : ∀ h cost, HasNet (laneArity h) (laneTarget h) cost → laneLower h ≤ cost)
    (reps : ∀ k : Fin 6, L122232Numeric.search 7 9 (repState k) (repE k) = false) :
    ¬ HasNet 6 t6 10 := by
  intro hn
  obtain ⟨k,net,h10,hmin⟩ := minimalNet hn
  obtain ⟨P,V,o,q,bnd,hk,hlo,hout,facts,pr,out⟩ := modelOfNet net rootComposite
  cases P with
  | nil => simp at hout; omega
  | cons g G =>
    obtain ⟨ab,br,bt⟩ := tailBounds bnd
    let i : Fin 6 := ⟨g.1.1,ab.trans br⟩
    let j : Fin 6 := ⟨g.2.1,br⟩
    let a := ren i j i
    let b := ren i j j
    let U : ℕ → Table := fun t x => V t (rootRho i j x)
    have reach := firstKept g G V o q bnd facts out hout pr (fun c he => hk.trans (hmin c he))
    have all := firstFull g G V o q bnd facts out hout pr reach
    have ufacts : NetFacts U 6 (g::G) := restrictFacts (g::G) V 6 (rootRho i j) facts
    have uout : signed q (U o) = t6 := by
      funext x
      exact (congrFun out (rootRho i j x)).trans (preservesTarget i j x)
    have uprim (t : Fin 6) : U t = raw (ren i j t) := by
      change (fun x => V t (rootRho i j x)) = _
      rw [pr t t.isLt]
      exact rootPrim _ _ _
    have seeded (t : ℕ) (ht : t < 6) : ∃ j < 6, U t = raw j :=
      ⟨_,(ren i j ⟨t,ht⟩).isLt,uprim ⟨t,ht⟩⟩
    have A : L122232Numeric.mk (packWord (U g.1.1)) = pw a := by
      exact (congrArg (fun t => L122232Numeric.mk (packWord t)) (uprim i)).trans (pw_eq a).symm
    have B : L122232Numeric.mk (packWord (U g.2.1)) = pw b := by
      exact (congrArg (fun t => L122232Numeric.mk (packWord t)) (uprim j)).trans (pw_eq b).symm
    have gate : packWord (U 6) = rootWord a b g.1.2 g.2.2 := by
      have gg := (congrArg packWord ufacts.1).trans (packedGateWords _ _ _ _)
      exact gg.trans (congrArg₂ (fun aa bb => L122232Numeric.inv g.1.2 aa &&& L122232Numeric.inv g.2.2 bb) A B)
    let credit := creditFlags (packWord (U 6)) (packWord (U g.1.1)) (packWord (U g.2.1))
    let E : Fin 26 → ℕ := fun h => (credit.testBit (64*h.val)).toNat
    have saved (h : Fin 26) : E h ≤ freeCount (AtRows (lanePick h) U) 6 [g] := by
      simpa only [E,credit,List.length_nil,Nat.add_zero,Nat.zero_add,List.nil_append] using newCredit U 6 [] g h ⟨ab.trans br,br⟩ (fun _ => 0) (by rfl)
    have inc : SparseFlags credit := sparseOr (sparseOr (sparseRed _ _) (sparseRed _ _)) (sparseRed _ _)
    have en : packVector E = rootE a b g.1.2 g.2.2 := by
      have h := (packSparse credit inc).symm
      change packVector E = credit at h
      have ap : packWord (U g.1.1) = (pw a).1 := (congrArg packWord (uprim i)).trans (congrArg Prod.fst (pw_eq a)).symm
      have bp : packWord (U g.2.1) = (pw b).1 := (congrArg packWord (uprim j)).trans (congrArg Prod.fst (pw_eq b)).symm
      have aux : credit = creditFlags (rootWord a b g.1.2 g.2.2) (pw a).1 (pw b).1 := by
        change creditFlags _ _ _ = _
        rw [gate, ap, bp]
      exact (h.trans aux).trans (Nat.zero_add _).symm
    let s := rootInputs a b g.1.2 g.2.2
    have state : s.Perm ((LmetaNeeded.needed (6+[g].length) o (G.map gateRefs)).toList.map (wireOf U)) := by
      change s.Perm ((LmetaNeeded.needed 7 o (G.map gateRefs)).toList.map _)
      rw [all]
      exact fullState U i j _ _ uprim gate
    have gd := numericGuard U [g] G o q bnd ufacts seeded uout hout (hk.trans h10)
        E saved s state lb
    rw [← equivalConstSum, en] at gd
    obtain ⟨r,rs,re⟩ := rootCover i j ab g.1.2 g.2.2 gd
    have path := pathAccept U (g::G) o q bnd ufacts seeded uout hout (hk.trans h10) lb
      [g] G 7 9 (repState r) E rfl (by simp at hk; omega) saved (rs.trans state)
    have ee : packVector E = repE r := en.trans re.symm
    have hp : L122232Numeric.search 7 9 (repState r) (repE r) = true :=
      (congrArg (fun z => L122232Numeric.search 7 9 (repState r) z) ee.symm).trans path
    exact Bool.noConfusion (hp.symm.trans (reps r))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
private lemma checkedRoots : ∀ k : Fin 6, L122232Numeric.search 7 9 (repState k) (repE k) = false := by
  intro k
  fin_cases k
  · change L122232Numeric.search 7 9 (repState 0) (repE 0) = false
    rw [show repState 0 = [L122232Numeric.mw6,L122232Numeric.mw0,L122232Numeric.mw1,L122232Numeric.mw2,L122232Numeric.mw3,L122232Numeric.mw4,L122232Numeric.mw5] by decide +kernel,
      show repE 0 = L122232Numeric.me0 by decide +kernel]
    exact L122232Numeric.root0
  · change L122232Numeric.search 7 9 (repState 1) (repE 1) = false
    rw [show repState 1 = [L122232Numeric.mw8,L122232Numeric.mw0,L122232Numeric.mw3,L122232Numeric.mw1,L122232Numeric.mw2,L122232Numeric.mw4,L122232Numeric.mw5] by decide +kernel,
      show repE 1 = L122232Numeric.me2 by decide +kernel]
    exact L122232Numeric.root2
  · change L122232Numeric.search 7 9 (repState 2) (repE 2) = false
    rw [show repState 2 = [L122232Numeric.mw10,L122232Numeric.mw0,L122232Numeric.mw5,L122232Numeric.mw1,L122232Numeric.mw2,L122232Numeric.mw3,L122232Numeric.mw4] by decide +kernel,
      show repE 2 = L122232Numeric.me4 by decide +kernel]
    exact L122232Numeric.root4
  · change L122232Numeric.search 7 9 (repState 3) (repE 3) = false
    rw [show repState 3 = [L122232Numeric.mw11,L122232Numeric.mw0,L122232Numeric.mw5,L122232Numeric.mw1,L122232Numeric.mw2,L122232Numeric.mw3,L122232Numeric.mw4] by decide +kernel,
      show repE 3 = L122232Numeric.me4 by decide +kernel]
    exact L122232Numeric.root5
  · change L122232Numeric.search 7 9 (repState 4) (repE 4) = false
    rw [show repState 4 = [L122232Numeric.mw14,L122232Numeric.mw1,L122232Numeric.mw5,L122232Numeric.mw0,L122232Numeric.mw2,L122232Numeric.mw3,L122232Numeric.mw4] by decide +kernel,
      show repE 4 = L122232Numeric.me7 by decide +kernel]
    exact L122232Numeric.root8
  · change L122232Numeric.search 7 9 (repState 5) (repE 5) = false
    rw [show repState 5 = [L122232Numeric.mw15,L122232Numeric.mw1,L122232Numeric.mw5,L122232Numeric.mw0,L122232Numeric.mw2,L122232Numeric.mw3,L122232Numeric.mw4] by decide +kernel,
      show repE 5 = L122232Numeric.me7 by decide +kernel]
    exact L122232Numeric.root9

end PEqualNP.Outside.L_meta_122232

theorem PEqualNP.Outside.L_meta_122232 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 3, 4, 1, 5, 2, 5, 1, 6, 2, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 3, 4, 1, 5, 2, 5, 1, 6, 2, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 3, 4, 1, 5, 2, 5, 1, 6, 2, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 3, 4, 1, 5, 2, 5, 1, 6, 2, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 3, 4, 1, 5, 2, 5, 1, 6, 2, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 3, 4, 1, 5, 2, 5, 1, 6, 2, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
  intro gates o allowed unique computes
  by_cases large : 15 ≤ gates.length
  · exact ⟨PEqualNP.Outside.L_meta_122232.net,22, PEqualNP.Outside.L_meta_122232.netMonotone,
      large,PEqualNP.Outside.L_meta_122232.netCorrect⟩
  by_cases usesNot : ∃ g ∈ gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.not
  · let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨gates,o⟩
    have fan : PEqualNP.MetaComplexity.FanInTwo C := allowed
    obtain ⟨gs,valid,bound,available⟩ := PEqualNP.Outside.L_meta_122232.representCircuit C fan usesNot
    obtain ⟨P,ordered,size,encoded⟩ := PEqualNP.Outside.L_meta_122232.regularize gs valid
    have eq : (fun r => C.eval (List.ofFn r)) = PEqualNP.Outside.L_meta_122232.t8 := by
      funext r
      exact (computes r).trans (PEqualNP.Outside.L_meta_122232.targetAgrees r).symm
    have eight : PEqualNP.Outside.L_meta_122232.HasNet 8 PEqualNP.Outside.L_meta_122232.t8 13 := by
      change gs.length < gates.length at bound
      exact ⟨P,ordered,by omega,eq ▸ encoded _ available⟩
    have six := PEqualNP.Outside.L_meta_122232.sevenToSix (PEqualNP.Outside.L_meta_122232.eightToSeven eight)
    exact (PEqualNP.Outside.L_meta_122232.noSixViaReps PEqualNP.Outside.L_meta_122232.allLaneCosts PEqualNP.Outside.L_meta_122232.checkedRoots six).elim
  · refine ⟨gates,o,?_,le_rfl,computes⟩
    intro g hg
    obtain ⟨ops,len⟩ := allowed g hg
    refine ⟨?_,len⟩
    rcases ops with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (usesNot ⟨g,hg,h⟩).elim
