import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61289_aux
open Classical

abbrev Cell := Fin 5 × Fin 5
abbrev Mat := Set Cell
abbrev Bank := Set Mat
abbrev Gate := Mat × Mat × Bool

def start : Bank := {s | (∃ a : Set (Fin 5), s = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), s = {p | p.2 ∈ a})}
def step (A : Bank) (g : Gate) : Bank :=
  A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)}
def goalBit (p : Cell) : Bool := Nat.testBit 28809313 (5*p.1.val+p.2.val)
def goalSet : Mat := {p | goalBit p=true}
def gateBit (op a b : Bool) := if op then a && b else a || b
def code (n : ℕ) (f : ℕ → Bool) := Nat.ofBits (fun i : Fin n => f i.val)
lemma code_lt (n : ℕ) (f : ℕ → Bool) : code n f < 2^n := Nat.ofBits_lt_two_pow _
lemma code_bit {n i : ℕ} (h : i<n) (f : ℕ → Bool) : (code n f).testBit i = f i :=
  Nat.testBit_ofBits_lt _ i h

noncomputable def bit (s : Mat) (p : Cell) : Bool := decide (p∈s)
noncomputable def encodeEnv (q : ℕ) (env : ℕ → Mat) (p : Cell) := code q (fun i => bit (env i) p)
def fits (q f : ℕ) (env : ℕ → Mat) : Prop :=
  ∀ p : Cell, f.testBit (encodeEnv q env p)=goalBit p
def available (A : Bank) (q : ℕ) (env : ℕ → Mat) : Prop := ∀ i<q, env i ∈ A

lemma bit_gate {s a b : Mat} {op : Bool} (e : s = if op then a ∩ b else a ∪ b) (p : Cell) :
    bit s p = gateBit op (bit a p) (bit b p) := by
  classical
  cases op <;> simp [e,bit,gateBit]

def src (mapping j : ℕ) := (mapping >>> (3*j)) % 8
def feed {α : Type} (q : ℕ) (a b : α) (env : ℕ → α) (i : ℕ) :=
  if i=q then a else if i=q+1 then b else env i

def safeMap (q q' mask mapping : ℕ) : Bool :=
  (List.range q').all (fun j => let i := src mapping j
    decide (i=q ∨ i=q+1 ∨ (i<q ∧ mask.testBit i = false)))

def substCode (q mask : ℕ) (op : Bool) (u : ℕ) := code q
  (fun i => if mask.testBit i then gateBit op (u.testBit q) (u.testBit (q+1)) else u.testBit i)
def mapCode (n mapping u : ℕ) := code n (fun j => u.testBit (src mapping j))

def validMove (q f q' f' mask mapping : ℕ) (op : Bool) : Bool :=
  safeMap q q' mask mapping &&
  (List.range (2^(q+2))).all (fun u => f.testBit (substCode q mask op u) == f'.testBit (mapCode q' mapping u))

lemma pullMove {A : Bank} {g : Gate} {q f q' f' mask mapping : ℕ} {env : ℕ → Mat}
    (he : fits q f env) (hAvail : available (step A g) q env)
    (masked : ∀ i<q, mask.testBit i = true ↔ env i ∉ A)
    (bad : ∃ i<q, env i ∉ A) (ok : validMove q f q' f' mask mapping g.2.2 = true) :
    ∃ env' : ℕ → Mat, fits q' f' env' ∧ available A q' env' := by
  classical
  obtain ⟨i,hi,hb⟩ := bad
  have getGate (j : ℕ) (hj : j<q) (hn : env j∉A) :
      g.1∈A ∧ g.2.1∈A ∧ env j = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1) :=
    (hAvail j hj).resolve_left hn
  obtain ⟨ha,hb',_⟩ := getGate i hi hb
  simp only [validMove,Bool.and_eq_true] at ok
  obtain ⟨hsafe,htruth⟩ := ok
  have index (j : ℕ) (hj : j<q') : let v := src mapping j
      v=q ∨ v=q+1 ∨ (v<q ∧ mask.testBit v=false) := by
    exact of_decide_eq_true (List.all_eq_true.mp hsafe j (List.mem_range.mpr hj))
  let aug := feed q g.1 g.2.1 env
  let newEnv (j : ℕ) := aug (src mapping j)
  refine ⟨newEnv,?_,?_⟩
  · intro p
    let u := encodeEnv (q+2) aug p
    have uhl : u < 2^(q+2) := code_lt _ _
    have ub (j : ℕ) (hj : j<q+2) : u.testBit j = bit (aug j) p := code_bit hj _
    have hleft : substCode q mask g.2.2 u = encodeEnv q env p := by
      unfold substCode encodeEnv code
      congr 1; funext j
      by_cases h : mask.testBit j.val=true
      · have hg := (getGate j j.isLt ((masked _ j.isLt).mp h)).2.2
        simp only [h,ite_true,ub q (by omega),ub (q+1) (by omega)]
        simpa [aug,feed] using (bit_gate hg p).symm
      · have ne1 : j.val≠q := by omega
        have ne2 : j.val≠q+1 := by omega
        simp [h,ub j (by omega),aug,feed,ne1,ne2]
    have hright : mapCode q' mapping u = encodeEnv q' newEnv p := by
      unfold mapCode encodeEnv code
      congr 1; funext j
      have h := index j j.isLt
      exact ub _ (by dsimp only at h; rcases h with h|h|h <;> omega)
    have ht := List.all_eq_true.mp htruth u (List.mem_range.mpr uhl)
    change (_ == _) = true at ht
    have equal := beq_iff_eq.mp ht
    rw [hleft,hright] at equal
    exact equal.symm.trans (he p)
  · intro j hj
    rcases index j hj with h|h|⟨hl,hb0⟩
    · simpa [newEnv,aug,feed,h] using ha
    · simpa [newEnv,aug,feed,h] using hb'
    · have mem : env (src mapping j) ∈ A := by
        by_contra hnot
        have := (masked _ hl).mpr hnot
        simp_all
      simpa [newEnv,aug,feed,show src mapping j≠q by omega,show src mapping j≠q+1 by omega] using mem

def separates (D : Finset Mat) : Prop :=
  ∀ p t : Cell, (∀ z∈D, bit z p=bit z t) → goalBit p=goalBit t

lemma unroll (A : Bank) (gs : List Gate) (D : Finset Mat)
    (hav : ∀ z∈D, z∈gs.foldl step A) (sep : separates D) :
    ∃ E : Finset Mat, (∀ z∈E, z∈A) ∧ separates E ∧ E.card ≤ D.card+gs.length := by
  classical
  induction gs using List.reverseRecOn generalizing D with
  | nil => exact ⟨D,hav,sep,by simp⟩
  | append_singleton gs g ih =>
    let B := gs.foldl step A
    have all : ∀ z∈D, z∈step B g := by simpa [B,List.foldl_append] using hav
    by_cases h : ∀ z∈D, z∈B
    · obtain ⟨E,hs,he,hn⟩ := ih D h sep
      exact ⟨E,hs,he,by simp; omega⟩
    · push_neg at h
      obtain ⟨y,hy,hbad⟩ := h
      have hg := (all y hy).resolve_left hbad
      let E := insert g.1 (insert g.2.1 (D.erase y))
      have inE : ∀ z∈E, z∈B := by
        intro z hz
        simp only [E,Finset.mem_insert,Finset.mem_erase] at hz
        rcases hz with rfl|rfl|⟨ne,hd⟩
        · exact hg.1
        · exact hg.2.1
        · rcases all z hd with hb|hb
          · exact hb
          · exact (ne (hb.2.2.trans hg.2.2.symm)).elim
      have sepE : separates E := by
        intro p t eq; apply sep; intro z hz
        by_cases hzy : z=y
        · subst z
          rw [bit_gate hg.2.2 p,bit_gate hg.2.2 t,eq g.1 (by simp [E]),eq g.2.1 (by simp [E])]
        · exact eq z (by simp [E,Finset.mem_erase.mpr ⟨hzy,hz⟩])
      have nE : E.card ≤ D.card+1 := by
        have h1 := Finset.card_insert_le g.1 (insert g.2.1 (D.erase y))
        have h2 := Finset.card_insert_le g.2.1 (D.erase y)
        have h3 := Finset.card_erase_add_one hy
        dsimp only [E]; omega
      obtain ⟨F,hF,hS,hN⟩ := ih E inE sepE
      exact ⟨F,hF,hS,by simp; omega⟩

def coord (axis : Bool) (i j : Fin 5) : Cell := if axis then (j,i) else (i,j)
def coordOn (axis : Bool) (p : Cell) := if axis then p.2 else p.1
def pureOn (axis : Bool) (s : Mat) : Prop := ∃ a : Set (Fin 5), s = {p | coordOn axis p∈a}

lemma pure_cover {s : Mat} (h : s∈start) : pureOn false s ∨ pureOn true s := h

lemma along {axis : Bool} {s : Mat} (h : pureOn axis s) (i j k : Fin 5) :
    bit s (coord axis i j)=bit s (coord axis i k) := by
  obtain ⟨a,rfl⟩ := h
  cases axis <;> rfl

lemma across {axis : Bool} {s : Mat} (h : pureOn (!axis) s) (i j k : Fin 5) :
    bit s (coord axis i j)=bit s (coord axis k j) := by
  obtain ⟨a,rfl⟩ := h
  cases axis <;> rfl

lemma distinctAxes : ∀ (axis : Bool) (i k : Fin 5),
    (∀ j : Fin 5, goalBit (coord axis i j)=goalBit (coord axis k j)) → i=k := by decide

lemma three (D S : Finset Mat) (axis : Bool) (sep : separates D)
    (hs : ∀ z∈D, if z∈S then pureOn axis z else pureOn (!axis) z) : 3≤S.card := by
  classical
  let labels (i : Fin 5) (z : ↥S) := bit z.val (coord axis i 0)
  have inj : Function.Injective labels := by
    intro i k hh
    apply distinctAxes axis i k
    intro j
    apply sep
    intro z hz
    have ty := hs z hz
    by_cases h : z∈S
    · rw [if_pos h] at ty
      have e := congrFun hh ⟨z,h⟩
      exact (along ty i j 0).trans (e.trans (along ty k 0 j))
    · rw [if_neg h] at ty
      exact across ty i j k
  have card := Fintype.card_le_of_injective labels inj
  simp only [Fintype.card_fin,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe] at card
  by_contra! h
  have hh := Nat.pow_le_pow_right (by decide : 0<2) (show S.card≤2 by omega)
  omega

lemma sixFree (E : Finset Mat) (hav : ∀ z∈E, z∈start) (sep : separates E) : 6 ≤ E.card := by
  classical
  let R := E.filter (pureOn false)
  have hr : 3 ≤ R.card := three E R false sep (by
    intro z hz; by_cases h : z∈R
    · rw [if_pos h]; exact (Finset.mem_filter.mp h).2
    · rw [if_neg h]; exact (pure_cover (hav _ hz)).resolve_left (fun a => h (Finset.mem_filter.mpr ⟨hz,a⟩)))
  have hc : 3 ≤ (E\R).card := three E (E\R) true sep (by
    intro z hz; by_cases h : z∈R
    · rw [if_neg (fun hh => (Finset.mem_sdiff.mp hh).2 h)]; exact (Finset.mem_filter.mp h).2
    · rw [if_pos (Finset.mem_sdiff.mpr ⟨hz,h⟩)]
      exact (pure_cover (hav _ hz)).resolve_left (fun a => h (Finset.mem_filter.mpr ⟨hz,a⟩)))
  have e := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (s := E) (p := pureOn false))
  change (E\R).card+R.card=E.card at e
  omega

def kept (q mask : ℕ) := (List.range q).filter (fun i => !(mask.testBit i))

lemma smallMove {gs : List Gate} {g : Gate} {q f mask : ℕ} {env : ℕ → Mat}
    (fit : fits q f env) (hav : available (step (gs.foldl step start) g) q env)
    (masked : ∀ i<q, mask.testBit i=true ↔ env i∉gs.foldl step start)
    (bad : ∃ i<q, env i∉gs.foldl step start) :
    6 ≤ (kept q mask).length + 2 + gs.length := by
  classical
  let A := gs.foldl step start
  obtain ⟨j,hj,hj'⟩ := bad
  have gate (i : ℕ) (hi : i<q) (hm : env i∉A) := (hav i hi).resolve_left hm
  have hg := gate j hj hj'
  let known := ((kept q mask).map env).toFinset
  let D := insert g.1 (insert g.2.1 known)
  have hk (i : ℕ) (hi : i<q) (hm : env i∈A) : env i∈known := by
    have hmask : mask.testBit i=false := Bool.eq_false_iff.mpr (fun h => (masked i hi).mp h hm)
    apply List.mem_toFinset.mpr
    exact List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr hi,by simp [hmask]⟩,rfl⟩
  have hd : ∀ z∈D, z∈A := by
    intro z h; simp only [D,Finset.mem_insert] at h
    rcases h with rfl|rfl|h
    · exact hg.1
    · exact hg.2.1
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      obtain ⟨il,m⟩ := List.mem_filter.mp hi
      exact by_contra (fun hn => by have := (masked i (List.mem_range.mp il)).mpr hn; simp_all)
  have sep : separates D := by
    intro p t eq
    rw [← fit p,← fit t]
    apply congrArg (fun n => f.testBit n)
    unfold encodeEnv code
    congr 1; funext i
    change bit (env i) p=bit (env i) t
    by_cases h : env i.val ∈ A
    · exact eq _ (by simp [D,hk _ i.isLt h])
    · have e := (gate i i.isLt h).2.2
      rw [bit_gate e p,bit_gate e t,eq g.1 (by simp [D]),eq g.2.1 (by simp [D])]
  obtain ⟨E,ha,hs,hn⟩ := unroll start gs D hd sep
  have h1 := Finset.card_insert_le g.1 (insert g.2.1 known)
  have h2 := Finset.card_insert_le g.2.1 known
  have h3 : known.card ≤ (kept q mask).length := by simpa [known] using List.toFinset_card_le ((kept q mask).map env)
  have := sixFree E ha hs
  dsimp only [D] at hn
  omega

def baseBad (q f : ℕ) := ∀ env : ℕ → Mat, fits q f env → available start q env → False

lemma baseSmall {q f : ℕ} (small : q<6) : baseBad q f := by
  classical
  intro env h hav
  let D := ((List.range q).map env).toFinset
  have a : ∀ s∈D, s∈start := by
    intro s hs
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
    exact hav i (List.mem_range.mp hi)
  have sep : separates D := by
    intro p t eq
    rw [← h p,← h t]
    apply congrArg (fun j => f.testBit j)
    unfold encodeEnv code
    congr 1; funext i
    exact eq (env i.val) (List.mem_toFinset.mpr (List.mem_map.mpr ⟨i,List.mem_range.mpr i.isLt,rfl⟩))
  have card : D.card≤q := by simpa [D] using List.toFinset_card_le ((List.range q).map env)
  have := sixFree D a sep
  omega

def impossible (q f k : ℕ) := ∀ (gs : List Gate), gs.length≤k →
  ∀ env : ℕ → Mat, fits q f env → available (gs.foldl step start) q env → False

lemma noGates {q f : ℕ} (h : baseBad q f) : impossible q f 0 := by
  rintro (_|⟨g,gs⟩) small
  · exact h
  · simp at small

structure Node (k : ℕ) where
  arity : ℕ
  table : ℕ
  checked : impossible arity table k


def colData : ℕ → List ℕ
  | 0 => [0,0,0,0,0,0,0,0]
  | 1 => [2,0,0,0,0,0,0,0]
  | 2 => [10,12,0,0,0,0,0,0]
  | 3 => [170,204,240,0,0,0,0,0]
  | 4 => [43690,52428,61680,65280,0,0,0,0]
  | 5 => [2863311530,3435973836,4042322160,4278255360,4294901760,0,0,0]
  | 6 => [12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320,0,0]
  | 7 => [(12297829382473034410*2^64+12297829382473034410),(14757395258967641292*2^64+14757395258967641292),(17361641481138401520*2^64+17361641481138401520),(18374966859414961920*2^64+18374966859414961920),(18446462603027742720*2^64+18446462603027742720),(18446744069414584320*2^64+18446744069414584320),(18446744073709551615*2^64+0),0]
  | 8 => [(((12297829382473034410*2^64+12297829382473034410)*2^64+12297829382473034410)*2^64+12297829382473034410),(((14757395258967641292*2^64+14757395258967641292)*2^64+14757395258967641292)*2^64+14757395258967641292),(((17361641481138401520*2^64+17361641481138401520)*2^64+17361641481138401520)*2^64+17361641481138401520),(((18374966859414961920*2^64+18374966859414961920)*2^64+18374966859414961920)*2^64+18374966859414961920),(((18446462603027742720*2^64+18446462603027742720)*2^64+18446462603027742720)*2^64+18446462603027742720),(((18446744069414584320*2^64+18446744069414584320)*2^64+18446744069414584320)*2^64+18446744069414584320),(((18446744073709551615*2^64+0)*2^64+18446744073709551615)*2^64+0),(((18446744073709551615*2^64+18446744073709551615)*2^64+0)*2^64+0)]
  | _ => []

def muxSlice (select : ℕ → ℕ) (full wire lo hi : ℕ) :=
  if lo=hi then select lo
  else (select lo &&& (full ^^^ wire)) ||| (select hi &&& wire)

lemma muxSlice_bit (select : ℕ → ℕ) {full wire u lo hi : ℕ} (h : full.testBit u=true) :
    (muxSlice select full wire lo hi).testBit u =
      if wire.testBit u then (select hi).testBit u else (select lo).testBit u := by
  by_cases e : lo=hi
  · simp [muxSlice,e]
  · cases v : wire.testBit u <;> simp [muxSlice,e,h,v]

def evalVec (X : ℕ → ℕ) (full : ℕ) : ℕ → ℕ → ℕ
  | 0,f => if f.testBit 0 then full else 0
  | n+1,f => if f=0 then 0 else
      let size := 2^n
      muxSlice (evalVec X full n) full (X n) (f%2^size) (f >>> size)

lemma evalVec_bit (X : ℕ → ℕ) {full u : ℕ} (h : full.testBit u=true)
    (n v f : ℕ) (small : v<2^n) (bits : ∀ i<n, (X i).testBit u=v.testBit i) :
    (evalVec X full n f).testBit u=f.testBit v := by
  induction n generalizing v f with
  | zero =>
    have vz : v=0 := by simpa using small
    subst v
    cases h0 : f.testBit 0 <;> simp [evalVec,h0,h]
  | succ n ih =>
    by_cases zero : f=0
    · simp [evalVec,zero]
    simp only [evalVec,if_neg zero,muxSlice_bit _ h,bits n (by omega)]
    by_cases lt : v<2^n
    · rw [Nat.testBit_lt_two_pow lt,if_neg (by decide),ih v _ lt (fun i hi => bits i (by omega))]
      simp [lt]
    · have on := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (Nat.le_of_not_gt lt) small
      let a := v-2^n
      have eq : 2^n+a=v := by dsimp only [a]; omega
      have bound : a<2^n := by rw [Nat.pow_succ] at small; omega
      have bi (i : ℕ) (hi : i<n) : (X i).testBit u=a.testBit i := by
        rw [bits i (by omega),← eq]
        exact Nat.testBit_two_pow_add_gt hi a
      rw [on,if_pos rfl,ih a _ bound bi,Nat.testBit_shiftRight,eq]

def colsOK (width : ℕ) := (List.range 8).all (fun i =>
  (colData width)[i]?.getD 0 == code (2^width) (fun u => u.testBit i))

set_option maxRecDepth 10000 in
lemma cols_checked : ∀ width : Fin 9, colsOK width.val=true := by decide +kernel

def varCol (w i : ℕ) := if w<9 ∧ i<8 then (colData w)[i]?.getD 0
  else code (2^w) (fun u => u.testBit i)

lemma varCol_bit (w i : ℕ) {u : ℕ} (hu : u<2^w) : (varCol w i).testBit u=u.testBit i := by
  unfold varCol
  split
  next h =>
    have c := (beq_iff_eq.mp (List.all_eq_true.mp (cols_checked ⟨w,h.1⟩) i (List.mem_range.mpr h.2)))
    change (colData w)[i]?.getD 0=code (2^w) (fun t => t.testBit i) at c
    rw [c,code_bit hu]
  next => exact code_bit hu _

def substWire (q mask : ℕ) (op : Bool) (i : ℕ) :=
  if mask.testBit i then
    if op then varCol (q+2) q &&& varCol (q+2) (q+1)
    else varCol (q+2) q ||| varCol (q+2) (q+1)
  else varCol (q+2) i

def quickMove (q f q' f' mask mapping : ℕ) (op : Bool) :=
  let full := 2^(2^(q+2))-1
  safeMap q q' mask mapping &&
    (evalVec (substWire q mask op) full q f ==
     evalVec (fun i => varCol (q+2) (src mapping i)) full q' f')

lemma quick_sound {q f q' f' mask mapping : ℕ} {op : Bool}
    (yes : quickMove q f q' f' mask mapping op=true) : validMove q f q' f' mask mapping op=true := by
  simp only [quickMove,Bool.and_eq_true,beq_iff_eq] at yes
  simp only [validMove,Bool.and_eq_true]
  refine ⟨yes.1,List.all_eq_true.mpr ?_⟩
  intro u hu
  have limit := List.mem_range.mp hu
  let full := 2^(2^(q+2))-1
  have h : full.testBit u=true := by simp [full,Nat.testBit_two_pow_sub_one,limit]
  have b1 (i : ℕ) (hi : i<q) : (substWire q mask op i).testBit u=(substCode q mask op u).testBit i := by
    unfold substCode; rw [code_bit hi]
    cases hm : mask.testBit i <;> cases op <;> simp [substWire,hm,gateBit,varCol_bit _ _ limit]
  have b2 (i : ℕ) (hi : i<q') : (varCol (q+2) (src mapping i)).testBit u=(mapCode q' mapping u).testBit i := by
    unfold mapCode; rw [code_bit hi,varCol_bit _ _ limit]
  have e := congrArg (fun z : ℕ => z.testBit u) yes.2
  change (evalVec _ full q f).testBit u=(evalVec _ full q' f').testBit u at e
  rw [evalVec_bit _ h q (substCode q mask op u) f (code_lt _ _) b1,
    evalVec_bit _ h q' (mapCode q' mapping u) f' (code_lt _ _) b2] at e
  exact beq_iff_eq.mpr e

abbrev Route := ℕ × Bool × ℕ × ℕ
def routeOK {k : ℕ} (q f mask : ℕ) (op : Bool) (ns : List (Node k)) (r : Route) : Bool :=
  r.1 == mask && r.2.1 == op &&
    (ns[r.2.2.1]?).any (fun n => quickMove q f n.arity n.table mask r.2.2.2 op)

def routesOK {k : ℕ} (q f : ℕ) (ns : List (Node k)) (rs : List Route) : Bool :=
  (List.range (2^q)).all (fun mask =>
    mask==0 || decide ((kept q mask).length+2+k<6) ||
    (rs.any (routeOK q f mask false ns) && rs.any (routeOK q f mask true ns)))

lemma certify {q f k : ℕ} {ns : List (Node k)} {rs : List Route}
    (base : baseBad q f) (chk : routesOK q f ns rs=true) : impossible q f (k+1) := by
  classical
  intro gs
  induction gs using List.reverseRecOn with
  | nil => intro _; exact base
  | append_singleton gs g ih =>
    intro hlen env hf hav
    have len : gs.length≤k := by simpa using hlen
    let A := gs.foldl step start
    have av : available (step A g) q env := by simpa [A,List.foldl_append] using hav
    by_cases all : available A q env
    · exact ih (by omega) env hf all
    · have bad : ∃ i<q, env i∉A := by simpa [available] using all
      let mask := code q (fun i => decide (env i∉A))
      have spec (i : ℕ) (hi : i<q) : mask.testBit i=true ↔ env i∉A := by
        change (code q _).testBit i=true ↔ _
        rw [code_bit hi]; simp
      have nonzero : mask≠0 := by
        obtain ⟨i,hi,hh⟩ := bad
        intro zero
        have t := (spec i hi).mpr hh
        simp [zero] at t
      have hm := smallMove hf av spec bad
      have check := List.all_eq_true.mp chk mask (List.mem_range.mpr (code_lt _ _))
      have hkeep : ¬(kept q mask).length+2+k<6 := by omega
      simp only [beq_iff_eq,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,nonzero,hkeep,
        false_or] at check
      have yes : rs.any (routeOK q f mask g.2.2 ns)=true := by cases g.2.2 <;> simp_all
      obtain ⟨r,_,hr⟩ := List.any_eq_true.mp yes
      simp only [routeOK,Bool.and_eq_true,beq_iff_eq] at hr
      obtain ⟨_,hdr⟩ := hr
      cases he : ns[r.2.2.1]? with
      | none => simp [he] at hdr
      | some n =>
        have ok : validMove q f n.arity n.table mask r.2.2.2 g.2.2=true :=
          quick_sound (by simpa [he] using hdr)
        obtain ⟨env',hfit,hs⟩ := pullMove hf av spec bad ok
        exact n.checked gs len env' hfit hs

def subBits (a b : ℕ) := (a &&& b)==a

lemma sub_iff {n a b : ℕ} (ha : a<2^n) :
    subBits a b=true ↔ ∀ i<n, a.testBit i=true → b.testBit i=true := by
  simp only [subBits,beq_iff_eq]
  constructor
  · intro h i _ hi
    have hb := congrArg (fun z : ℕ => z.testBit i) h
    simpa [Nat.testBit_and,hi] using hb
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases yes : a.testBit i=true
    · have lt : i<n := by
        by_contra! bad
        have e := Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right (by decide) bad))
        simp [yes] at e
      simp [yes,h i lt yes]
    · simp [Bool.eq_false_iff.mpr yes]

def monoTable (q f : ℕ) :=
  (List.range (2^q)).all (fun a => !(f.testBit a) ||
    (List.range (2^q)).all (fun b => !(subBits a b) || f.testBit b))

lemma mono_sound {q f a b : ℕ} (ok : monoTable q f=true) (ha : a<2^q) (hb : b<2^q)
    (sub : subBits a b=true) (yes : f.testBit a=true) : f.testBit b=true := by
  have h := List.all_eq_true.mp ok a (List.mem_range.mpr ha)
  simp only [yes,Bool.not_true,Bool.false_or] at h
  simpa [sub] using List.all_eq_true.mp h b (List.mem_range.mpr hb)

def ix (i : ℕ) : Fin 5 := ⟨i%5,Nat.mod_lt _ (by decide)⟩
lemma ix_val (i : Fin 5) : ix i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
def tableRow (axis : Bool) (i : ℕ) :=
  if axis then [27,30,12,24,16][i]?.getD 0 else [1,3,6,15,27][i]?.getD 0
lemma tableRow_spec : ∀ (ax : Bool) (i j : Fin 5),
    (tableRow ax i.val).testBit j.val=goalBit (coord ax i j) := by decide
lemma tableRow_lt : ∀ (ax : Bool) (i : Fin 5), tableRow ax i.val<2^5 := by decide
lemma tableCol_spec : ∀ (ax : Bool) (i j : Fin 5),
    (tableRow (!ax) j.val).testBit i.val=goalBit (coord ax i j) := by decide

abbrev Profile := ℕ × ℕ × ℕ × ℕ × ℕ
def entry (p : Profile) : ℕ → ℕ
  | 0 => p.1
  | 1 => p.2.1
  | 2 => p.2.2.1
  | 3 => p.2.2.2.1
  | _ => p.2.2.2.2
def profileOf (x : Fin 5 → ℕ) : Profile := (x 0,x 1,x 2,x 3,x 4)
lemma getProfile (x : Fin 5 → ℕ) (i : Fin 5) : entry (profileOf x) i.val=x i := by
  fin_cases i <;> rfl

def profileOK (axis : Bool) (P : Profile) :=
  (List.range 5).all (fun i => (List.range 5).all (fun j =>
    !(subBits (entry P i) (entry P j)) || subBits (tableRow axis i) (tableRow axis j)))

def picked (q mask : ℕ) := (List.range q).filter (fun i => mask.testBit i)
def packed (ids : List ℕ) (f : ℕ → Bool) :=
  code ids.length (fun j => f (ids[j]?.getD 0))
def deposit (q : ℕ) (ids : List ℕ) (x : ℕ) :=
  code q (fun j => decide (j∈ids) && x.testBit (ids.idxOf j))

lemma packed_at {j : ℕ} {ids : List ℕ} (mem : j∈ids) (f : ℕ → Bool) :
    (packed ids f).testBit (ids.idxOf j)=f j := by
  have h := List.idxOf_lt_length_of_mem mem
  unfold packed
  rw [code_bit h,List.getElem?_eq_getElem h]
  simp [List.getElem_idxOf]

lemma deposit_at {q x j : ℕ} {ids : List ℕ} (h : j<q) :
    (deposit q ids x).testBit j = (decide (j∈ids) && x.testBit (ids.idxOf j)) := code_bit h _

lemma classify {q : ℕ} (hq : q≤7) {env : ℕ → Mat} (ha : available start q env) :
    ∃ (ax : Bool) (mask : ℕ), mask<2^q ∧ (picked q mask).length≤3 ∧
      ∀ j<q, if mask.testBit j then pureOn ax (env j) else pureOn (!ax) (env j) := by
  classical
  let a := code q (fun i => decide (pureOn false (env i)))
  let b := code q (fun i => decide (¬pureOn false (env i)))
  have ea (i : ℕ) (hi : i<q) : a.testBit i=decide (pureOn false (env i)) := code_bit hi _
  have eb (i : ℕ) (hi : i<q) : b.testBit i=decide (¬pureOn false (env i)) := code_bit hi _
  by_cases h : (picked q a).length≤3
  · refine ⟨false,a,code_lt _ _,h,?_⟩
    intro i hi; rw [ea i hi]
    by_cases p : pureOn false (env i)
    · simpa [p] using p
    · simpa [p] using (pure_cover (ha i hi)).resolve_left p
  · have sum : (picked q a).length+(picked q b).length=q := by
      have pa : picked q a = (List.range q).filter (fun i => decide (pureOn false (env i))) := by
        apply List.filter_congr; intro i hi; exact ea i (List.mem_range.mp hi)
      have pb : picked q b = (List.range q).filter (fun i => !(decide (pureOn false (env i)))) := by
        apply List.filter_congr; intro i hi; simp [eb i (List.mem_range.mp hi)]
      rw [pa,pb]
      have aux (l : List ℕ) : (l.filter (fun i => decide (pureOn false (env i)))).length+
          (l.filter (fun i => !(decide (pureOn false (env i))))).length=l.length := by
        induction l with
        | nil => rfl
        | cons a l ih => by_cases p : pureOn false (env a) <;> simp [p] <;> omega
      simpa using aux (List.range q)
    refine ⟨true,b,code_lt _ _,by omega,?_⟩
    intro i hi; rw [eb i hi]
    by_cases p : pureOn false (env i)
    · simpa [p] using p
    · simpa [p] using (pure_cover (ha i hi)).resolve_left p

def slice (q f : ℕ) (low high : List ℕ) (a : ℕ) :=
  let u := deposit q low a
  code (2^high.length) (fun h => f.testBit (u ||| deposit q high h))

lemma project {q f mask : ℕ} {env : ℕ → Mat} {ax : Bool} (hf : fits q f env)
    (side : ∀ j<q, if mask.testBit j then pureOn ax (env j) else pureOn (!ax) (env j))
    (i j : Fin 5) :
    let lo := picked q mask
    let hi := kept q mask
    let a := packed lo (fun k => bit (env k) (coord ax i 0))
    let b := packed hi (fun k => bit (env k) (coord ax 0 j))
    (slice q f lo hi a).testBit b = goalBit (coord ax i j) := by
  classical
  intro lo hi a b
  have hb : b<2^hi.length := code_lt _ _
  unfold slice
  rw [code_bit hb,← hf (coord ax i j)]
  apply congrArg (fun z => f.testBit z)
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_or]
  by_cases lt : k<q
  · rw [deposit_at lt,deposit_at lt]
    change (_ || _) = (code q _).testBit k
    rw [code_bit lt]
    have s := side k lt
    by_cases m : mask.testBit k=true
    · have kl : k∈lo := List.mem_filter.mpr ⟨List.mem_range.mpr lt,m⟩
      have kn : k∉hi := by simp [hi,kept,m]
      rw [if_pos m] at s
      simp only [kl,kn,decide_true,decide_false,Bool.true_and,Bool.false_and,Bool.or_false]
      exact (packed_at kl _).trans (along s i 0 j)
    · have kn : k∉lo := by simp [lo,picked,m]
      have kh : k∈hi := List.mem_filter.mpr ⟨List.mem_range.mpr lt,by simp [m]⟩
      rw [if_neg m] at s
      simp only [kh,kn,decide_true,decide_false,Bool.true_and,Bool.false_and,Bool.false_or]
      exact (packed_at kh _).trans (across s 0 j i)
  · have hpow : 2^q ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    have one := Nat.testBit_lt_two_pow ((code_lt q _).trans_le hpow) (x := deposit q lo a)
    have two := Nat.testBit_lt_two_pow ((code_lt q _).trans_le hpow) (x := deposit q hi b)
    have three := Nat.testBit_lt_two_pow ((code_lt q _).trans_le hpow) (x := encodeEnv q env (coord ax i j))
    simp [one,two,three]

lemma validProfile {q f mask : ℕ} {env : ℕ → Mat} {ax : Bool} (hf : fits q f env)
    (mon : monoTable q f=true)
    (side : ∀ j<q, if mask.testBit j then pureOn ax (env j) else pureOn (!ax) (env j)) :
    let lo := picked q mask
    let P := profileOf (fun i => packed lo (fun k => bit (env k) (coord ax i 0)))
    profileOK ax P=true := by
  classical
  intro lo P
  apply List.all_eq_true.mpr
  intro i ii
  apply List.all_eq_true.mpr
  intro t tt
  let a : Fin 5 := ⟨i,List.mem_range.mp ii⟩
  let b : Fin 5 := ⟨t,List.mem_range.mp tt⟩
  by_cases cmp : subBits (entry P i) (entry P t)=true
  · simp only [cmp,Bool.not_true,Bool.false_or]
    apply (sub_iff (tableRow_lt ax a)).mpr
    intro j hj on
    let col : Fin 5 := ⟨j,hj⟩
    rw [show (tableRow ax i).testBit j=goalBit (coord ax a col) from tableRow_spec ax a col,← hf] at on
    rw [show (tableRow ax t).testBit j=goalBit (coord ax b col) from tableRow_spec ax b col,← hf]
    apply mono_sound mon (code_lt q _) (code_lt q _) _ on
    apply (sub_iff (code_lt q _)).mpr
    intro k hk yes
    change (code q _).testBit k=true at yes ⊢
    rw [code_bit hk] at yes ⊢
    have s := side k hk
    by_cases take : mask.testBit k=true
    · rw [if_pos take] at s
      have kl : k∈lo := List.mem_filter.mpr ⟨List.mem_range.mpr hk,take⟩
      change subBits (entry (profileOf _) a.val) (entry (profileOf _) b.val)=true at cmp
      rw [getProfile,getProfile] at cmp
      have hs := (sub_iff (a := packed lo (fun k => bit (env k) (coord ax a 0))) (code_lt lo.length _)).mp cmp
        (lo.idxOf k) (List.idxOf_lt_length_of_mem kl)
      rw [packed_at kl,packed_at kl] at hs
      rw [along s b col 0]
      apply hs
      simpa only [along s a col 0] using yes
    · rw [if_neg take] at s
      simpa only [across s a col b] using yes
  · simp [Bool.eq_false_iff.mpr cmp]

def profiles : Bool → List Profile
  | false => [(1,2,4,5,3),(1,2,4,6,3),(1,4,2,3,5),(1,4,2,6,5),(2,1,4,5,3),(2,1,4,6,3),
              (2,4,1,3,6),(2,4,1,5,6),(4,1,2,3,5),(4,1,2,6,5),(4,2,1,3,6),(4,2,1,5,6)]
  | true => [(3,5,4,1,2),(3,5,4,2,1),(3,6,4,1,2),(3,6,4,2,1),(5,3,2,1,4),(5,3,2,4,1),
             (5,6,2,1,4),(5,6,2,4,1),(6,3,1,2,4),(6,3,1,4,2),(6,5,1,2,4),(6,5,1,4,2)]

def filterRow (full row : ℕ) (want : Bool) := if want then row else full ^^^ row
def screen (S : List ℕ) (P : Profile) (full col : ℕ) :=
  let keep (i : ℕ) := filterRow full (S[entry P i]?.getD 0) (col.testBit i)
  keep 0 &&& keep 1 &&& keep 2 &&& keep 3 &&& keep 4

lemma screen_pos {S : List ℕ} {P : Profile} {full col b : ℕ} (hf : full.testBit b=true)
    (bits : ∀ i : Fin 5, (S[entry P i.val]?.getD 0).testBit b=col.testBit i.val) :
    screen S P full col ≠ 0 := by
  have on (i : Fin 5) : (filterRow full (S[entry P i.val]?.getD 0) (col.testBit i.val)).testBit b=true := by
    cases h : col.testBit i.val <;> simp [filterRow,hf,bits i,h]
  intro zero
  have eq := congrArg (fun v : ℕ => v.testBit b) zero
  change (screen S P full col).testBit b = (0:ℕ).testBit b at eq
  simp only [screen,Nat.testBit_and] at eq
  have h0 := on 0; have h1 := on 1; have h2 := on 2; have h3 := on 3; have h4 := on 4
  simp only [Fin.val_zero,Fin.val_one,Fin.reduceFinMk] at h0 h1 h2 h3 h4
  simp_all

def bounded (P : Profile) (n : ℕ) := (List.range 5).all (fun i => decide (entry P i<2^n))
def worksP (S : List ℕ) (full n : ℕ) (ax : Bool) (P : Profile) :=
  bounded P n && (List.range 5).all (fun j => screen S P full (tableRow (!ax) j) != 0)
abbrev allProfiles := ∀ (ax : Bool) (a b c d e : Fin 8),
  profileOK ax (a.val,b.val,c.val,d.val,e.val)=true → (a.val,b.val,c.val,d.val,e.val) ∈ profiles ax

def pref (P : Profile) (k : ℕ) := (List.range k).map (entry P)
def prefixOK (ax : Bool) (l : List ℕ) :=
  (List.range l.length).all (fun i => (List.range l.length).all (fun j =>
    !(subBits (l[i]?.getD 0) (l[j]?.getD 0)) || subBits (tableRow ax i) (tableRow ax j)))
def prefixes (ax : Bool) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k+1 => (prefixes ax k).flatMap (fun l => ((List.range 8).map (fun a => l++[a])).filter (prefixOK ax))

lemma admissible_prefix {ax : Bool} {P : Profile} (ok : profileOK ax P=true)
    (size : ∀ i<5, entry P i<8) {k : ℕ} (hk : k≤5) : pref P k ∈ prefixes ax k := by
  induction k with
  | zero => simp [pref,prefixes]
  | succ k ih =>
    have prev := ih (by omega)
    have eq : pref P (k+1) = pref P k ++ [entry P k] := by simp [pref,List.range_succ]
    apply List.mem_flatMap.mpr
    refine ⟨_,prev,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,List.mem_range.mpr (size k (by omega)),eq.symm⟩,?_⟩⟩
    apply List.all_eq_true.mpr
    intro i hi
    apply List.all_eq_true.mpr
    intro j hj
    have hi' : i<k+1 := by simpa [pref] using List.mem_range.mp hi
    have hj' : j<k+1 := by simpa [pref] using List.mem_range.mp hj
    have h := List.all_eq_true.mp (List.all_eq_true.mp ok i (List.mem_range.mpr (by omega)))
      j (List.mem_range.mpr (by omega))
    simpa [pref,hi',hj'] using h

def tupleOf (l : List ℕ) : Profile :=
  (l[0]?.getD 0,l[1]?.getD 0,l[2]?.getD 0,l[3]?.getD 0,l[4]?.getD 0)
set_option maxRecDepth 10000 in
lemma prefixes_checked : ∀ ax : Bool,
    (prefixes ax 5).all (fun l => decide (tupleOf l ∈ profiles ax))=true := by decide +kernel

lemma profilesCover : allProfiles := by
  intro ax a b c d e ok
  let P : Profile := (a.val,b.val,c.val,d.val,e.val)
  have sm (i : ℕ) (hi : i<5) : entry P i<8 := by interval_cases i <;> simp [entry,P]
  have mem := admissible_prefix ok sm (k := 5) (by decide)
  exact of_decide_eq_true (List.all_eq_true.mp (prefixes_checked ax) (pref P 5) mem)


lemma sum_or {a b : ℕ} (h : a &&& b = 0) : a+b = a ||| b := by
  induction b using Nat.div2Induction generalizing a with
  | ind b ih =>
    obtain (rfl|pos) := Nat.eq_zero_or_pos b
    · simp
    · have halves : (a/2) &&& (b/2) = 0 := by rw [← Nat.and_div_two,h]
      have digits : (a%2) &&& (b%2) = 0 := by
        change (a%2^1) &&& (b%2^1)=0
        rw [← Nat.and_mod_two_pow,h]
      have low : a%2 + b%2 = a%2 ||| b%2 := by
        rcases Nat.mod_two_eq_zero_or_one a with ha|ha <;>
          rcases Nat.mod_two_eq_zero_or_one b with hb|hb <;> simp_all
      have ha := Nat.mod_add_div a 2
      have hb := Nat.mod_add_div b 2
      have hor := Nat.mod_add_div (a ||| b) 2
      rw [Nat.or_mod_two,Nat.or_div_two,← low,← ih pos halves] at hor
      omega

lemma deposit_disjoint (q mask x y : ℕ) :
    deposit q (picked q mask) x &&& deposit q (kept q mask) y = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i<q
  · rw [deposit_at hi,deposit_at hi]
    cases h : mask.testBit i <;> simp [kept,picked,h]
  · have hpow : 2^q ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    have h := Nat.testBit_lt_two_pow ((code_lt q _).trans_le hpow) (x := deposit q (picked q mask) x)
    simp [h]

def stripe (q mask : ℕ) (want : Bool) :=
  let full := 2^(2^q)-1
  (List.range q).foldr (fun i v => if mask.testBit i then
    v &&& (if want then varCol q i else full ^^^ varCol q i) else v) full

lemma stripe_on {q mask b : ℕ} {want : Bool} (hb : b<2^q)
    (bits : ∀ i<q, mask.testBit i=true → b.testBit i=want) : (stripe q mask want).testBit b=true := by
  let full := 2^(2^q)-1
  have whole : full.testBit b=true := by simp [full,hb]
  have foldOn (l : List ℕ) (valid : ∀ i∈l, i<q) :
      (l.foldr (fun i v => if mask.testBit i then
        v &&& (if want then varCol q i else full ^^^ varCol q i) else v) full).testBit b=true := by
    induction l with
    | nil => exact whole
    | cons i l ih =>
      have tail := ih (fun t ht => valid t (by simp [ht]))
      have lt := valid i (by simp)
      cases eq : mask.testBit i with
      | false => simpa [List.foldr,eq] using tail
      | true =>
        have e := bits i lt eq
        cases want <;> simp [List.foldr,eq,Nat.testBit_and,whole,varCol_bit _ _ hb,e] <;> exact tail
  exact foldOn _ (fun _ hi => List.mem_range.mp hi)

def slots (q mask : ℕ) := stripe q mask false
def sparseRows (q f mask : ℕ) := (List.range 8).map (fun a =>
  (f >>> deposit q (picked q mask) a) &&& slots q mask)

lemma slots_on (q mask y : ℕ) :
    (slots q mask).testBit (deposit q (kept q mask) y)=true := by
  have ht : deposit q (kept q mask) y<2^q := code_lt q _
  apply stripe_on ht
  intro i hi hm
  simp [deposit_at hi,kept,hm]

lemma sparse_project {q f mask x y : ℕ} (hx : x<8) (hy : y<2^(kept q mask).length) :
    ((sparseRows q f mask)[x]?.getD 0).testBit (deposit q (kept q mask) y) =
      (slice q f (picked q mask) (kept q mask) x).testBit y := by
  unfold slice
  rw [code_bit hy]
  simp [sparseRows,hx,Nat.testBit_and,slots_on,Nat.testBit_shiftRight,sum_or (deposit_disjoint q mask x y)]

def sparseMask (q f mask : ℕ) :=
  let n := (picked q mask).length
  if n=3 then
    let S := sparseRows q f mask
    let full := slots q mask
    (profiles false).all (fun p => !(worksP S full n false p)) &&
      (profiles true).all (fun p => !(worksP S full n true p))
  else true

lemma profiles_wide : ∀ ax : Bool, (profiles ax).all (fun p => !(bounded p 2))=true := by decide

lemma bounds_three {P : Profile} {n : ℕ} {ax : Bool} (mem : P∈profiles ax)
    (sz : n≤3) (ok : bounded P n=true) : n=3 := by
  by_contra hn
  have le : 2^n≤2^2 := Nat.pow_le_pow_right (by decide) (by omega)
  have bad := List.all_eq_true.mp (profiles_wide ax) P mem
  have good : bounded P 2=true := by
    apply List.all_eq_true.mpr
    intro i hi
    exact decide_eq_true ((of_decide_eq_true (List.all_eq_true.mp ok i hi)).trans_le le)
  simp [good] at bad

def cones (q f : ℕ) := (List.range (2^q)).all (fun a => !(f.testBit a) || subBits (stripe q a true) f)

lemma cones_sound {q f : ℕ} (h : cones q f=true) : monoTable q f=true := by
  apply List.all_eq_true.mpr
  intro a ha
  cases yes : f.testBit a with
  | false => simp [yes]
  | true =>
    simp only [yes,Bool.not_true,Bool.false_or]
    have cover := List.all_eq_true.mp h a ha
    simp only [yes,Bool.not_true,Bool.false_or,subBits,beq_iff_eq] at cover
    apply List.all_eq_true.mpr
    intro b hb
    cases ab : subBits a b with
    | false => simp [ab]
    | true =>
      have on := stripe_on (List.mem_range.mp hb) ((sub_iff (List.mem_range.mp ha)).mp ab)
      have eq := congrArg (fun z : ℕ => z.testBit b) cover
      simpa [ab,Nat.testBit_and,on] using eq

def sparseEnd (q f : ℕ) := cones q f && (List.range (2^q)).all (sparseMask q f)

lemma sparseTerminal {q f : ℕ} (hq : q≤7) (ok : sparseEnd q f=true) : baseBad q f := by
  classical
  intro env fit hav
  simp only [sparseEnd,Bool.and_eq_true] at ok
  obtain ⟨ax,mask,hm,small,side⟩ := classify hq hav
  let lo := picked q mask
  let hi := kept q mask
  let vals (i : Fin 5) := packed lo (fun k => bit (env k) (coord ax i 0))
  let P := profileOf vals
  have hP : profileOK ax P=true := validProfile fit (cones_sound ok.1) side
  have bound (i : Fin 5) : vals i<2^lo.length := code_lt _ _
  have tiny (i : Fin 5) : vals i<8 := (bound i).trans_le (Nat.pow_le_pow_right (by decide) small)
  have mem : P∈profiles ax := profilesCover ax ⟨_,tiny 0⟩ ⟨_,tiny 1⟩ ⟨_,tiny 2⟩ ⟨_,tiny 3⟩ ⟨_,tiny 4⟩ hP
  have boundedP : bounded P lo.length=true := by
    apply List.all_eq_true.mpr
    intro i h
    let row : Fin 5 := ⟨i,List.mem_range.mp h⟩
    apply decide_eq_true
    change entry (profileOf vals) row.val<_
    rw [getProfile]; exact bound row
  have size := bounds_three mem small boundedP
  let S := sparseRows q f mask
  let full := slots q mask
  have checks := List.all_eq_true.mp ok.2 mask (List.mem_range.mpr hm)
  have nope : worksP S full lo.length ax P=false := by
    simp only [sparseMask,if_pos size,Bool.and_eq_true] at checks
    cases ax with
    | false => simpa [S,full,lo] using List.all_eq_true.mp checks.1 P mem
    | true => simpa [S,full,lo] using List.all_eq_true.mp checks.2 P mem
  have yep : worksP S full lo.length ax P=true := by
    simp only [worksP,Bool.and_eq_true]
    refine ⟨boundedP,List.all_eq_true.mpr ?_⟩
    intro j hj
    let col : Fin 5 := ⟨j,List.mem_range.mp hj⟩
    let b := packed hi (fun k => bit (env k) (coord ax 0 col))
    have bh : b<2^hi.length := code_lt _ _
    apply bne_iff_ne.mpr
    apply screen_pos (slots_on q mask b)
    intro i
    change ((sparseRows q f mask)[entry (profileOf vals) i.val]?.getD 0).testBit
      (deposit q (kept q mask) b) = (tableRow (!ax) col.val).testBit i.val
    rw [getProfile,sparse_project (tiny i) bh,tableCol_spec]
    exact project fit side i col
  simp_all

set_option maxRecDepth 10000 in
theorem base0 : baseBad 7 (18446744073709551615*2^64+18446744073709551614) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_0 : Node 0 := ⟨7,(18446744073709551615*2^64+18446744073709551614),noGates base0⟩

set_option maxRecDepth 10000 in
theorem base1 : baseBad 7 (18446744073709551615*2^64+18446744073709551608) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_1 : Node 0 := ⟨7,(18446744073709551615*2^64+18446744073709551608),noGates base1⟩

set_option maxRecDepth 10000 in
theorem base2 : baseBad 6 18446744073709551614 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_2 : Node 0 := ⟨6,18446744073709551614,noGates base2⟩

set_option maxRecDepth 10000 in
theorem base3 : baseBad 6 18446744073709551608 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_3 : Node 0 := ⟨6,18446744073709551608,noGates base3⟩

set_option maxRecDepth 10000 in
theorem base4 : baseBad 7 (18446744073709551615*2^64+18446744073709551584) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_4 : Node 0 := ⟨7,(18446744073709551615*2^64+18446744073709551584),noGates base4⟩

set_option maxRecDepth 10000 in
theorem base5 : baseBad 7 (18446744073709551615*2^64+18446744073709551488) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_5 : Node 0 := ⟨7,(18446744073709551615*2^64+18446744073709551488),noGates base5⟩

set_option maxRecDepth 10000 in
theorem base6 : baseBad 7 (18446744073709551615*2^64+18446744073709546176) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_6 : Node 0 := ⟨7,(18446744073709551615*2^64+18446744073709546176),noGates base6⟩

set_option maxRecDepth 10000 in
theorem base7 : baseBad 6 18446744073709551612 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_7 : Node 0 := ⟨6,18446744073709551612,noGates base7⟩

set_option maxRecDepth 10000 in
theorem base8 : baseBad 6 18446744073709551552 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_8 : Node 0 := ⟨6,18446744073709551552,noGates base8⟩

set_option maxRecDepth 10000 in
theorem base9 : baseBad 6 18446744073709546176 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_9 : Node 0 := ⟨6,18446744073709546176,noGates base9⟩

set_option maxRecDepth 10000 in
theorem base10 : baseBad 6 18446744073709551584 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_10 : Node 0 := ⟨6,18446744073709551584,noGates base10⟩

set_option maxRecDepth 10000 in
theorem base11 : baseBad 6 18446744073709551488 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_11 : Node 0 := ⟨6,18446744073709551488,noGates base11⟩

set_option maxRecDepth 10000 in
theorem base12 : baseBad 7 (18446744073709551615*2^64+18446744073709551104) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_12 : Node 0 := ⟨7,(18446744073709551615*2^64+18446744073709551104),noGates base12⟩

set_option maxRecDepth 10000 in
theorem base13 : baseBad 7 (18446744073709551615*2^64+18446744073709549568) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_13 : Node 0 := ⟨7,(18446744073709551615*2^64+18446744073709549568),noGates base13⟩

set_option maxRecDepth 10000 in
theorem base14 : baseBad 7 (18446744073709551615*2^64+18446744073709547232) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_14 : Node 0 := ⟨7,(18446744073709551615*2^64+18446744073709547232),noGates base14⟩

set_option maxRecDepth 10000 in
theorem base15 : baseBad 7 (18446744073709551615*2^64+18446744073709543424) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_15 : Node 0 := ⟨7,(18446744073709551615*2^64+18446744073709543424),noGates base15⟩

set_option maxRecDepth 10000 in
theorem base16 : baseBad 7 (18446744073709551615*2^64+18446744073691656192) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_16 : Node 0 := ⟨7,(18446744073709551615*2^64+18446744073691656192),noGates base16⟩

set_option maxRecDepth 10000 in
theorem base17 : baseBad 6 18446744073709551600 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_17 : Node 0 := ⟨6,18446744073709551600,noGates base17⟩

set_option maxRecDepth 10000 in
theorem base18 : baseBad 6 18446744073709547520 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_18 : Node 0 := ⟨6,18446744073709547520,noGates base18⟩

set_option maxRecDepth 10000 in
theorem base19 : baseBad 6 18446744073691656192 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_19 : Node 0 := ⟨6,18446744073691656192,noGates base19⟩

set_option maxRecDepth 10000 in
theorem base20 : baseBad 7 (18446744073709551615*2^64+18446744073709518848) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_20 : Node 0 := ⟨7,(18446744073709551615*2^64+18446744073709518848),noGates base20⟩

set_option maxRecDepth 10000 in
theorem base21 : baseBad 7 (18446744073709551615*2^64+18446744073701195904) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_21 : Node 0 := ⟨7,(18446744073709551615*2^64+18446744073701195904),noGates base21⟩

set_option maxRecDepth 10000 in
theorem base22 : baseBad 6 18446744073701195904 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_22 : Node 0 := ⟨6,18446744073701195904,noGates base22⟩

set_option maxRecDepth 10000 in
theorem base23 : baseBad 7 (18446744073709551615*2^64+18369895542383505408) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_23 : Node 0 := ⟨7,(18446744073709551615*2^64+18369895542383505408),noGates base23⟩

set_option maxRecDepth 10000 in
theorem base24 : baseBad 6 18446744073709547232 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_24 : Node 0 := ⟨6,18446744073709547232,noGates base24⟩

set_option maxRecDepth 10000 in
theorem base25 : baseBad 6 18446744073709543424 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_25 : Node 0 := ⟨6,18446744073709543424,noGates base25⟩

set_option maxRecDepth 10000 in
theorem base26 : baseBad 6 18446744073655873536 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_26 : Node 0 := ⟨6,18446744073655873536,noGates base26⟩

set_option maxRecDepth 10000 in
theorem base27 : baseBad 6 18369895542383505408 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_27 : Node 0 := ⟨6,18369895542383505408,noGates base27⟩

set_option maxRecDepth 10000 in
theorem base28 : baseBad 6 18446744073709550592 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_28 : Node 0 := ⟨6,18446744073709550592,noGates base28⟩

set_option maxRecDepth 10000 in
theorem base29 : baseBad 6 18446744073709535232 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_29 : Node 0 := ⟨6,18446744073709535232,noGates base29⟩

set_option maxRecDepth 10000 in
theorem base30 : baseBad 6 18446744073709551104 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_30 : Node 0 := ⟨6,18446744073709551104,noGates base30⟩

set_option maxRecDepth 10000 in
theorem base31 : baseBad 6 18446744073709549568 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_31 : Node 0 := ⟨6,18446744073709549568,noGates base31⟩

set_option maxRecDepth 10000 in
theorem base32 : baseBad 6 18446744073709518848 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_32 : Node 0 := ⟨6,18446744073709518848,noGates base32⟩

set_option maxRecDepth 10000 in
theorem base33 : baseBad 7 (18446744073709551615*2^64+18446744073709420544) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_33 : Node 0 := ⟨7,(18446744073709551615*2^64+18446744073709420544),noGates base33⟩

set_option maxRecDepth 10000 in
theorem base34 : baseBad 7 (18446744073709551615*2^64+18446744073709027328) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_34 : Node 0 := ⟨7,(18446744073709551615*2^64+18446744073709027328),noGates base34⟩

set_option maxRecDepth 10000 in
theorem base35 : baseBad 7 (18446744073709551615*2^64+18446744073692708352) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_35 : Node 0 := ⟨7,(18446744073709551615*2^64+18446744073692708352),noGates base35⟩

set_option maxRecDepth 10000 in
theorem base36 : baseBad 7 (18446744073709551615*2^64+18446744073675997184) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_36 : Node 0 := ⟨7,(18446744073709551615*2^64+18446744073675997184),noGates base36⟩

set_option maxRecDepth 10000 in
theorem base37 : baseBad 7 (18446744073709551615*2^64+18446461494909468672) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_37 : Node 0 := ⟨7,(18446744073709551615*2^64+18446461494909468672),noGates base37⟩

set_option maxRecDepth 10000 in
theorem base38 : baseBad 6 18446744073709551360 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_38 : Node 0 := ⟨6,18446744073709551360,noGates base38⟩

set_option maxRecDepth 10000 in
theorem base39 : baseBad 6 18446744073692774400 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_39 : Node 0 := ⟨6,18446744073692774400,noGates base39⟩

set_option maxRecDepth 10000 in
theorem base40 : baseBad 6 18446461494909468672 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_40 : Node 0 := ⟨6,18446461494909468672,noGates base40⟩

set_option maxRecDepth 10000 in
theorem base41 : baseBad 7 (18446744073709551615*2^64+18446744073707454464) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_41 : Node 0 := ⟨7,(18446744073709551615*2^64+18446744073707454464),noGates base41⟩

set_option maxRecDepth 10000 in
theorem base42 : baseBad 7 (18446744073709551615*2^64+18446744073701163008) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_42 : Node 0 := ⟨7,(18446744073709551615*2^64+18446744073701163008),noGates base42⟩

set_option maxRecDepth 10000 in
theorem base43 : baseBad 7 (18446744073709551615*2^64+18446744073353035776) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_43 : Node 0 := ⟨7,(18446744073709551615*2^64+18446744073353035776),noGates base43⟩

set_option maxRecDepth 10000 in
theorem base44 : baseBad 7 (18446744073709551615*2^64+18446744073708537984) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_44 : Node 0 := ⟨7,(18446744073709551615*2^64+18446744073708537984),noGates base44⟩

set_option maxRecDepth 10000 in
theorem base45 : baseBad 7 (18446744073709551615*2^64+18446744073575333888) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_45 : Node 0 := ⟨7,(18446744073709551615*2^64+18446744073575333888),noGates base45⟩

set_option maxRecDepth 10000 in
theorem base46 : baseBad 7 (18446744073709551615*2^64+18444766022209634304) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_46 : Node 0 := ⟨7,(18446744073709551615*2^64+18444766022209634304),noGates base46⟩

set_option maxRecDepth 10000 in
theorem base47 : baseBad 6 18444766022209634304 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_47 : Node 0 := ⟨6,18444766022209634304,noGates base47⟩

set_option maxRecDepth 10000 in
theorem base48 : baseBad 7 (18446744073709551615*2^64+18444773718807316616) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_48 : Node 0 := ⟨7,(18446744073709551615*2^64+18444773718807316616),noGates base48⟩

set_option maxRecDepth 10000 in
theorem base49 : baseBad 6 18444773718807316616 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_49 : Node 0 := ⟨6,18444773718807316616,noGates base49⟩

set_option maxRecDepth 10000 in
theorem base50 : baseBad 7 (18446744073709551615*2^64+18446744073422241792) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_50 : Node 0 := ⟨7,(18446744073709551615*2^64+18446744073422241792),noGates base50⟩

set_option maxRecDepth 10000 in
theorem base51 : baseBad 7 (18446744073709551615*2^64+18446744073172680704) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_51 : Node 0 := ⟨7,(18446744073709551615*2^64+18446744073172680704),noGates base51⟩

set_option maxRecDepth 10000 in
theorem base52 : baseBad 7 (18446744073709551615*2^64+18446708893095616512) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_52 : Node 0 := ⟨7,(18446744073709551615*2^64+18446708893095616512),noGates base52⟩

set_option maxRecDepth 10000 in
theorem base53 : baseBad 6 18446708893095616512 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_53 : Node 0 := ⟨6,18446708893095616512,noGates base53⟩

set_option maxRecDepth 10000 in
theorem base54 : baseBad 7 (18446744073709551615*2^64+18446443834019676160) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_54 : Node 0 := ⟨7,(18446744073709551615*2^64+18446443834019676160),noGates base54⟩

set_option maxRecDepth 10000 in
theorem base55 : baseBad 7 (18446744073709551615*2^64+18446743526109642880) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_55 : Node 0 := ⟨7,(18446744073709551615*2^64+18446743526109642880),noGates base55⟩

set_option maxRecDepth 10000 in
theorem base56 : baseBad 7 (18446461494925127406*2^64+18442505391943188480) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_56 : Node 0 := ⟨7,(18446461494925127406*2^64+18442505391943188480),noGates base56⟩

set_option maxRecDepth 10000 in
theorem base57 : baseBad 6 18446744073692707840 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_57 : Node 0 := ⟨6,18446744073692707840,noGates base57⟩

set_option maxRecDepth 10000 in
theorem base58 : baseBad 6 18446744073705390208 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_58 : Node 0 := ⟨6,18446744073705390208,noGates base58⟩

set_option maxRecDepth 10000 in
theorem base59 : baseBad 6 18446744073692708352 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_59 : Node 0 := ⟨6,18446744073692708352,noGates base59⟩

set_option maxRecDepth 10000 in
theorem base60 : baseBad 6 18446744073675997184 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_60 : Node 0 := ⟨6,18446744073675997184,noGates base60⟩

set_option maxRecDepth 10000 in
theorem base61 : baseBad 6 18445896337342857216 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_61 : Node 0 := ⟨6,18445896337342857216,noGates base61⟩

set_option maxRecDepth 10000 in
theorem base62 : baseBad 6 18442505391943188480 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_62 : Node 0 := ⟨6,18442505391943188480,noGates base62⟩

set_option maxRecDepth 10000 in
theorem base63 : baseBad 6 18446744073708503040 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_63 : Node 0 := ⟨6,18446744073708503040,noGates base63⟩

set_option maxRecDepth 10000 in
theorem base64 : baseBad 6 18446744073441116160 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_64 : Node 0 := ⟨6,18446744073441116160,noGates base64⟩

set_option maxRecDepth 10000 in
theorem base65 : baseBad 6 18446443834019676160 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_65 : Node 0 := ⟨6,18446443834019676160,noGates base65⟩

set_option maxRecDepth 10000 in
theorem base66 : baseBad 6 18446743526109642880 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_66 : Node 0 := ⟨6,18446743526109642880,noGates base66⟩

set_option maxRecDepth 10000 in
theorem base67 : baseBad 7 (18446744073709551615*2^64+18446744071562067968) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_67 : Node 0 := ⟨7,(18446744073709551615*2^64+18446744071562067968),noGates base67⟩

set_option maxRecDepth 10000 in
theorem base68 : baseBad 7 (18446744073709551615*2^64+18446603338368712704) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_68 : Node 0 := ⟨7,(18446744073709551615*2^64+18446603338368712704),noGates base68⟩

set_option maxRecDepth 10000 in
theorem base69 : baseBad 6 18446603338368712704 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_69 : Node 0 := ⟨6,18446603338368712704,noGates base69⟩

set_option maxRecDepth 10000 in
theorem base70 : baseBad 7 (18446744073709551615*2^64+16909538860369756160) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_70 : Node 0 := ⟨7,(18446744073709551615*2^64+16909538860369756160),noGates base70⟩

set_option maxRecDepth 10000 in
theorem base71 : baseBad 7 (18446743528240381824*2^64+18446603888132915328) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_71 : Node 0 := ⟨7,(18446743528240381824*2^64+18446603888132915328),noGates base71⟩

set_option maxRecDepth 10000 in
theorem base72 : baseBad 6 18446744073708537984 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_72 : Node 0 := ⟨6,18446744073708537984,noGates base72⟩

set_option maxRecDepth 10000 in
theorem base73 : baseBad 6 18446744073575333888 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_73 : Node 0 := ⟨6,18446744073575333888,noGates base73⟩

set_option maxRecDepth 10000 in
theorem base74 : baseBad 6 18446673708186648576 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_74 : Node 0 := ⟨6,18446673708186648576,noGates base74⟩

set_option maxRecDepth 10000 in
theorem base75 : baseBad 6 16909538860369756160 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_75 : Node 0 := ⟨6,16909538860369756160,noGates base75⟩

set_option maxRecDepth 10000 in
theorem base76 : baseBad 6 18446744073422241792 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_76 : Node 0 := ⟨6,18446744073422241792,noGates base76⟩

set_option maxRecDepth 10000 in
theorem base77 : baseBad 6 18446744073172680704 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_77 : Node 0 := ⟨6,18446744073172680704,noGates base77⟩

set_option maxRecDepth 10000 in
theorem base78 : baseBad 6 18446744073709289472 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_78 : Node 0 := ⟨6,18446744073709289472,noGates base78⟩

set_option maxRecDepth 10000 in
theorem base79 : baseBad 6 18446744073705357312 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_79 : Node 0 := ⟨6,18446744073705357312,noGates base79⟩

set_option maxRecDepth 10000 in
theorem base80 : baseBad 6 18446744073659022336 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_80 : Node 0 := ⟨6,18446744073659022336,noGates base80⟩

set_option maxRecDepth 10000 in
theorem base81 : baseBad 6 18446744073642442752 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_81 : Node 0 := ⟨6,18446744073642442752,noGates base81⟩

set_option maxRecDepth 10000 in
theorem base82 : baseBad 6 18446744072635809792 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_82 : Node 0 := ⟨6,18446744072635809792,noGates base82⟩

set_option maxRecDepth 10000 in
theorem base83 : baseBad 6 18446744073709420544 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_83 : Node 0 := ⟨6,18446744073709420544,noGates base83⟩

set_option maxRecDepth 10000 in
theorem base84 : baseBad 6 18446744073709027328 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_84 : Node 0 := ⟨6,18446744073709027328,noGates base84⟩

set_option maxRecDepth 10000 in
theorem base85 : baseBad 6 18446744073707454464 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_85 : Node 0 := ⟨6,18446744073707454464,noGates base85⟩

set_option maxRecDepth 10000 in
theorem base86 : baseBad 6 18446744073701163008 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_86 : Node 0 := ⟨6,18446744073701163008,noGates base86⟩

set_option maxRecDepth 10000 in
theorem base87 : baseBad 6 18446744073353035776 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_87 : Node 0 := ⟨6,18446744073353035776,noGates base87⟩

set_option maxRecDepth 10000 in
theorem base88 : baseBad 6 18446744071562067968 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_88 : Node 0 := ⟨6,18446744071562067968,noGates base88⟩

set_option maxRecDepth 10000 in
theorem base89 : baseBad 7 (18446744073709551615*2^64+18446744065119617024) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_89 : Node 0 := ⟨7,(18446744073709551615*2^64+18446744065119617024),noGates base89⟩

set_option maxRecDepth 10000 in
theorem base90 : baseBad 7 (18446744073709551615*2^64+18446744039349813248) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_90 : Node 0 := ⟨7,(18446744073709551615*2^64+18446744039349813248),noGates base90⟩

set_option maxRecDepth 10000 in
theorem base91 : baseBad 7 (18446744073709551615*2^64+18446462594437742592) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_91 : Node 0 := ⟨7,(18446744073709551615*2^64+18446462594437742592),noGates base91⟩

set_option maxRecDepth 10000 in
theorem base92 : baseBad 7 (18446744073709551615*2^64+18446181123756130304) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_92 : Node 0 := ⟨7,(18446744073709551615*2^64+18446181123756130304),noGates base92⟩

set_option maxRecDepth 10000 in
theorem base93 : baseBad 7 (18446744069414518782*2^64+18446462598732840960) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_93 : Node 0 := ⟨7,(18446744069414518782*2^64+18446462598732840960),noGates base93⟩

set_option maxRecDepth 10000 in
theorem base94 : baseBad 6 18446744073709486080 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_94 : Node 0 := ⟨6,18446744073709486080,noGates base94⟩

set_option maxRecDepth 10000 in
theorem base95 : baseBad 6 18446462598732840960 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_95 : Node 0 := ⟨6,18446462598732840960,noGates base95⟩

set_option maxRecDepth 10000 in
theorem base96 : baseBad 7 (18446744073709551615*2^64+18446743936270598144) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_96 : Node 0 := ⟨7,(18446744073709551615*2^64+18446743936270598144),noGates base96⟩

set_option maxRecDepth 10000 in
theorem base97 : baseBad 7 (18446744073709551615*2^64+18446743523953737728) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_97 : Node 0 := ⟨7,(18446744073709551615*2^64+18446743523953737728),noGates base97⟩

set_option maxRecDepth 10000 in
theorem base98 : baseBad 7 (18446744073709551615*2^64+18446720709087461376) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_98 : Node 0 := ⟨7,(18446744073709551615*2^64+18446720709087461376),noGates base98⟩

set_option maxRecDepth 10000 in
theorem base99 : baseBad 7 (18446744073709551615*2^64+18444773718807281664) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_99 : Node 0 := ⟨7,(18446744073709551615*2^64+18444773718807281664),noGates base99⟩

set_option maxRecDepth 10000 in
theorem base100 : baseBad 7 (18446744073709551615*2^64+18444492273895866368) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_100 : Node 0 := ⟨7,(18446744073709551615*2^64+18444492273895866368),noGates base100⟩

set_option maxRecDepth 10000 in
theorem base101 : baseBad 7 (18446744043644321784*2^64+18446462598732840960) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_101 : Node 0 := ⟨7,(18446744043644321784*2^64+18446462598732840960),noGates base101⟩

set_option maxRecDepth 10000 in
theorem base102 : baseBad 7 (18446744073709551615*2^64+18374403900871474688) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_102 : Node 0 := ⟨7,(18446744073709551615*2^64+18374403900871474688),noGates base102⟩

set_option maxRecDepth 10000 in
theorem base103 : baseBad 7 (18446744073709551615*2^64+18446744007280724096) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_103 : Node 0 := ⟨7,(18446744073709551615*2^64+18446744007280724096),noGates base103⟩

set_option maxRecDepth 10000 in
theorem base104 : baseBad 7 (18446744043644780536*2^64+18446744041640462472) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_104 : Node 0 := ⟨7,(18446744043644780536*2^64+18446744041640462472),noGates base104⟩

set_option maxRecDepth 10000 in
theorem base105 : baseBad 7 (18446744073709551615*2^64+18374402805671657472) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_105 : Node 0 := ⟨7,(18446744073709551615*2^64+18374402805671657472),noGates base105⟩

set_option maxRecDepth 10000 in
theorem base106 : baseBad 7 (18446744073709551615*2^64+18302628885633695744) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_106 : Node 0 := ⟨7,(18446744073709551615*2^64+18302628885633695744),noGates base106⟩

set_option maxRecDepth 10000 in
theorem base107 : baseBad 7 (18446744073675997184*2^64+18302628889895108608) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_107 : Node 0 := ⟨7,(18446744073675997184*2^64+18302628889895108608),noGates base107⟩

set_option maxRecDepth 10000 in
theorem base108 : baseBad 7 (18446744069397741310*2^64+18446742974197923840) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_108 : Node 0 := ⟨7,(18446744069397741310*2^64+18446742974197923840),noGates base108⟩

set_option maxRecDepth 10000 in
theorem base109 : baseBad 7 (18446744073709551488*2^64+9259542123273814144) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_109 : Node 0 := ⟨7,(18446744073709551488*2^64+9259542123273814144),noGates base109⟩

set_option maxRecDepth 10000 in
theorem base110 : baseBad 6 18446462594436825088 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_110 : Node 0 := ⟨6,18446462594436825088,noGates base110⟩

set_option maxRecDepth 10000 in
theorem base111 : baseBad 6 18446743800987549824 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_111 : Node 0 := ⟨6,18446743800987549824,noGates base111⟩

set_option maxRecDepth 10000 in
theorem base112 : baseBad 6 18446462594437742592 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_112 : Node 0 := ⟨6,18446462594437742592,noGates base112⟩

set_option maxRecDepth 10000 in
theorem base113 : baseBad 6 18446181123756130304 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_113 : Node 0 := ⟨6,18446181123756130304,noGates base113⟩

set_option maxRecDepth 10000 in
theorem base114 : baseBad 6 18446742974197923840 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_114 : Node 0 := ⟨6,18446742974197923840,noGates base114⟩

set_option maxRecDepth 10000 in
theorem base115 : baseBad 6 18374686479671623680 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_115 : Node 0 := ⟨6,18374686479671623680,noGates base115⟩

set_option maxRecDepth 10000 in
theorem base116 : baseBad 7 (18446744073709551615*2^64+18446741874686296064) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_116 : Node 0 := ⟨7,(18446744073709551615*2^64+18446741874686296064),noGates base116⟩

set_option maxRecDepth 10000 in
theorem base117 : baseBad 7 (18446744073709551615*2^64+18446735277616529408) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_117 : Node 0 := ⟨7,(18446744073709551615*2^64+18446735277616529408),noGates base117⟩

set_option maxRecDepth 10000 in
theorem base118 : baseBad 7 (18446744073709551615*2^64+18446725244572925952) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_118 : Node 0 := ⟨7,(18446744073709551615*2^64+18446725244572925952),noGates base118⟩

set_option maxRecDepth 10000 in
theorem base119 : baseBad 7 (18446744073709551615*2^64+18446708889337462784) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_119 : Node 0 := ⟨7,(18446744073709551615*2^64+18446708889337462784),noGates base119⟩

set_option maxRecDepth 10000 in
theorem base120 : baseBad 7 (18446744073709551615*2^64+18369883812881498112) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_120 : Node 0 := ⟨7,(18446744073709551615*2^64+18369883812881498112),noGates base120⟩

set_option maxRecDepth 10000 in
theorem base121 : baseBad 7 (18446744073709551615*2^64+18446742977970757632) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_121 : Node 0 := ⟨7,(18446744073709551615*2^64+18446742977970757632),noGates base121⟩

set_option maxRecDepth 10000 in
theorem base122 : baseBad 7 (18446744073709551615*2^64+18437736874454810624) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_122 : Node 0 := ⟨7,(18446744073709551615*2^64+18437736874454810624),noGates base122⟩

set_option maxRecDepth 10000 in
theorem base123 : baseBad 7 (18446743940563533792*2^64+18446462598732840960) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_123 : Node 0 := ⟨7,(18446743940563533792*2^64+18446462598732840960),noGates base123⟩

set_option maxRecDepth 10000 in
theorem base124 : baseBad 7 (18446744073709551615*2^64+18446603336221196288) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_124 : Node 0 := ⟨7,(18446744073709551615*2^64+18446603336221196288),noGates base124⟩

set_option maxRecDepth 10000 in
theorem base125 : baseBad 7 (18446744073709551615*2^64+18410856563934756864) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_125 : Node 0 := ⟨7,(18446744073709551615*2^64+18410856563934756864),noGates base125⟩

set_option maxRecDepth 10000 in
theorem base126 : baseBad 7 (18446744073709551615*2^64+18446742976353828864) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_126 : Node 0 := ⟨7,(18446744073709551615*2^64+18446742976353828864),noGates base126⟩

set_option maxRecDepth 10000 in
theorem base127 : baseBad 7 (18446744073709551615*2^64+18410715276690587648) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_127 : Node 0 := ⟨7,(18446744073709551615*2^64+18410715276690587648),noGates base127⟩

set_option maxRecDepth 10000 in
theorem base128 : baseBad 7 (18446743528240381824*2^64+18446462598732840960) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_128 : Node 0 := ⟨7,(18446743528240381824*2^64+18446462598732840960),noGates base128⟩

set_option maxRecDepth 10000 in
theorem base129 : baseBad 7 (18446744073709551615*2^64+17213005032480309248) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_129 : Node 0 := ⟨7,(18446744073709551615*2^64+17213005032480309248),noGates base129⟩

set_option maxRecDepth 10000 in
theorem base130 : baseBad 7 (18446744073709551615*2^64+16915520200403582976) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_130 : Node 0 := ⟨7,(18446744073709551615*2^64+16915520200403582976),noGates base130⟩

set_option maxRecDepth 10000 in
theorem base131 : baseBad 7 (18446744073353035776*2^64+16915520204342034432) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_131 : Node 0 := ⟨7,(18446744073353035776*2^64+16915520204342034432),noGates base131⟩

set_option maxRecDepth 10000 in
theorem base132 : baseBad 7 (18446744073709551615*2^64+18446612720456335360) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_132 : Node 0 := ⟨7,(18446744073709551615*2^64+18446612720456335360),noGates base132⟩

set_option maxRecDepth 10000 in
theorem base133 : baseBad 7 (18446744009284059120*2^64+18446612684360157312) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_133 : Node 0 := ⟨7,(18446744009284059120*2^64+18446612684360157312),noGates base133⟩

set_option maxRecDepth 10000 in
theorem base134 : baseBad 7 (18446744073709551615*2^64+18442390557419372544) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_134 : Node 0 := ⟨7,(18446744073709551615*2^64+18442390557419372544),noGates base134⟩

set_option maxRecDepth 10000 in
theorem base135 : baseBad 7 (18446744073709551615*2^64+17870283321406128128) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_135 : Node 0 := ⟨7,(18446744073709551615*2^64+17870283321406128128),noGates base135⟩

set_option maxRecDepth 10000 in
theorem base136 : baseBad 7 (18446744073575333888*2^64+17870283325566877696) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_136 : Node 0 := ⟨7,(18446744073575333888*2^64+17870283325566877696),noGates base136⟩

set_option maxRecDepth 10000 in
theorem base137 : baseBad 7 (18446744043643797488*2^64+18446612716429770752) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_137 : Node 0 := ⟨7,(18446744043643797488*2^64+18446612716429770752),noGates base137⟩

set_option maxRecDepth 10000 in
theorem base138 : baseBad 7 (18446744073584281736*2^64+17293822573129236480) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_138 : Node 0 := ⟨7,(18446744073584281736*2^64+17293822573129236480),noGates base138⟩

set_option maxRecDepth 10000 in
theorem base139 : baseBad 6 18445896337353867264 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_139 : Node 0 := ⟨6,18445896337353867264,noGates base139⟩

set_option maxRecDepth 10000 in
theorem base140 : baseBad 6 18446708892558737408 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_140 : Node 0 := ⟨6,18446708892558737408,noGates base140⟩

set_option maxRecDepth 10000 in
theorem base141 : baseBad 6 18444773718806757376 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_141 : Node 0 := ⟨6,18444773718806757376,noGates base141⟩

set_option maxRecDepth 10000 in
theorem base142 : baseBad 6 18422748335166242816 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_142 : Node 0 := ⟨6,18422748335166242816,noGates base142⟩

set_option maxRecDepth 10000 in
theorem base143 : baseBad 6 18444773718807281664 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_143 : Node 0 := ⟨6,18444773718807281664,noGates base143⟩

set_option maxRecDepth 10000 in
theorem base144 : baseBad 6 18444492273895866368 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_144 : Node 0 := ⟨6,18444492273895866368,noGates base144⟩

set_option maxRecDepth 10000 in
theorem base145 : baseBad 7 (18446462594437803758*2^64+18442521884633333760) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_145 : Node 0 := ⟨7,(18446462594437803758*2^64+18442521884633333760),noGates base145⟩

set_option maxRecDepth 10000 in
theorem base146 : baseBad 7 (18446743528248704896*2^64+18446743526109642880) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_146 : Node 0 := ⟨7,(18446743528248704896*2^64+18446743526109642880),noGates base146⟩

set_option maxRecDepth 10000 in
theorem base147 : baseBad 6 18445336677350821056 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_147 : Node 0 := ⟨6,18445336677350821056,noGates base147⟩

set_option maxRecDepth 10000 in
theorem base148 : baseBad 6 18446743527187595392 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_148 : Node 0 := ⟨6,18446743527187595392,noGates base148⟩

set_option maxRecDepth 10000 in
theorem base149 : baseBad 7 (18446744073709551615*2^64+17213020425657778176) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_149 : Node 0 := ⟨7,(18446744073709551615*2^64+17213020425657778176),noGates base149⟩

set_option maxRecDepth 10000 in
theorem base150 : baseBad 7 (18446744073709551615*2^64+17212757775810035712) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_150 : Node 0 := ⟨7,(18446744073709551615*2^64+17212757775810035712),noGates base150⟩

set_option maxRecDepth 10000 in
theorem base151 : baseBad 7 (18446744073422241792*2^64+17212757779817693184) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_151 : Node 0 := ⟨7,(18446744073422241792*2^64+17212757779817693184),noGates base151⟩

set_option maxRecDepth 10000 in
theorem base152 : baseBad 7 (18446744073709551615*2^64+16140901064495857664) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_152 : Node 0 := ⟨7,(18446744073709551615*2^64+16140901064495857664),noGates base152⟩

set_option maxRecDepth 10000 in
theorem base153 : baseBad 7 (18446744073172680704*2^64+16140901068253954048) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_153 : Node 0 := ⟨7,(18446744073172680704*2^64+16140901068253954048),noGates base153⟩

set_option maxRecDepth 10000 in
theorem base154 : baseBad 7 (18446744073709543424*2^64+16141147358858633216) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_154 : Node 0 := ⟨7,(18446744073709543424*2^64+16141147358858633216),noGates base154⟩

set_option maxRecDepth 10000 in
theorem base155 : baseBad 7 (18369882640086990848*2^64+17293822573129236480) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_155 : Node 0 := ⟨7,(18369882640086990848*2^64+17293822573129236480),noGates base155⟩

set_option maxRecDepth 10000 in
theorem base156 : baseBad 6 18062460364976603136 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_156 : Node 0 := ⟨6,18062460364976603136,noGates base156⟩

set_option maxRecDepth 10000 in
theorem base157 : baseBad 6 18446742977970757632 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_157 : Node 0 := ⟨6,18446742977970757632,noGates base157⟩

set_option maxRecDepth 10000 in
theorem base158 : baseBad 6 18437736874454810624 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_158 : Node 0 := ⟨6,18437736874454810624,noGates base158⟩

set_option maxRecDepth 10000 in
theorem base159 : baseBad 6 18446462577257742336 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_159 : Node 0 := ⟨6,18446462577257742336,noGates base159⟩

set_option maxRecDepth 10000 in
theorem base160 : baseBad 6 18444766022218547200 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_160 : Node 0 := ⟨6,18444766022218547200,noGates base160⟩

set_option maxRecDepth 10000 in
theorem base161 : baseBad 6 18445899635894299136 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_161 : Node 0 := ⟨6,18445899635894299136,noGates base161⟩

set_option maxRecDepth 10000 in
theorem base162 : baseBad 6 18446726485281660928 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_162 : Node 0 := ⟨6,18446726485281660928,noGates base162⟩

set_option maxRecDepth 10000 in
theorem base163 : baseBad 7 (18446744073709518848*2^64+9223512776490647552) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_163 : Node 0 := ⟨7,(18446744073709518848*2^64+9223512776490647552),noGates base163⟩

set_option maxRecDepth 10000 in
theorem base164 : baseBad 6 18446744007280723968 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_164 : Node 0 := ⟨6,18446744007280723968,noGates base164⟩

set_option maxRecDepth 10000 in
theorem base165 : baseBad 6 18446726483671023616 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_165 : Node 0 := ⟨6,18446726483671023616,noGates base165⟩

set_option maxRecDepth 10000 in
theorem base166 : baseBad 6 18446462594437611520 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_166 : Node 0 := ⟨6,18446462594437611520,noGates base166⟩

set_option maxRecDepth 10000 in
theorem base167 : baseBad 6 18446736347046643712 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_167 : Node 0 := ⟨6,18446736347046643712,noGates base167⟩

set_option maxRecDepth 10000 in
theorem base168 : baseBad 6 18446724286258405376 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_168 : Node 0 := ⟨6,18446724286258405376,noGates base168⟩

set_option maxRecDepth 10000 in
theorem base169 : baseBad 6 18446673707112890368 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_169 : Node 0 := ⟨6,18446673707112890368,noGates base169⟩

set_option maxRecDepth 10000 in
theorem base170 : baseBad 6 18374403900871474688 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_170 : Node 0 := ⟨6,18374403900871474688,noGates base170⟩

set_option maxRecDepth 10000 in
theorem base171 : baseBad 6 18446744007280724096 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_171 : Node 0 := ⟨6,18446744007280724096,noGates base171⟩

set_option maxRecDepth 10000 in
theorem base172 : baseBad 6 18374402805671657472 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_172 : Node 0 := ⟨6,18374402805671657472,noGates base172⟩

set_option maxRecDepth 10000 in
theorem base173 : baseBad 6 18302628885633695744 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_173 : Node 0 := ⟨6,18302628885633695744,noGates base173⟩

set_option maxRecDepth 10000 in
theorem base174 : baseBad 6 18446744004990074880 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_174 : Node 0 := ⟨6,18446744004990074880,noGates base174⟩

set_option maxRecDepth 10000 in
theorem base175 : baseBad 6 18446726481523507200 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_175 : Node 0 := ⟨6,18446726481523507200,noGates base175⟩

set_option maxRecDepth 10000 in
theorem base176 : baseBad 6 18442521884633333760 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_176 : Node 0 := ⟨6,18442521884633333760,noGates base176⟩

set_option maxRecDepth 10000 in
theorem base177 : baseBad 6 18442240474082181120 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_177 : Node 0 := ⟨6,18442240474082181120,noGates base177⟩

set_option maxRecDepth 10000 in
theorem base178 : baseBad 6 17293822569102704640 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_178 : Node 0 := ⟨6,17293822569102704640,noGates base178⟩

set_option maxRecDepth 10000 in
theorem base179 : baseBad 7 (18446744073709551615*2^64+9223372036854775808) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_179 : Node 0 := ⟨7,(18446744073709551615*2^64+9223372036854775808),noGates base179⟩

set_option maxRecDepth 10000 in
theorem base180 : baseBad 7 (18446744071562067968*2^64+9223372039002259456) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_180 : Node 0 := ⟨7,(18446744071562067968*2^64+9223372039002259456),noGates base180⟩

set_option maxRecDepth 10000 in
theorem base181 : baseBad 7 (18446603338368712704*2^64+9223512776490647552) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_181 : Node 0 := ⟨7,(18446603338368712704*2^64+9223512776490647552),noGates base181⟩

set_option maxRecDepth 10000 in
theorem base182 : baseBad 6 18446742976353828864 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_182 : Node 0 := ⟨6,18446742976353828864,noGates base182⟩

set_option maxRecDepth 10000 in
theorem base183 : baseBad 6 18410715276690587648 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_183 : Node 0 := ⟨6,18410715276690587648,noGates base183⟩

set_option maxRecDepth 10000 in
theorem base184 : baseBad 6 17213005032480309248 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_184 : Node 0 := ⟨6,17213005032480309248,noGates base184⟩

set_option maxRecDepth 10000 in
theorem base185 : baseBad 6 16915520200403582976 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_185 : Node 0 := ⟨6,16915520200403582976,noGates base185⟩

set_option maxRecDepth 10000 in
theorem base186 : baseBad 6 18446612720456335360 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_186 : Node 0 := ⟨6,18446612720456335360,noGates base186⟩

set_option maxRecDepth 10000 in
theorem base187 : baseBad 6 18442390557419372544 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_187 : Node 0 := ⟨6,18442390557419372544,noGates base187⟩

set_option maxRecDepth 10000 in
theorem base188 : baseBad 6 17870283321406128128 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_188 : Node 0 := ⟨6,17870283321406128128,noGates base188⟩

set_option maxRecDepth 10000 in
theorem base189 : baseBad 6 17213020425657778176 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_189 : Node 0 := ⟨6,17213020425657778176,noGates base189⟩

set_option maxRecDepth 10000 in
theorem base190 : baseBad 6 17212757775810035712 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_190 : Node 0 := ⟨6,17212757775810035712,noGates base190⟩

set_option maxRecDepth 10000 in
theorem base191 : baseBad 6 16140901064495857664 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_191 : Node 0 := ⟨6,16140901064495857664,noGates base191⟩

set_option maxRecDepth 10000 in
theorem base192 : baseBad 6 18446744056529682432 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_192 : Node 0 := ⟨6,18446744056529682432,noGates base192⟩

set_option maxRecDepth 10000 in
theorem base193 : baseBad 6 18446743798831644672 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_193 : Node 0 := ⟨6,18446743798831644672,noGates base193⟩

set_option maxRecDepth 10000 in
theorem base194 : baseBad 6 18445899635894255616 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_194 : Node 0 := ⟨6,18445899635894255616,noGates base194⟩

set_option maxRecDepth 10000 in
theorem base195 : baseBad 6 18445618173802708992 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_195 : Node 0 := ⟨6,18445618173802708992,noGates base195⟩

set_option maxRecDepth 10000 in
theorem base196 : baseBad 6 18446739675663040512 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_196 : Node 0 := ⟨6,18446739675663040512,noGates base196⟩

set_option maxRecDepth 10000 in
theorem base197 : baseBad 6 18446673704965373952 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_197 : Node 0 := ⟨6,18446673704965373952,noGates base197⟩

set_option maxRecDepth 10000 in
theorem base198 : baseBad 6 18216198475597479936 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_198 : Node 0 := ⟨6,18216198475597479936,noGates base198⟩

set_option maxRecDepth 10000 in
theorem base199 : baseBad 6 18446742977431781376 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_199 : Node 0 := ⟨6,18446742977431781376,noGates base199⟩

set_option maxRecDepth 10000 in
theorem base200 : baseBad 6 18428729675200069632 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_200 : Node 0 := ⟨6,18428729675200069632,noGates base200⟩

set_option maxRecDepth 10000 in
theorem base201 : baseBad 6 18229722468619124736 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_201 : Node 0 := ⟨6,18229722468619124736,noGates base201⟩

set_option maxRecDepth 10000 in
theorem base202 : baseBad 6 18158513697557839872 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_202 : Node 0 := ⟨6,18158513697557839872,noGates base202⟩

set_option maxRecDepth 10000 in
theorem base203 : baseBad 6 13835058055282163712 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_203 : Node 0 := ⟨6,13835058055282163712,noGates base203⟩

set_option maxRecDepth 10000 in
theorem base204 : baseBad 6 18446744065119617024 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_204 : Node 0 := ⟨6,18446744065119617024,noGates base204⟩

set_option maxRecDepth 10000 in
theorem base205 : baseBad 6 18446744039349813248 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_205 : Node 0 := ⟨6,18446744039349813248,noGates base205⟩

set_option maxRecDepth 10000 in
theorem base206 : baseBad 6 18446743936270598144 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_206 : Node 0 := ⟨6,18446743936270598144,noGates base206⟩

set_option maxRecDepth 10000 in
theorem base207 : baseBad 6 18446743523953737728 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_207 : Node 0 := ⟨6,18446743523953737728,noGates base207⟩

set_option maxRecDepth 10000 in
theorem base208 : baseBad 6 18446720709087461376 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_208 : Node 0 := ⟨6,18446720709087461376,noGates base208⟩

set_option maxRecDepth 10000 in
theorem base209 : baseBad 6 18446741874686296064 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_209 : Node 0 := ⟨6,18446741874686296064,noGates base209⟩

set_option maxRecDepth 10000 in
theorem base210 : baseBad 6 18446735277616529408 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_210 : Node 0 := ⟨6,18446735277616529408,noGates base210⟩

set_option maxRecDepth 10000 in
theorem base211 : baseBad 6 18446725244572925952 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_211 : Node 0 := ⟨6,18446725244572925952,noGates base211⟩

set_option maxRecDepth 10000 in
theorem base212 : baseBad 6 18446708889337462784 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_212 : Node 0 := ⟨6,18446708889337462784,noGates base212⟩

set_option maxRecDepth 10000 in
theorem base213 : baseBad 6 18369883812881498112 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_213 : Node 0 := ⟨6,18369883812881498112,noGates base213⟩

set_option maxRecDepth 10000 in
theorem base214 : baseBad 6 18446603336221196288 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_214 : Node 0 := ⟨6,18446603336221196288,noGates base214⟩

set_option maxRecDepth 10000 in
theorem base215 : baseBad 6 18410856563934756864 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_215 : Node 0 := ⟨6,18410856563934756864,noGates base215⟩

set_option maxRecDepth 10000 in
theorem base216 : baseBad 6 9223372036854775808 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_216 : Node 0 := ⟨6,9223372036854775808,noGates base216⟩

set_option maxRecDepth 10000 in
theorem base217 : baseBad 7 (18446744073709551614*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_217 : Node 0 := ⟨7,(18446744073709551614*2^64+0),noGates base217⟩

set_option maxRecDepth 10000 in
theorem base218 : baseBad 7 (18446744073709551608*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_218 : Node 0 := ⟨7,(18446744073709551608*2^64+0),noGates base218⟩

set_option maxRecDepth 10000 in
theorem base219 : baseBad 7 (18446744069414584318*2^64+18446744065119617024) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_219 : Node 0 := ⟨7,(18446744069414584318*2^64+18446744065119617024),noGates base219⟩

set_option maxRecDepth 10000 in
theorem base220 : baseBad 7 (18446744065119617024*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_220 : Node 0 := ⟨7,(18446744065119617024*2^64+0),noGates base220⟩

set_option maxRecDepth 10000 in
theorem base221 : baseBad 7 (18446744073709551584*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_221 : Node 0 := ⟨7,(18446744073709551584*2^64+0),noGates base221⟩

set_option maxRecDepth 10000 in
theorem base222 : baseBad 7 (18446744073709551488*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_222 : Node 0 := ⟨7,(18446744073709551488*2^64+0),noGates base222⟩

set_option maxRecDepth 10000 in
theorem base223 : baseBad 7 (18446744073709546176*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_223 : Node 0 := ⟨7,(18446744073709546176*2^64+0),noGates base223⟩

set_option maxRecDepth 10000 in
theorem base224 : baseBad 7 (18446744043644780536*2^64+18446744039349813248) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_224 : Node 0 := ⟨7,(18446744043644780536*2^64+18446744039349813248),noGates base224⟩

set_option maxRecDepth 10000 in
theorem base225 : baseBad 7 (18446744039349813248*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_225 : Node 0 := ⟨7,(18446744039349813248*2^64+0),noGates base225⟩

set_option maxRecDepth 10000 in
theorem base226 : baseBad 7 (18446462594437808126*2^64+18446462594437742592) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_226 : Node 0 := ⟨7,(18446462594437808126*2^64+18446462594437742592),noGates base226⟩

set_option maxRecDepth 10000 in
theorem base227 : baseBad 7 (18446744073709551600*2^64+9838263505978427520) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_227 : Node 0 := ⟨7,(18446744073709551600*2^64+9838263505978427520),noGates base227⟩

set_option maxRecDepth 10000 in
theorem base228 : baseBad 7 (18446462594437742592*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_228 : Node 0 := ⟨7,(18446462594437742592*2^64+0),noGates base228⟩

set_option maxRecDepth 10000 in
theorem base229 : baseBad 7 (18446181123756130304*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_229 : Node 0 := ⟨7,(18446181123756130304*2^64+0),noGates base229⟩

set_option maxRecDepth 10000 in
theorem base230 : baseBad 7 (18446744073709551104*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_230 : Node 0 := ⟨7,(18446744073709551104*2^64+0),noGates base230⟩

set_option maxRecDepth 10000 in
theorem base231 : baseBad 7 (18446744073709549568*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_231 : Node 0 := ⟨7,(18446744073709549568*2^64+0),noGates base231⟩

set_option maxRecDepth 10000 in
theorem base232 : baseBad 7 (18446744073709547232*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_232 : Node 0 := ⟨7,(18446744073709547232*2^64+0),noGates base232⟩

set_option maxRecDepth 10000 in
theorem base233 : baseBad 7 (18446744073709543424*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_233 : Node 0 := ⟨7,(18446744073709543424*2^64+0),noGates base233⟩

set_option maxRecDepth 10000 in
theorem base234 : baseBad 7 (18446744073691656192*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_234 : Node 0 := ⟨7,(18446744073691656192*2^64+0),noGates base234⟩

set_option maxRecDepth 10000 in
theorem base235 : baseBad 7 (18446743940565565408*2^64+18446743936270598144) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_235 : Node 0 := ⟨7,(18446743940565565408*2^64+18446743936270598144),noGates base235⟩

set_option maxRecDepth 10000 in
theorem base236 : baseBad 7 (18446743936270598144*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_236 : Node 0 := ⟨7,(18446743936270598144*2^64+0),noGates base236⟩

set_option maxRecDepth 10000 in
theorem base237 : baseBad 7 (18446744073709518848*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_237 : Node 0 := ⟨7,(18446744073709518848*2^64+0),noGates base237⟩

set_option maxRecDepth 10000 in
theorem base238 : baseBad 7 (18446744073701195904*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_238 : Node 0 := ⟨7,(18446744073701195904*2^64+0),noGates base238⟩

set_option maxRecDepth 10000 in
theorem base239 : baseBad 7 (18446743528248704896*2^64+18446743523953737728) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_239 : Node 0 := ⟨7,(18446743528248704896*2^64+18446743523953737728),noGates base239⟩

set_option maxRecDepth 10000 in
theorem base240 : baseBad 7 (18446743523953737728*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_240 : Node 0 := ⟨7,(18446743523953737728*2^64+0),noGates base240⟩

set_option maxRecDepth 10000 in
theorem base241 : baseBad 7 (18369895542383505408*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_241 : Node 0 := ⟨7,(18369895542383505408*2^64+0),noGates base241⟩

set_option maxRecDepth 10000 in
theorem base242 : baseBad 7 (18446744073709486080*2^64+16915778314696654848) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_242 : Node 0 := ⟨7,(18446744073709486080*2^64+16915778314696654848),noGates base242⟩

set_option maxRecDepth 10000 in
theorem base243 : baseBad 7 (18446720709087461376*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_243 : Node 0 := ⟨7,(18446720709087461376*2^64+0),noGates base243⟩

set_option maxRecDepth 10000 in
theorem base244 : baseBad 7 (18446744009285042160*2^64+18446744007280724096) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_244 : Node 0 := ⟨7,(18446744009285042160*2^64+18446744007280724096),noGates base244⟩

set_option maxRecDepth 10000 in
theorem base245 : baseBad 7 (18446744073709521032*2^64+17294086455919935488) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_245 : Node 0 := ⟨7,(18446744073709521032*2^64+17294086455919935488),noGates base245⟩

set_option maxRecDepth 10000 in
theorem base246 : baseBad 7 (18444773718807281664*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_246 : Node 0 := ⟨7,(18444773718807281664*2^64+0),noGates base246⟩

set_option maxRecDepth 10000 in
theorem base247 : baseBad 7 (18444492273895866368*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_247 : Node 0 := ⟨7,(18444492273895866368*2^64+0),noGates base247⟩

set_option maxRecDepth 10000 in
theorem base248 : baseBad 7 (18446744073709551360*2^64+16204198715729174528) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_248 : Node 0 := ⟨7,(18446744073709551360*2^64+16204198715729174528),noGates base248⟩

set_option maxRecDepth 10000 in
theorem base249 : baseBad 7 (18446744073709551360*2^64+9259542123273814016) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_249 : Node 0 := ⟨7,(18446744073709551360*2^64+9259542123273814016),noGates base249⟩

set_option maxRecDepth 10000 in
theorem base250 : baseBad 7 (18374402809933135360*2^64+18374123529718202368) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_250 : Node 0 := ⟨7,(18374402809933135360*2^64+18374123529718202368),noGates base250⟩

set_option maxRecDepth 10000 in
theorem base251 : baseBad 7 (18374403900871474688*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_251 : Node 0 := ⟨7,(18374403900871474688*2^64+0),noGates base251⟩

set_option maxRecDepth 10000 in
theorem base252 : baseBad 7 (18446744007280724096*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_252 : Node 0 := ⟨7,(18446744007280724096*2^64+0),noGates base252⟩

set_option maxRecDepth 10000 in
theorem base253 : baseBad 7 (18374402809949781504*2^64+18374402805671657472) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_253 : Node 0 := ⟨7,(18374402809949781504*2^64+18374402805671657472),noGates base253⟩

set_option maxRecDepth 10000 in
theorem base254 : baseBad 7 (18374402805671657472*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_254 : Node 0 := ⟨7,(18374402805671657472*2^64+0),noGates base254⟩

set_option maxRecDepth 10000 in
theorem base255 : baseBad 7 (18302628885633695744*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_255 : Node 0 := ⟨7,(18302628885633695744*2^64+0),noGates base255⟩

set_option maxRecDepth 10000 in
theorem base256 : baseBad 7 (18446744073709420544*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_256 : Node 0 := ⟨7,(18446744073709420544*2^64+0),noGates base256⟩

set_option maxRecDepth 10000 in
theorem base257 : baseBad 7 (18446744073709027328*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_257 : Node 0 := ⟨7,(18446744073709027328*2^64+0),noGates base257⟩

set_option maxRecDepth 10000 in
theorem base258 : baseBad 7 (18446744073692708352*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_258 : Node 0 := ⟨7,(18446744073692708352*2^64+0),noGates base258⟩

set_option maxRecDepth 10000 in
theorem base259 : baseBad 7 (18446744073675997184*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_259 : Node 0 := ⟨7,(18446744073675997184*2^64+0),noGates base259⟩

set_option maxRecDepth 10000 in
theorem base260 : baseBad 7 (18446461494909468672*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_260 : Node 0 := ⟨7,(18446461494909468672*2^64+0),noGates base260⟩

set_option maxRecDepth 10000 in
theorem base261 : baseBad 7 (18446744073709486080*2^64+18302908165848563712) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_261 : Node 0 := ⟨7,(18446744073709486080*2^64+18302908165848563712),noGates base261⟩

set_option maxRecDepth 10000 in
theorem base262 : baseBad 7 (18446741874686296064*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_262 : Node 0 := ⟨7,(18446741874686296064*2^64+0),noGates base262⟩

set_option maxRecDepth 10000 in
theorem base263 : baseBad 7 (18446744073707454464*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_263 : Node 0 := ⟨7,(18446744073707454464*2^64+0),noGates base263⟩

set_option maxRecDepth 10000 in
theorem base264 : baseBad 7 (18446744073701163008*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_264 : Node 0 := ⟨7,(18446744073701163008*2^64+0),noGates base264⟩

set_option maxRecDepth 10000 in
theorem base265 : baseBad 7 (18446744073353035776*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_265 : Node 0 := ⟨7,(18446744073353035776*2^64+0),noGates base265⟩

set_option maxRecDepth 10000 in
theorem base266 : baseBad 7 (18446744073708537984*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_266 : Node 0 := ⟨7,(18446744073708537984*2^64+0),noGates base266⟩

set_option maxRecDepth 10000 in
theorem base267 : baseBad 7 (18446744073575333888*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_267 : Node 0 := ⟨7,(18446744073575333888*2^64+0),noGates base267⟩

set_option maxRecDepth 10000 in
theorem base268 : baseBad 7 (18444766022209634304*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_268 : Node 0 := ⟨7,(18444766022209634304*2^64+0),noGates base268⟩

set_option maxRecDepth 10000 in
theorem base269 : baseBad 7 (18446744073709486080*2^64+17870556004450566144) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_269 : Node 0 := ⟨7,(18446744073709486080*2^64+17870556004450566144),noGates base269⟩

set_option maxRecDepth 10000 in
theorem base270 : baseBad 7 (18446735277616529408*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_270 : Node 0 := ⟨7,(18446735277616529408*2^64+0),noGates base270⟩

set_option maxRecDepth 10000 in
theorem base271 : baseBad 7 (18444773718807316616*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_271 : Node 0 := ⟨7,(18444773718807316616*2^64+0),noGates base271⟩

set_option maxRecDepth 10000 in
theorem base272 : baseBad 7 (18446744073709486080*2^64+17213020425657778176) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_272 : Node 0 := ⟨7,(18446744073709486080*2^64+17213020425657778176),noGates base272⟩

set_option maxRecDepth 10000 in
theorem base273 : baseBad 7 (18446725244572925952*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_273 : Node 0 := ⟨7,(18446725244572925952*2^64+0),noGates base273⟩

set_option maxRecDepth 10000 in
theorem base274 : baseBad 7 (18446744073422241792*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_274 : Node 0 := ⟨7,(18446744073422241792*2^64+0),noGates base274⟩

set_option maxRecDepth 10000 in
theorem base275 : baseBad 7 (18446744073172680704*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_275 : Node 0 := ⟨7,(18446744073172680704*2^64+0),noGates base275⟩

set_option maxRecDepth 10000 in
theorem base276 : baseBad 7 (18446708893095616512*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_276 : Node 0 := ⟨7,(18446708893095616512*2^64+0),noGates base276⟩

set_option maxRecDepth 10000 in
theorem base277 : baseBad 7 (18446744073709486080*2^64+16141147358858575872) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_277 : Node 0 := ⟨7,(18446744073709486080*2^64+16141147358858575872),noGates base277⟩

set_option maxRecDepth 10000 in
theorem base278 : baseBad 7 (18446708889337462784*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_278 : Node 0 := ⟨7,(18446708889337462784*2^64+0),noGates base278⟩

set_option maxRecDepth 10000 in
theorem base279 : baseBad 7 (18446443834019676160*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_279 : Node 0 := ⟨7,(18446443834019676160*2^64+0),noGates base279⟩

set_option maxRecDepth 10000 in
theorem base280 : baseBad 7 (18446743526109642880*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_280 : Node 0 := ⟨7,(18446743526109642880*2^64+0),noGates base280⟩

set_option maxRecDepth 10000 in
theorem base281 : baseBad 7 (18369900232523513856*2^64+17294086455919902720) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_281 : Node 0 := ⟨7,(18369900232523513856*2^64+17294086455919902720),noGates base281⟩

set_option maxRecDepth 10000 in
theorem base282 : baseBad 7 (18369883812881498112*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_282 : Node 0 := ⟨7,(18369883812881498112*2^64+0),noGates base282⟩

set_option maxRecDepth 10000 in
theorem base283 : baseBad 6 18374400606648401920 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_283 : Node 0 := ⟨6,18374400606648401920,noGates base283⟩

set_option maxRecDepth 10000 in
theorem base284 : baseBad 6 18428870962444238848 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_284 : Node 0 := ⟨6,18428870962444238848,noGates base284⟩

set_option maxRecDepth 10000 in
theorem base285 : baseBad 7 (18446744073423159296*2^64+17294086455651467264) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_285 : Node 0 := ⟨7,(18446744073423159296*2^64+17294086455651467264),noGates base285⟩

set_option maxRecDepth 10000 in
theorem base286 : baseBad 6 18445899635893993472 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_286 : Node 0 := ⟨6,18445899635893993472,noGates base286⟩

set_option maxRecDepth 10000 in
theorem base287 : baseBad 6 18446683089200529408 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_287 : Node 0 := ⟨6,18446683089200529408,noGates base287⟩

set_option maxRecDepth 10000 in
theorem base288 : baseBad 7 (18446742977970757632*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_288 : Node 0 := ⟨7,(18446742977970757632*2^64+0),noGates base288⟩

set_option maxRecDepth 10000 in
theorem base289 : baseBad 7 (18437736874454810624*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_289 : Node 0 := ⟨7,(18437736874454810624*2^64+0),noGates base289⟩

set_option maxRecDepth 10000 in
theorem base290 : baseBad 7 (18446744071562067968*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_290 : Node 0 := ⟨7,(18446744071562067968*2^64+0),noGates base290⟩

set_option maxRecDepth 10000 in
theorem base291 : baseBad 7 (18446603338368712704*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_291 : Node 0 := ⟨7,(18446603338368712704*2^64+0),noGates base291⟩

set_option maxRecDepth 10000 in
theorem base292 : baseBad 7 (18446744073709486080*2^64+9223512776490614784) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_292 : Node 0 := ⟨7,(18446744073709486080*2^64+9223512776490614784),noGates base292⟩

set_option maxRecDepth 10000 in
theorem base293 : baseBad 7 (18446603336221196288*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_293 : Node 0 := ⟨7,(18446603336221196288*2^64+0),noGates base293⟩

set_option maxRecDepth 10000 in
theorem base294 : baseBad 7 (16909538860369756160*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_294 : Node 0 := ⟨7,(16909538860369756160*2^64+0),noGates base294⟩

set_option maxRecDepth 10000 in
theorem base295 : baseBad 7 (18446742976353828864*2^64+9259541573518000128) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_295 : Node 0 := ⟨7,(18446742976353828864*2^64+9259541573518000128),noGates base295⟩

set_option maxRecDepth 10000 in
theorem base296 : baseBad 7 (18410856563934756864*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_296 : Node 0 := ⟨7,(18410856563934756864*2^64+0),noGates base296⟩

set_option maxRecDepth 10000 in
theorem base297 : baseBad 7 (18446744073692774400*2^64+9259542123265392640) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_297 : Node 0 := ⟨7,(18446744073692774400*2^64+9259542123265392640),noGates base297⟩

set_option maxRecDepth 10000 in
theorem base298 : baseBad 7 (18446742976353828864*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_298 : Node 0 := ⟨7,(18446742976353828864*2^64+0),noGates base298⟩

set_option maxRecDepth 10000 in
theorem base299 : baseBad 7 (18410715276690587648*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_299 : Node 0 := ⟨7,(18410715276690587648*2^64+0),noGates base299⟩

set_option maxRecDepth 10000 in
theorem base300 : baseBad 7 (18442505391943188480*2^64+9836002875703033856) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_300 : Node 0 := ⟨7,(18442505391943188480*2^64+9836002875703033856),noGates base300⟩

set_option maxRecDepth 10000 in
theorem base301 : baseBad 7 (17213005032480309248*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_301 : Node 0 := ⟨7,(17213005032480309248*2^64+0),noGates base301⟩

set_option maxRecDepth 10000 in
theorem base302 : baseBad 7 (16915520200403582976*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_302 : Node 0 := ⟨7,(16915520200403582976*2^64+0),noGates base302⟩

set_option maxRecDepth 10000 in
theorem base303 : baseBad 6 18446709855403171840 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_303 : Node 0 := ⟨6,18446709855403171840,noGates base303⟩

set_option maxRecDepth 10000 in
theorem base304 : baseBad 6 18446638523814543360 := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_304 : Node 0 := ⟨6,18446638523814543360,noGates base304⟩

set_option maxRecDepth 10000 in
theorem base305 : baseBad 7 (18446612720456335360*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_305 : Node 0 := ⟨7,(18446612720456335360*2^64+0),noGates base305⟩

set_option maxRecDepth 10000 in
theorem base306 : baseBad 7 (18442521884633333760*2^64+9836011671804444672) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_306 : Node 0 := ⟨7,(18442521884633333760*2^64+9836011671804444672),noGates base306⟩

set_option maxRecDepth 10000 in
theorem base307 : baseBad 7 (18442390557419372544*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_307 : Node 0 := ⟨7,(18442390557419372544*2^64+0),noGates base307⟩

set_option maxRecDepth 10000 in
theorem base308 : baseBad 7 (17870283321406128128*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_308 : Node 0 := ⟨7,(17870283321406128128*2^64+0),noGates base308⟩

set_option maxRecDepth 10000 in
theorem base309 : baseBad 7 (17213020425657778176*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_309 : Node 0 := ⟨7,(17213020425657778176*2^64+0),noGates base309⟩

set_option maxRecDepth 10000 in
theorem base310 : baseBad 7 (17212757775810035712*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_310 : Node 0 := ⟨7,(17212757775810035712*2^64+0),noGates base310⟩

set_option maxRecDepth 10000 in
theorem base311 : baseBad 7 (16140901064495857664*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_311 : Node 0 := ⟨7,(16140901064495857664*2^64+0),noGates base311⟩

set_option maxRecDepth 10000 in
theorem base312 : baseBad 7 (9223372036854775808*2^64+0) := sparseTerminal (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
def proved6_312 : Node 0 := ⟨7,(9223372036854775808*2^64+0),noGates base312⟩

set_option maxRecDepth 10000 in
def bank6 : List (Node 0) := [proved6_0,proved6_1,proved6_2,proved6_3,proved6_4,proved6_5,proved6_6,proved6_7,proved6_8,proved6_9,proved6_10,proved6_11,proved6_12,proved6_13,proved6_14,proved6_15,proved6_16,proved6_17,proved6_18,proved6_19,proved6_20,proved6_21,proved6_22,proved6_23,proved6_24,proved6_25,proved6_26,proved6_27,proved6_28,proved6_29,proved6_30,proved6_31,proved6_32,proved6_33,proved6_34,proved6_35,proved6_36,proved6_37,proved6_38,proved6_39,proved6_40,proved6_41,proved6_42,proved6_43,proved6_44,proved6_45,proved6_46,proved6_47,proved6_48,proved6_49,proved6_50,proved6_51,proved6_52,proved6_53,proved6_54,proved6_55,proved6_56,proved6_57,proved6_58,proved6_59,proved6_60,proved6_61,proved6_62,proved6_63,proved6_64,proved6_65,proved6_66,proved6_67,proved6_68,proved6_69,proved6_70,proved6_71,proved6_72,proved6_73,proved6_74,proved6_75,proved6_76,proved6_77,proved6_78,proved6_79,proved6_80,proved6_81,proved6_82,proved6_83,proved6_84,proved6_85,proved6_86,proved6_87,proved6_88,proved6_89,proved6_90,proved6_91,proved6_92,proved6_93,proved6_94,proved6_95,proved6_96,proved6_97,proved6_98,proved6_99,proved6_100,proved6_101,proved6_102,proved6_103,proved6_104,proved6_105,proved6_106,proved6_107,proved6_108,proved6_109,proved6_110,proved6_111,proved6_112,proved6_113,proved6_114,proved6_115,proved6_116,proved6_117,proved6_118,proved6_119,proved6_120,proved6_121,proved6_122,proved6_123,proved6_124,proved6_125,proved6_126,proved6_127,proved6_128,proved6_129,proved6_130,proved6_131,proved6_132,proved6_133,proved6_134,proved6_135,proved6_136,proved6_137,proved6_138,proved6_139,proved6_140,proved6_141,proved6_142,proved6_143,proved6_144,proved6_145,proved6_146,proved6_147,proved6_148,proved6_149,proved6_150,proved6_151,proved6_152,proved6_153,proved6_154,proved6_155,proved6_156,proved6_157,proved6_158,proved6_159,proved6_160,proved6_161,proved6_162,proved6_163,proved6_164,proved6_165,proved6_166,proved6_167,proved6_168,proved6_169,proved6_170,proved6_171,proved6_172,proved6_173,proved6_174,proved6_175,proved6_176,proved6_177,proved6_178,proved6_179,proved6_180,proved6_181,proved6_182,proved6_183,proved6_184,proved6_185,proved6_186,proved6_187,proved6_188,proved6_189,proved6_190,proved6_191,proved6_192,proved6_193,proved6_194,proved6_195,proved6_196,proved6_197,proved6_198,proved6_199,proved6_200,proved6_201,proved6_202,proved6_203,proved6_204,proved6_205,proved6_206,proved6_207,proved6_208,proved6_209,proved6_210,proved6_211,proved6_212,proved6_213,proved6_214,proved6_215,proved6_216,proved6_217,proved6_218,proved6_219,proved6_220,proved6_221,proved6_222,proved6_223,proved6_224,proved6_225,proved6_226,proved6_227,proved6_228,proved6_229,proved6_230,proved6_231,proved6_232,proved6_233,proved6_234,proved6_235,proved6_236,proved6_237,proved6_238,proved6_239,proved6_240,proved6_241,proved6_242,proved6_243,proved6_244,proved6_245,proved6_246,proved6_247,proved6_248,proved6_249,proved6_250,proved6_251,proved6_252,proved6_253,proved6_254,proved6_255,proved6_256,proved6_257,proved6_258,proved6_259,proved6_260,proved6_261,proved6_262,proved6_263,proved6_264,proved6_265,proved6_266,proved6_267,proved6_268,proved6_269,proved6_270,proved6_271,proved6_272,proved6_273,proved6_274,proved6_275,proved6_276,proved6_277,proved6_278,proved6_279,proved6_280,proved6_281,proved6_282,proved6_283,proved6_284,proved6_285,proved6_286,proved6_287,proved6_288,proved6_289,proved6_290,proved6_291,proved6_292,proved6_293,proved6_294,proved6_295,proved6_296,proved6_297,proved6_298,proved6_299,proved6_300,proved6_301,proved6_302,proved6_303,proved6_304,proved6_305,proved6_306,proved6_307,proved6_308,proved6_309,proved6_310,proved6_311,proved6_312]

set_option maxRecDepth 10000 in
def proved5_0 : Node 1 := ⟨6,18446744073709551614,certify (ns := bank6) (rs := [(1,false,0,2054353),(1,true,1,1455230),(2,false,0,2054352),(2,true,1,1455166),(4,false,0,2054344),(4,true,1,1454654),(8,false,0,2054280),(8,true,1,1450558),(16,false,0,2053768),(16,true,1,1417790),(32,false,0,2049672),(32,true,1,1155646),(3,false,2,256794),(3,true,3,181950),(5,false,2,256793),(5,true,3,181886),(9,false,2,256785),(9,true,3,181374),(17,false,2,256721),(17,true,3,177278),(33,false,2,256209),(33,true,3,144510),(6,false,2,256792),(6,true,3,181822),(10,false,2,256784),(10,true,3,181310),(18,false,2,256720),(18,true,3,177214),(34,false,2,256208),(34,true,3,144446),(12,false,2,256776),(12,true,3,180798),(20,false,2,256712),(20,true,3,176702),(36,false,2,256200),(36,true,3,143934),(24,false,2,256648),(24,true,3,172606),(40,false,2,256136),(40,true,3,139838),(48,false,2,255624),(48,true,3,107070)]) base2 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_1 : Node 1 := ⟨6,18446744073709551608,certify (ns := bank6) (rs := [(1,false,4,1455230),(1,true,5,1455601),(2,false,4,1455166),(2,true,5,1455600),(4,false,1,2054344),(4,true,6,1455088),(8,false,1,2054280),(8,true,6,1450992),(16,false,1,2053768),(16,true,6,1418224),(32,false,1,2049672),(32,true,6,1156080),(3,false,2,256794),(3,true,3,181950),(5,false,7,256793),(5,true,8,182257),(9,false,7,256785),(9,true,8,181745),(17,false,7,256721),(17,true,8,177649),(33,false,7,256209),(33,true,8,144881),(6,false,7,256792),(6,true,8,182256),(10,false,7,256784),(10,true,8,181744),(18,false,7,256720),(18,true,8,177648),(34,false,7,256208),(34,true,8,144880),(12,false,3,256776),(12,true,9,181232),(20,false,3,256712),(20,true,9,177136),(36,false,3,256200),(36,true,9,144368),(24,false,3,256648),(24,true,9,173040),(40,false,3,256136),(40,true,9,140272),(48,false,3,255624),(48,true,9,107504)]) base3 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_2 : Node 1 := ⟨5,4294967294,certify (ns := bank6) (rs := [(1,false,2,219345),(1,true,3,144501),(2,false,2,219344),(2,true,3,144437),(4,false,2,219336),(4,true,3,143925),(8,false,2,219272),(8,true,3,139829),(16,false,2,218760),(16,true,3,107061)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_3 : Node 1 := ⟨5,4294967288,certify (ns := bank6) (rs := [(1,false,10,144501),(1,true,11,144809),(2,false,10,144437),(2,true,11,144808),(4,false,3,219336),(4,true,9,144296),(8,false,3,219272),(8,true,9,140200),(16,false,3,218760),(16,true,9,107432)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_4 : Node 1 := ⟨6,18446744073709551584,certify (ns := bank6) (rs := [(1,false,12,1455601),(1,true,13,1455230),(2,false,12,1455600),(2,true,13,1455166),(4,false,14,1458056),(4,true,15,1458056),(8,false,4,2054280),(8,true,16,1453960),(16,false,4,2053768),(16,true,16,1421192),(32,false,4,2049672),(32,true,16,1159048),(3,false,10,181950),(3,true,11,182258),(5,false,7,256793),(5,true,8,182257),(9,false,3,256785),(9,true,9,181745),(17,false,3,256721),(17,true,9,177649),(33,false,3,256209),(33,true,9,144881),(6,false,7,256792),(6,true,8,182256),(10,false,3,256784),(10,true,9,181744),(18,false,3,256720),(18,true,9,177648),(34,false,3,256208),(34,true,9,144880),(12,false,17,256776),(12,true,18,184200),(20,false,17,256712),(20,true,18,180104),(36,false,17,256200),(36,true,18,147336),(24,false,10,256648),(24,true,19,176008),(40,false,10,256136),(40,true,19,143240),(48,false,10,255624),(48,true,19,110472)]) base10 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_5 : Node 1 := ⟨6,18446744073709551488,certify (ns := bank6) (rs := [(1,false,15,1455230),(1,true,20,1458065),(2,false,15,1455166),(2,true,20,1458064),(4,false,15,1454654),(4,true,20,1458056),(8,false,5,2054280),(8,true,21,1473672),(16,false,5,2053768),(16,true,21,1440904),(32,false,5,2049672),(32,true,21,1178760),(3,false,10,181950),(3,true,11,182258),(5,false,10,181886),(5,true,11,182257),(9,false,17,256785),(9,true,18,184209),(17,false,17,256721),(17,true,18,180113),(33,false,17,256209),(33,true,18,147345),(6,false,10,181822),(6,true,11,182256),(10,false,17,256784),(10,true,18,184208),(18,false,17,256720),(18,true,18,180112),(34,false,17,256208),(34,true,18,147344),(12,false,17,256776),(12,true,18,184200),(20,false,17,256712),(20,true,18,180104),(36,false,17,256200),(36,true,18,147336),(24,false,11,256648),(24,true,22,195720),(40,false,11,256136),(40,true,22,162952),(48,false,11,255624),(48,true,22,130184)]) base11 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_6 : Node 1 := ⟨6,18446744073709546176,certify (ns := bank6) (rs := [(1,false,16,1455230),(1,true,21,1450995),(2,false,16,1451582),(2,true,21,1454578),(4,false,16,1447486),(4,true,21,1454577),(8,false,16,1442942),(8,true,21,1450992),(16,false,6,2053768),(16,true,23,1421192),(32,false,6,2049672),(32,true,23,1159048),(3,false,24,184218),(3,true,25,184218),(5,false,24,184217),(5,true,25,184217),(9,false,3,256785),(9,true,9,181745),(17,false,8,256651),(17,true,26,176011),(33,false,8,256139),(33,true,26,143243),(6,false,3,256792),(6,true,9,182256),(10,false,24,184208),(10,true,25,184208),(18,false,8,256706),(18,true,26,180098),(34,false,8,256194),(34,true,26,147330),(12,false,24,184200),(12,true,25,184200),(20,false,8,256705),(20,true,26,180097),(36,false,8,256193),(36,true,26,147329),(24,false,8,256648),(24,true,26,176008),(40,false,8,256136),(40,true,26,143240),(48,false,9,255624),(48,true,27,110472)]) base9 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_7 : Node 1 := ⟨5,4294967292,certify (ns := bank6) (rs := [(1,false,17,144501),(1,true,17,144501),(2,false,7,219344),(2,true,8,144808),(4,false,7,219336),(4,true,8,144296),(8,false,7,219272),(8,true,8,140200),(16,false,7,218760),(16,true,8,107432)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_8 : Node 1 := ⟨5,4294967232,certify (ns := bank6) (rs := [(1,false,18,144501),(1,true,18,144501),(2,false,28,144808),(2,true,29,146768),(4,false,28,144296),(4,true,29,146760),(8,false,8,219272),(8,true,26,142664),(16,false,8,218760),(16,true,26,109896)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_9 : Node 1 := ⟨5,4294961856,certify (ns := bank6) (rs := [(1,false,19,144501),(1,true,22,140203),(2,false,19,140853),(2,true,22,143786),(4,false,19,136757),(4,true,22,143785),(8,false,19,132213),(8,true,22,140200),(16,false,9,218760),(16,true,27,109896)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_10 : Node 1 := ⟨5,4294967264,certify (ns := bank6) (rs := [(1,false,30,144809),(1,true,31,144501),(2,false,30,144808),(2,true,31,144437),(4,false,24,146760),(4,true,25,146760),(8,false,10,219272),(8,true,19,142664),(16,false,10,218760),(16,true,19,109896)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_11 : Node 1 := ⟨5,4294967168,certify (ns := bank6) (rs := [(1,false,25,144501),(1,true,32,146769),(2,false,25,144437),(2,true,32,146768),(4,false,25,143925),(4,true,32,146760),(8,false,11,219272),(8,true,22,158344),(16,false,11,218760),(16,true,22,125576)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_12 : Node 1 := ⟨6,18446744073709551104,certify (ns := bank6) (rs := [(1,false,33,1458065),(1,true,34,1455230),(2,false,33,1458064),(2,true,34,1455166),(4,false,33,1458056),(4,true,34,1454654),(8,false,35,1473672),(8,true,36,1473672),(16,false,12,2053768),(16,true,37,1440904),(32,false,12,2049672),(32,true,37,1178760),(3,false,30,182258),(3,true,31,181950),(5,false,30,182257),(5,true,31,181886),(9,false,17,256785),(9,true,18,184209),(17,false,10,256721),(17,true,19,180113),(33,false,10,256209),(33,true,19,147345),(6,false,30,182256),(6,true,31,181822),(10,false,17,256784),(10,true,18,184208),(18,false,10,256720),(18,true,19,180112),(34,false,10,256208),(34,true,19,147344),(12,false,17,256776),(12,true,18,184200),(20,false,10,256712),(20,true,19,180104),(36,false,10,256200),(36,true,19,147336),(24,false,38,256648),(24,true,39,195720),(40,false,38,256136),(40,true,39,162952),(48,false,30,255624),(48,true,40,130184)]) base30 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_13 : Node 1 := ⟨6,18446744073709549568,certify (ns := bank6) (rs := [(1,false,41,1455230),(1,true,42,1455601),(2,false,41,1455166),(2,true,42,1455600),(4,false,34,1458056),(4,true,43,1455088),(8,false,44,1453960),(8,true,45,1473672),(16,false,13,2053768),(16,true,46,1440904),(32,false,13,2049672),(32,true,46,1178760),(3,false,30,182258),(3,true,31,181950),(5,false,28,182257),(5,true,29,184217),(9,false,24,184209),(9,true,25,184209),(17,false,8,256721),(17,true,26,180113),(33,false,8,256209),(33,true,26,147345),(6,false,28,182256),(6,true,29,184216),(10,false,24,184208),(10,true,25,184208),(18,false,8,256720),(18,true,26,180112),(34,false,8,256208),(34,true,26,147344),(12,false,17,256776),(12,true,18,184200),(20,false,11,256712),(20,true,22,195784),(36,false,11,256200),(36,true,22,163016),(24,false,38,256648),(24,true,39,195720),(40,false,38,256136),(40,true,39,162952),(48,false,31,255624),(48,true,47,130184)]) base31 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_14 : Node 1 := ⟨6,18446744073709547232,certify (ns := bank6) (rs := [(1,false,35,1455601),(1,true,44,1447614),(2,false,35,1455600),(2,true,44,1443518),(4,false,35,1446387),(4,true,44,1454654),(8,false,35,1446386),(8,true,44,1450558),(16,false,14,2053768),(16,true,48,1417790),(32,false,14,2049672),(32,true,48,1155646),(3,false,24,184218),(3,true,25,184218),(5,false,3,256793),(5,true,9,182257),(9,false,3,256785),(9,true,9,181745),(17,false,10,256602),(17,true,19,171930),(33,false,10,256090),(33,true,19,139162),(6,false,3,256792),(6,true,9,182256),(10,false,3,256784),(10,true,9,181744),(18,false,10,256538),(18,true,19,167834),(34,false,10,256026),(34,true,19,135066),(12,false,24,184200),(12,true,25,184200),(20,false,10,256712),(20,true,19,180104),(36,false,10,256200),(36,true,19,147336),(24,false,10,256648),(24,true,19,176008),(40,false,10,256136),(40,true,19,143240),(48,false,24,255624),(48,true,49,107070)]) base24 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_15 : Node 1 := ⟨6,18446744073709543424,certify (ns := bank6) (rs := [(1,false,36,1455601),(1,true,45,1455230),(2,false,36,1455600),(2,true,45,1455166),(4,false,50,1458056),(4,true,51,1473736),(8,false,50,1453960),(8,true,51,1473672),(16,false,15,2053768),(16,true,52,1566344),(32,false,15,2049672),(32,true,52,1304200),(3,false,25,181950),(3,true,32,184218),(5,false,28,182257),(5,true,29,184217),(9,false,28,181745),(9,true,29,184209),(17,false,11,256721),(17,true,22,195793),(33,false,11,256209),(33,true,22,163025),(6,false,28,182256),(6,true,29,184216),(10,false,28,181744),(10,true,29,184208),(18,false,11,256720),(18,true,22,195792),(34,false,11,256208),(34,true,22,163024),(12,false,24,184200),(12,true,25,184200),(20,false,38,256712),(20,true,39,195784),(36,false,38,256200),(36,true,39,163016),(24,false,38,256648),(24,true,39,195720),(40,false,38,256136),(40,true,39,162952),(48,false,25,255624),(48,true,53,255624)]) base25 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_16 : Node 1 := ⟨6,18446744073691656192,certify (ns := bank6) (rs := [(1,false,37,1455601),(1,true,46,1455230),(2,false,37,1455600),(2,true,46,1455166),(4,false,54,1458056),(4,true,55,1446387),(8,false,54,1453960),(8,true,55,1446386),(16,false,48,1565210),(16,true,52,1421192),(32,false,16,2049672),(32,true,56,1178760),(3,false,19,181950),(3,true,22,177652),(5,false,57,182257),(5,true,58,181235),(9,false,57,181745),(9,true,58,181234),(17,false,8,256721),(17,true,26,180113),(33,false,9,256209),(33,true,27,147345),(6,false,57,182256),(6,true,58,180723),(10,false,57,181744),(10,true,58,180722),(18,false,8,256720),(18,true,26,180112),(34,false,9,256208),(34,true,27,147344),(12,false,10,256776),(12,true,19,184200),(20,false,59,195784),(20,true,60,195784),(36,false,28,256067),(36,true,61,162883),(24,false,59,195720),(24,true,60,195720),(40,false,28,256066),(40,true,61,162882),(48,false,18,255624),(48,true,62,130184)]) base19 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_17 : Node 1 := ⟨5,4294967280,certify (ns := bank6) (rs := [(1,false,38,144809),(1,true,38,144809),(2,false,38,144808),(2,true,38,144808),(4,false,17,219336),(4,true,18,146760),(8,false,17,219272),(8,true,18,142664),(16,false,17,218760),(16,true,18,109896)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_18 : Node 1 := ⟨5,4294963200,certify (ns := bank6) (rs := [(1,false,39,144809),(1,true,39,144809),(2,false,39,144808),(2,true,39,144808),(4,false,63,146760),(4,true,64,158408),(8,false,63,142664),(8,true,64,158344),(16,false,18,218760),(16,true,62,125576)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_19 : Node 1 := ⟨5,4277071872,certify (ns := bank6) (rs := [(1,false,40,144809),(1,true,47,144501),(2,false,40,144808),(2,true,47,144437),(4,false,65,146760),(4,true,66,135595),(8,false,65,142664),(8,true,66,135594),(16,false,49,217626),(16,true,53,109896)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_20 : Node 1 := ⟨6,18446744073709518848,certify (ns := bank6) (rs := [(1,false,51,1455230),(1,true,67,1473745),(2,false,51,1455166),(2,true,67,1473744),(4,false,51,1454654),(4,true,67,1473736),(8,false,51,1450558),(8,true,67,1473672),(16,false,20,2053768),(16,true,68,1566344),(32,false,20,2049672),(32,true,68,1304200),(3,false,25,181950),(3,true,32,184218),(5,false,25,181886),(5,true,32,184217),(9,false,25,181374),(9,true,32,184209),(17,false,38,256721),(17,true,39,195793),(33,false,38,256209),(33,true,39,163025),(6,false,25,181822),(6,true,32,184216),(10,false,25,181310),(10,true,32,184208),(18,false,38,256720),(18,true,39,195792),(34,false,38,256208),(34,true,39,163024),(12,false,25,180798),(12,true,32,184200),(20,false,38,256712),(20,true,39,195784),(36,false,38,256200),(36,true,39,163016),(24,false,38,256648),(24,true,39,195720),(40,false,38,256136),(40,true,39,162952),(48,false,32,255624),(48,true,69,255624)]) base32 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_21 : Node 1 := ⟨6,18446744073701195904,certify (ns := bank6) (rs := [(1,false,52,1455230),(1,true,68,1458065),(2,false,52,1455166),(2,true,68,1458064),(4,false,52,1454654),(4,true,68,1458056),(8,false,55,1473672),(8,true,70,1384352),(16,false,55,1440904),(16,true,70,1384344),(32,false,21,2049672),(32,true,71,1304200),(3,false,19,174334),(3,true,22,182258),(5,false,19,170238),(5,true,22,182257),(9,false,72,184209),(9,true,73,195857),(17,false,72,180113),(17,true,73,195793),(33,false,18,256209),(33,true,62,163025),(6,false,19,166142),(6,true,22,182256),(10,false,72,184208),(10,true,73,195856),(18,false,72,180112),(18,true,73,195792),(34,false,18,256208),(34,true,62,163024),(12,false,72,184200),(12,true,73,195848),(20,false,72,180104),(20,true,73,195784),(36,false,18,256200),(36,true,62,163016),(24,false,11,256648),(24,true,22,195720),(40,false,29,255044),(40,true,74,255044),(48,false,29,255043),(48,true,74,255043)]) base22 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_22 : Node 1 := ⟨5,4286611584,certify (ns := bank6) (rs := [(1,false,53,144501),(1,true,69,146769),(2,false,53,144437),(2,true,69,146768),(4,false,53,143925),(4,true,69,146760),(8,false,66,158344),(8,true,75,73056),(16,false,66,125576),(16,true,75,73048)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_23 : Node 1 := ⟨6,18369895542383505408,certify (ns := bank6) (rs := [(1,false,56,1455230),(1,true,71,1156085),(2,false,56,1225790),(2,true,71,1417716),(4,false,56,967230),(4,true,71,1446387),(8,false,56,705086),(8,true,71,1446386),(16,false,56,439358),(16,true,71,1417713),(32,false,56,144510),(32,true,71,1156080),(3,false,49,256794),(3,true,53,110508),(5,false,49,256737),(5,true,53,139179),(9,false,49,256673),(9,true,53,139178),(17,false,49,256602),(17,true,53,110505),(33,false,9,256209),(33,true,27,147345),(6,false,49,256232),(6,true,53,167843),(10,false,49,256168),(10,true,53,167842),(18,false,9,256720),(18,true,27,180112),(34,false,49,256026),(34,true,53,110496),(12,false,9,256776),(12,true,27,184200),(20,false,49,255592),(20,true,53,167833),(36,false,49,255521),(36,true,53,139160),(24,false,49,255080),(24,true,53,167825),(40,false,49,255009),(40,true,53,139152),(48,false,49,254490),(48,true,53,110472)]) base27 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_24 : Node 1 := ⟨5,4294962912,certify (ns := bank6) (rs := [(1,false,59,144809),(1,true,72,136885),(2,false,59,144808),(2,true,72,132789),(4,false,59,135595),(4,true,72,143925),(8,false,59,135594),(8,true,72,139829),(16,false,24,218760),(16,true,49,107061)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_25 : Node 1 := ⟨5,4294959104,certify (ns := bank6) (rs := [(1,false,60,144809),(1,true,73,144501),(2,false,60,144808),(2,true,73,144437),(4,false,76,146760),(4,true,77,158408),(8,false,76,142664),(8,true,77,158344),(16,false,25,218760),(16,true,53,218760)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_26 : Node 1 := ⟨5,4241289216,certify (ns := bank6) (rs := [(1,false,62,144501),(1,true,62,144501),(2,false,61,144808),(2,true,74,109920),(4,false,61,115624),(4,true,74,138584),(8,false,61,82856),(8,true,74,138576),(16,false,61,46504),(16,true,74,109896)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_27 : Node 1 := ⟨5,4294966272,certify (ns := bank6) (rs := [(1,false,63,144501),(1,true,63,144501),(2,false,78,146768),(2,true,79,144808),(4,false,78,146760),(4,true,79,144296),(8,false,80,158344),(8,true,81,158344),(16,false,28,218760),(16,true,61,125576)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_28 : Node 1 := ⟨5,4294950912,certify (ns := bank6) (rs := [(1,false,64,144501),(1,true,64,144501),(2,false,81,144808),(2,true,82,158416),(4,false,81,144296),(4,true,82,158408),(8,false,81,140200),(8,true,82,158344),(16,false,29,218760),(16,true,74,218760)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_29 : Node 1 := ⟨5,4294966784,certify (ns := bank6) (rs := [(1,false,83,146769),(1,true,84,144501),(2,false,83,146768),(2,true,84,144437),(4,false,83,146760),(4,true,84,143925),(8,false,59,158344),(8,true,60,158344),(16,false,30,218760),(16,true,40,125576)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_30 : Node 1 := ⟨5,4294965248,certify (ns := bank6) (rs := [(1,false,85,144501),(1,true,86,144809),(2,false,85,144437),(2,true,86,144808),(4,false,84,146760),(4,true,87,144296),(8,false,72,142664),(8,true,73,158344),(16,false,31,218760),(16,true,47,125576)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_31 : Node 1 := ⟨5,4294934528,certify (ns := bank6) (rs := [(1,false,77,144501),(1,true,88,158417),(2,false,77,144437),(2,true,88,158416),(4,false,77,143925),(4,true,88,158408),(8,false,77,139829),(8,true,88,158344),(16,false,32,218760),(16,true,69,218760)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_32 : Node 1 := ⟨6,18446744073709420544,certify (ns := bank6) (rs := [(1,false,89,1473745),(1,true,90,1455230),(2,false,89,1473744),(2,true,90,1455166),(4,false,89,1473736),(4,true,90,1454654),(8,false,89,1473672),(8,true,90,1450558),(16,false,91,1566344),(16,true,92,1566344),(32,false,33,2049672),(32,true,93,1304200),(3,false,83,184218),(3,true,84,181950),(5,false,83,184217),(5,true,84,181886),(9,false,83,184209),(9,true,84,181374),(17,false,38,256721),(17,true,39,195793),(33,false,30,256209),(33,true,40,163025),(6,false,83,184216),(6,true,84,181822),(10,false,83,184208),(10,true,84,181310),(18,false,38,256720),(18,true,39,195792),(34,false,30,256208),(34,true,40,163024),(12,false,83,184200),(12,true,84,180798),(20,false,38,256712),(20,true,39,195784),(36,false,30,256200),(36,true,40,163016),(24,false,38,256648),(24,true,39,195720),(40,false,30,256136),(40,true,40,162952),(48,false,94,255624),(48,true,95,255624)]) base83 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_33 : Node 1 := ⟨6,18446744073709027328,certify (ns := bank6) (rs := [(1,false,96,1455230),(1,true,97,1455601),(2,false,96,1455166),(2,true,97,1455600),(4,false,90,1473736),(4,true,98,1455088),(8,false,90,1473672),(8,true,98,1450992),(16,false,99,1566344),(16,true,100,1566344),(32,false,34,2049672),(32,true,101,1304200),(3,false,83,184218),(3,true,84,181950),(5,false,78,184217),(5,true,79,182257),(9,false,78,184209),(9,true,79,181745),(17,false,59,195793),(17,true,60,195793),(33,false,28,256209),(33,true,61,163025),(6,false,78,184216),(6,true,79,182256),(10,false,78,184208),(10,true,79,181744),(18,false,59,195792),(18,true,60,195792),(34,false,28,256208),(34,true,61,163024),(12,false,84,184200),(12,true,87,181232),(20,false,38,256712),(20,true,39,195784),(36,false,31,256200),(36,true,47,163016),(24,false,38,256648),(24,true,39,195720),(40,false,31,256136),(40,true,47,162952),(48,false,94,255624),(48,true,95,255624)]) base84 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_34 : Node 1 := ⟨6,18446744073692708352,certify (ns := bank6) (rs := [(1,false,91,1458065),(1,true,99,1455230),(2,false,91,1458064),(2,true,99,1455166),(4,false,91,1458056),(4,true,99,1454654),(8,false,102,1566856),(8,true,103,1450558),(16,false,102,1566344),(16,true,103,1417790),(32,false,35,2049672),(32,true,104,1155646),(3,false,59,182258),(3,true,72,174334),(5,false,59,182257),(5,true,72,170238),(9,false,10,256785),(9,true,19,184209),(17,false,10,256721),(17,true,19,180113),(33,false,24,256209),(33,true,49,144510),(6,false,59,182256),(6,true,72,166142),(10,false,10,256784),(10,true,19,184208),(18,false,10,256720),(18,true,19,180112),(34,false,24,256208),(34,true,49,144446),(12,false,10,256776),(12,true,19,184200),(20,false,10,256712),(20,true,19,180104),(36,false,24,256200),(36,true,49,143934),(24,false,59,195720),(24,true,60,195720),(40,false,30,256136),(40,true,40,162952),(48,false,30,255624),(48,true,40,130184)]) base59 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_35 : Node 1 := ⟨6,18446744073675997184,certify (ns := bank6) (rs := [(1,false,92,1458065),(1,true,100,1455230),(2,false,92,1458064),(2,true,100,1455166),(4,false,92,1458056),(4,true,100,1454654),(8,false,105,1473672),(8,true,106,1566856),(16,false,105,1440904),(16,true,106,1566344),(32,false,36,2049672),(32,true,107,2049672),(3,false,60,182258),(3,true,73,181950),(5,false,60,182257),(5,true,73,181886),(9,false,63,184209),(9,true,64,195857),(17,false,63,180113),(17,true,64,195793),(33,false,25,256209),(33,true,53,256209),(6,false,60,182256),(6,true,73,181822),(10,false,63,184208),(10,true,64,195856),(18,false,63,180112),(18,true,64,195792),(34,false,25,256208),(34,true,53,256208),(12,false,63,184200),(12,true,64,195848),(20,false,63,180104),(20,true,64,195784),(36,false,25,256200),(36,true,53,256200),(24,false,59,195720),(24,true,60,195720),(40,false,94,256136),(40,true,95,256136),(48,false,94,255624),(48,true,95,255624)]) base60 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_36 : Node 1 := ⟨6,18446461494909468672,certify (ns := bank6) (rs := [(1,false,93,1458065),(1,true,101,1455230),(2,false,93,1458064),(2,true,101,1455166),(4,false,93,1458056),(4,true,101,1454654),(8,false,108,1473672),(8,true,109,1380852),(16,false,108,1440904),(16,true,109,1380851),(32,false,104,2040355),(32,true,107,1178760),(3,false,40,182258),(3,true,47,181950),(5,false,40,182257),(5,true,47,181886),(9,false,110,184209),(9,true,111,173044),(17,false,110,180113),(17,true,111,173043),(33,false,18,256209),(33,true,62,163025),(6,false,40,182256),(6,true,47,181822),(10,false,110,184208),(10,true,111,172532),(18,false,110,180112),(18,true,111,172531),(34,false,18,256208),(34,true,62,163024),(12,false,110,184200),(12,true,111,168436),(20,false,110,180104),(20,true,111,168435),(36,false,18,256200),(36,true,62,163016),(24,false,30,256648),(24,true,40,195720),(40,false,112,256136),(40,true,113,256136),(48,false,112,255624),(48,true,113,255624)]) base40 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_37 : Node 1 := ⟨5,4294967040,certify (ns := bank6) (rs := [(1,false,94,146769),(1,true,94,146769),(2,false,94,146768),(2,true,94,146768),(4,false,94,146760),(4,true,94,146760),(8,false,38,219272),(8,true,39,158344),(16,false,38,218760),(16,true,39,125576)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_38 : Node 1 := ⟨5,4278190080,certify (ns := bank6) (rs := [(1,false,95,146769),(1,true,95,146769),(2,false,95,146768),(2,true,95,146768),(4,false,95,146760),(4,true,95,146760),(8,false,114,158344),(8,true,115,219272),(16,false,114,125576),(16,true,115,218760)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_39 : Node 1 := ⟨6,18446744073707454464,certify (ns := bank6) (rs := [(1,false,116,1455601),(1,true,117,1455230),(2,false,116,1455600),(2,true,117,1455166),(4,false,118,1458056),(4,true,119,1458056),(8,false,96,1473672),(8,true,120,1453960),(16,false,121,1440904),(16,true,122,1566344),(32,false,41,2049672),(32,true,123,1304200),(3,false,85,181950),(3,true,86,182258),(5,false,78,184217),(5,true,79,182257),(9,false,84,184209),(9,true,87,181745),(17,false,80,195793),(17,true,81,195793),(33,false,31,256209),(33,true,47,163025),(6,false,78,184216),(6,true,79,182256),(10,false,84,184208),(10,true,87,181744),(18,false,80,195792),(18,true,81,195792),(34,false,31,256208),(34,true,47,163024),(12,false,63,184200),(12,true,64,195848),(20,false,59,195784),(20,true,60,195784),(36,false,18,256200),(36,true,62,163016),(24,false,38,256648),(24,true,39,195720),(40,false,25,256136),(40,true,53,256136),(48,false,94,255624),(48,true,95,255624)]) base85 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_40 : Node 1 := ⟨6,18446744073701163008,certify (ns := bank6) (rs := [(1,false,119,1455230),(1,true,124,1458065),(2,false,119,1455166),(2,true,124,1458064),(4,false,119,1454654),(4,true,124,1458056),(8,false,97,1473672),(8,true,125,1473672),(16,false,126,1440904),(16,true,127,1566344),(32,false,42,2049672),(32,true,128,1304200),(3,false,85,181950),(3,true,86,182258),(5,false,85,181886),(5,true,86,182257),(9,false,63,184209),(9,true,64,195857),(17,false,72,180113),(17,true,73,195793),(33,false,18,256209),(33,true,62,163025),(6,false,85,181822),(6,true,86,182256),(10,false,63,184208),(10,true,64,195856),(18,false,72,180112),(18,true,73,195792),(34,false,18,256208),(34,true,62,163024),(12,false,63,184200),(12,true,64,195848),(20,false,72,180104),(20,true,73,195784),(36,false,18,256200),(36,true,62,163016),(24,false,38,256648),(24,true,39,195720),(40,false,32,256136),(40,true,69,256136),(48,false,94,255624),(48,true,95,255624)]) base86 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_41 : Node 1 := ⟨6,18446744073353035776,certify (ns := bank6) (rs := [(1,false,120,1455230),(1,true,125,1450995),(2,false,120,1451582),(2,true,125,1454578),(4,false,120,1447486),(4,true,125,1454577),(8,false,120,1442942),(8,true,125,1450992),(16,false,129,1417790),(16,true,130,1566344),(32,false,43,2049672),(32,true,131,2049672),(3,false,76,184218),(3,true,77,195866),(5,false,76,184217),(5,true,77,195865),(9,false,84,184209),(9,true,87,181745),(17,false,72,180113),(17,true,73,195793),(33,false,29,256139),(33,true,74,256139),(6,false,84,184216),(6,true,87,182256),(10,false,76,184208),(10,true,77,195856),(18,false,72,176024),(18,true,73,195736),(34,false,29,256194),(34,true,74,256194),(12,false,76,184200),(12,true,77,195848),(20,false,72,171928),(20,true,73,195672),(36,false,29,256193),(36,true,74,256193),(24,false,72,167825),(24,true,73,195601),(40,false,29,256136),(40,true,74,256136),(48,false,94,255624),(48,true,95,255624)]) base87 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_42 : Node 1 := ⟨6,18446744073708537984,certify (ns := bank6) (rs := [(1,false,121,1455230),(1,true,126,1455601),(2,false,121,1455166),(2,true,126,1455600),(4,false,103,1473736),(4,true,132,1429384),(8,false,103,1473672),(8,true,132,1396616),(16,false,99,1421192),(16,true,129,1375258),(32,false,44,2049672),(32,true,133,1304200),(3,false,59,177652),(3,true,72,181950),(5,false,57,181235),(5,true,58,182257),(9,false,57,181234),(9,true,58,181745),(17,false,80,195793),(17,true,81,195793),(33,false,28,256209),(33,true,61,163025),(6,false,57,180723),(6,true,58,182256),(10,false,57,180722),(10,true,58,181744),(18,false,80,195792),(18,true,81,195792),(34,false,28,256208),(34,true,61,163024),(12,false,72,184200),(12,true,73,195848),(20,false,11,256712),(20,true,22,195784),(36,false,31,255752),(36,true,47,130312),(24,false,11,256648),(24,true,22,195720),(40,false,31,255240),(40,true,47,97544),(48,false,25,254490),(48,true,53,254490)]) base72 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_43 : Node 1 := ⟨6,18446744073575333888,certify (ns := bank6) (rs := [(1,false,122,1455230),(1,true,127,1455601),(2,false,122,1455166),(2,true,127,1455600),(4,false,100,1458056),(4,true,130,1455088),(8,false,134,1453960),(8,true,135,1566856),(16,false,134,1421192),(16,true,135,1566344),(32,false,45,2049672),(32,true,136,2049672),(3,false,60,182258),(3,true,73,181950),(5,false,81,182257),(5,true,82,195865),(9,false,76,184209),(9,true,77,195857),(17,false,76,180113),(17,true,77,195793),(33,false,29,256209),(33,true,74,256209),(6,false,81,182256),(6,true,82,195864),(10,false,76,184208),(10,true,77,195856),(18,false,76,180112),(18,true,77,195792),(34,false,29,256208),(34,true,74,256208),(12,false,63,184200),(12,true,64,195848),(20,false,63,180104),(20,true,64,195784),(36,false,32,256200),(36,true,69,256200),(24,false,72,176008),(24,true,73,195720),(40,false,94,256136),(40,true,95,256136),(48,false,94,255624),(48,true,95,255624)]) base73 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_44 : Node 1 := ⟨6,18444766022209634304,certify (ns := bank6) (rs := [(1,false,123,1455230),(1,true,128,1455601),(2,false,123,1455166),(2,true,128,1455600),(4,false,101,1458056),(4,true,131,1168368),(8,false,137,1224584),(8,true,138,1408264),(16,false,137,962440),(16,true,138,1408200),(32,false,133,671624),(32,true,136,1178760),(3,false,40,182258),(3,true,47,181950),(5,false,61,182257),(5,true,74,147369),(9,false,139,153073),(9,true,140,176033),(17,false,139,120305),(17,true,140,176025),(33,false,49,255075),(33,true,53,147345),(6,false,61,182256),(6,true,74,147368),(10,false,139,153072),(10,true,140,176032),(18,false,139,120304),(18,true,140,176024),(34,false,49,255011),(34,true,53,147344),(12,false,141,184200),(12,true,142,256580),(20,false,141,180104),(20,true,142,256579),(36,false,18,256200),(36,true,62,163016),(24,false,31,256648),(24,true,47,195720),(40,false,143,256136),(40,true,144,256136),(48,false,143,255624),(48,true,144,255624)]) base47 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_45 : Node 1 := ⟨6,18444773718807316616,certify (ns := bank6) (rs := [(1,false,145,444094),(1,true,146,1455601),(2,false,145,181950),(2,true,146,1455600),(4,false,104,1473736),(4,true,133,822078),(8,false,104,1473672),(8,true,133,559934),(16,false,104,884040),(16,true,133,1345214),(32,false,104,883976),(32,true,133,1083070),(3,false,24,256794),(3,true,49,181950),(5,false,147,256793),(5,true,148,121329),(9,false,147,256785),(9,true,148,88561),(17,false,147,255657),(17,true,148,177649),(33,false,147,255649),(33,true,148,144881),(6,false,147,256792),(6,true,148,121328),(10,false,147,256784),(10,true,148,88560),(18,false,147,255656),(18,true,148,177648),(34,false,147,255648),(34,true,148,144880),(12,false,49,256776),(12,true,53,36780),(20,false,9,254808),(20,true,27,57240),(36,false,9,254744),(36,true,27,53144),(24,false,9,254800),(24,true,27,57232),(40,false,9,254736),(40,true,27,53136),(48,false,49,255624),(48,true,53,36762)]) base49 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_46 : Node 1 := ⟨6,18446744073422241792,certify (ns := bank6) (rs := [(1,false,105,1455601),(1,true,134,1447614),(2,false,105,1455600),(2,true,134,1443518),(4,false,105,1446387),(4,true,134,1454654),(8,false,105,1446386),(8,true,134,1450558),(16,false,149,1566344),(16,true,150,1566344),(32,false,50,2049672),(32,true,151,2049672),(3,false,76,184218),(3,true,77,195866),(5,false,84,184217),(5,true,87,182257),(9,false,84,184209),(9,true,87,181745),(17,false,80,195793),(17,true,81,195793),(33,false,25,256090),(33,true,53,256090),(6,false,84,184216),(6,true,87,182256),(10,false,84,184208),(10,true,87,181744),(18,false,80,195792),(18,true,81,195792),(34,false,25,256026),(34,true,53,256026),(12,false,76,184200),(12,true,77,195848),(20,false,80,195651),(20,true,81,195651),(36,false,25,256200),(36,true,53,256200),(24,false,80,195650),(24,true,81,195650),(40,false,25,256136),(40,true,53,256136),(48,false,94,255624),(48,true,95,255624)]) base76 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_47 : Node 1 := ⟨6,18446744073172680704,certify (ns := bank6) (rs := [(1,false,106,1455601),(1,true,135,1455230),(2,false,106,1455600),(2,true,135,1455166),(4,false,150,1458056),(4,true,152,1566920),(8,false,150,1453960),(8,true,152,1566856),(16,false,150,1421192),(16,true,152,1566344),(32,false,51,2049672),(32,true,153,2049672),(3,false,77,181950),(3,true,88,195866),(5,false,81,182257),(5,true,82,195865),(9,false,81,181745),(9,true,82,195857),(17,false,81,177649),(17,true,82,195793),(33,false,32,256209),(33,true,69,256209),(6,false,81,182256),(6,true,82,195864),(10,false,81,181744),(10,true,82,195856),(18,false,81,177648),(18,true,82,195792),(34,false,32,256208),(34,true,69,256208),(12,false,76,184200),(12,true,77,195848),(20,false,76,180104),(20,true,77,195784),(36,false,94,256200),(36,true,95,256200),(24,false,76,176008),(24,true,77,195720),(40,false,94,256136),(40,true,95,256136),(48,false,94,255624),(48,true,95,255624)]) base77 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_48 : Node 1 := ⟨6,18446708893095616512,certify (ns := bank6) (rs := [(1,false,107,1455601),(1,true,136,1455230),(2,false,107,1455600),(2,true,136,1455166),(4,false,151,1458056),(4,true,153,1473736),(8,false,151,1453960),(8,true,153,1473672),(16,false,154,1566344),(16,true,155,884040),(32,false,154,1304200),(32,true,155,883976),(3,false,53,181950),(3,true,69,184218),(5,false,61,121329),(5,true,74,184217),(9,false,61,88561),(9,true,74,184209),(17,false,148,195793),(17,true,156,110505),(33,false,148,163025),(33,true,156,110497),(6,false,61,121328),(6,true,74,184216),(10,false,61,88560),(10,true,74,184208),(18,false,148,195792),(18,true,156,110504),(34,false,148,163024),(34,true,156,110496),(12,false,49,254508),(12,true,53,184200),(20,false,157,195784),(20,true,158,256712),(36,false,157,163016),(36,true,158,256200),(24,false,157,195720),(24,true,158,256648),(40,false,157,162952),(40,true,158,256136),(48,false,25,255624),(48,true,53,255624)]) base53 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_49 : Node 1 := ⟨6,18446443834019676160,certify (ns := bank6) (rs := [(1,false,108,1455601),(1,true,137,1218238),(2,false,108,1455600),(2,true,137,1214142),(4,false,108,1217011),(4,true,137,1454654),(8,false,108,1217010),(8,true,137,1450558),(16,false,145,1566344),(16,true,154,1347482),(32,false,145,1303066),(32,true,154,1159048),(3,false,65,155546),(3,true,66,144885),(5,false,159,184217),(5,true,160,181886),(9,false,159,184209),(9,true,160,181374),(17,false,161,256721),(17,true,162,171930),(33,false,28,256209),(33,true,61,163025),(6,false,159,184216),(6,true,160,181822),(10,false,159,184208),(10,true,160,181310),(18,false,161,256720),(18,true,162,167834),(34,false,28,256208),(34,true,61,163024),(12,false,65,184200),(12,true,66,168436),(20,false,28,256579),(20,true,61,195651),(36,false,161,256067),(36,true,162,147336),(24,false,28,256578),(24,true,61,195650),(40,false,161,256066),(40,true,162,143240),(48,false,112,255624),(48,true,113,255624)]) base65 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_50 : Node 1 := ⟨6,18446743526109642880,certify (ns := bank6) (rs := [(1,false,154,1455230),(1,true,163,1458065),(2,false,154,1455166),(2,true,163,1458064),(4,false,154,1454654),(4,true,163,1458056),(8,false,109,1566856),(8,true,138,1450558),(16,false,109,1566344),(16,true,138,1417790),(32,false,146,2049672),(32,true,155,2040355),(3,false,65,176035),(3,true,66,182258),(5,false,65,171939),(5,true,66,182257),(9,false,164,195857),(9,true,165,184209),(17,false,164,195793),(17,true,165,180113),(33,false,143,256209),(33,true,144,256209),(6,false,65,167843),(6,true,66,182256),(10,false,164,195856),(10,true,165,184208),(18,false,164,195792),(18,true,165,180112),(34,false,143,256208),(34,true,144,256208),(12,false,164,195848),(12,true,165,184200),(20,false,164,195784),(20,true,165,180104),(36,false,143,256200),(36,true,144,256200),(24,false,66,195720),(24,true,75,73640),(40,false,29,255044),(40,true,74,255044),(48,false,29,255043),(48,true,74,255043)]) base66 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_51 : Node 1 := ⟨5,4278123520,certify (ns := bank6) (rs := [(1,false,110,144501),(1,true,141,144501),(2,false,166,146768),(2,true,167,140853),(4,false,166,146760),(4,true,167,136757),(8,false,161,72104),(8,true,164,139829),(16,false,147,218200),(16,true,148,107432)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_52 : Node 1 := ⟨5,4290805888,certify (ns := bank6) (rs := [(1,false,162,144501),(1,true,165,144501),(2,false,168,144437),(2,true,169,146768),(4,false,168,143925),(4,true,169,146760),(8,false,111,158344),(8,true,142,72104),(16,false,148,125576),(16,true,156,73048)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_53 : Node 1 := ⟨5,4278124032,certify (ns := bank6) (rs := [(1,false,112,146769),(1,true,143,144501),(2,false,112,146768),(2,true,143,144437),(4,false,112,146760),(4,true,143,143925),(8,false,170,219272),(8,true,171,139829),(16,false,170,218760),(16,true,171,107061)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_54 : Node 1 := ⟨5,4261412864,certify (ns := bank6) (rs := [(1,false,113,146769),(1,true,144,144501),(2,false,113,146768),(2,true,144,144437),(4,false,113,146760),(4,true,144,143925),(8,false,172,158344),(8,true,173,219272),(16,false,172,125576),(16,true,173,218760)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_55 : Node 1 := ⟨5,4293918720,certify (ns := bank6) (rs := [(1,false,114,144809),(1,true,114,144809),(2,false,114,144808),(2,true,114,144808),(4,false,174,158408),(4,true,175,146760),(8,false,174,158344),(8,true,175,142664),(16,false,176,218760),(16,true,177,218760)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_56 : Node 1 := ⟨5,4026531840,certify (ns := bank6) (rs := [(1,false,115,144809),(1,true,115,144809),(2,false,115,144808),(2,true,115,144808),(4,false,177,146760),(4,true,178,219336),(8,false,177,142664),(8,true,178,219272),(16,false,177,109896),(16,true,178,218760)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_57 : Node 1 := ⟨6,18446744071562067968,certify (ns := bank6) (rs := [(1,false,152,1455230),(1,true,179,1566929),(2,false,152,1455166),(2,true,179,1566928),(4,false,152,1454654),(4,true,179,1566920),(8,false,152,1450558),(8,true,179,1566856),(16,false,152,1417790),(16,true,179,1566344),(32,false,67,2049672),(32,true,180,2049672),(3,false,77,181950),(3,true,88,195866),(5,false,77,181886),(5,true,88,195865),(9,false,77,181374),(9,true,88,195857),(17,false,77,177278),(17,true,88,195793),(33,false,94,256209),(33,true,95,256209),(6,false,77,181822),(6,true,88,195864),(10,false,77,181310),(10,true,88,195856),(18,false,77,177214),(18,true,88,195792),(34,false,94,256208),(34,true,95,256208),(12,false,77,180798),(12,true,88,195848),(20,false,77,176702),(20,true,88,195784),(36,false,94,256200),(36,true,95,256200),(24,false,77,172606),(24,true,88,195720),(40,false,94,256136),(40,true,95,256136),(48,false,94,255624),(48,true,95,255624)]) base88 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_58 : Node 1 := ⟨6,18446603338368712704,certify (ns := bank6) (rs := [(1,false,153,1455230),(1,true,180,1473745),(2,false,153,1455166),(2,true,180,1473744),(4,false,153,1454654),(4,true,180,1473736),(8,false,153,1450558),(8,true,180,1473672),(16,false,163,1566344),(16,true,181,2053768),(32,false,163,1304200),(32,true,181,2049672),(3,false,53,181950),(3,true,69,184218),(5,false,53,181886),(5,true,69,184217),(9,false,53,181374),(9,true,69,184209),(17,false,182,195793),(17,true,183,256721),(33,false,182,163025),(33,true,183,256209),(6,false,53,181822),(6,true,69,184216),(10,false,53,181310),(10,true,69,184208),(18,false,182,195792),(18,true,183,256720),(34,false,182,163024),(34,true,183,256208),(12,false,53,180798),(12,true,69,184200),(20,false,182,195784),(20,true,183,256712),(36,false,182,163016),(36,true,183,256200),(24,false,182,195720),(24,true,183,256648),(40,false,182,162952),(40,true,183,256136),(48,false,32,255624),(48,true,69,255624)]) base69 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_59 : Node 1 := ⟨6,16909538860369756160,certify (ns := bank6) (rs := [(1,false,155,1455230),(1,true,181,860076),(2,false,155,874558),(2,true,181,1445786),(4,false,155,841790),(4,true,181,1445785),(8,false,155,579646),(8,true,181,1445777),(16,false,155,1324158),(16,true,181,860072),(32,false,155,1062014),(32,true,181,860064),(3,false,184,121022),(3,true,185,255842),(5,false,184,120958),(5,true,185,255841),(9,false,184,88190),(9,true,185,255329),(17,false,66,195793),(17,true,75,110505),(33,false,66,163025),(33,true,75,110497),(6,false,66,130400),(6,true,75,184216),(10,false,66,97632),(10,true,75,184208),(18,false,184,177214),(18,true,185,256720),(34,false,184,144446),(34,true,185,256208),(12,false,66,64864),(12,true,75,184200),(20,false,184,176702),(20,true,185,256712),(36,false,184,143934),(36,true,185,256200),(24,false,184,172606),(24,true,185,256648),(40,false,184,139838),(40,true,185,256136),(48,false,66,31953),(48,true,75,255624)]) base75 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_60 : Node 1 := ⟨5,4293953664,certify (ns := bank6) (rs := [(1,false,157,144501),(1,true,182,144809),(2,false,157,144437),(2,true,182,144808),(4,false,171,158408),(4,true,186,118088),(8,false,171,158344),(8,true,186,85320),(16,false,143,109896),(16,true,184,59930)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_61 : Node 1 := ⟨5,4160749568,certify (ns := bank6) (rs := [(1,false,158,144501),(1,true,183,144809),(2,false,158,144437),(2,true,183,144808),(4,false,144,146760),(4,true,185,144296),(8,false,187,142664),(8,true,188,219272),(16,false,187,109896),(16,true,188,218760)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_62 : Node 1 := ⟨5,4007657472,certify (ns := bank6) (rs := [(1,false,172,144809),(1,true,187,136885),(2,false,172,144808),(2,true,187,132789),(4,false,172,135595),(4,true,187,143925),(8,false,172,135594),(8,true,187,139829),(16,false,189,218760),(16,true,190,218760)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_63 : Node 1 := ⟨5,3758096384,certify (ns := bank6) (rs := [(1,false,173,144809),(1,true,188,144501),(2,false,173,144808),(2,true,188,144437),(4,false,190,146760),(4,true,191,219336),(8,false,190,142664),(8,true,191,219272),(16,false,190,109896),(16,true,191,218760)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_64 : Node 1 := ⟨5,4294705152,certify (ns := bank6) (rs := [(1,false,174,144501),(1,true,174,144501),(2,false,192,158416),(2,true,193,144808),(4,false,192,158408),(4,true,193,144296),(8,false,192,158344),(8,true,193,140200),(16,false,194,218760),(16,true,195,218760)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_65 : Node 1 := ⟨5,4290772992,certify (ns := bank6) (rs := [(1,false,175,144501),(1,true,175,144501),(2,false,196,144808),(2,true,197,146768),(4,false,196,144296),(4,true,197,146760),(8,false,193,158344),(8,true,198,142664),(16,false,199,125576),(16,true,200,218760)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_66 : Node 1 := ⟨5,4244438016,certify (ns := bank6) (rs := [(1,false,176,144501),(1,true,176,144501),(2,false,194,146768),(2,true,199,83880),(4,false,194,146760),(4,true,199,51112),(8,false,194,73056),(8,true,199,140200),(16,false,194,73048),(16,true,199,107432)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_67 : Node 1 := ⟨5,4227858432,certify (ns := bank6) (rs := [(1,false,177,144501),(1,true,177,144501),(2,false,195,146768),(2,true,200,144808),(4,false,195,146760),(4,true,200,144296),(8,false,201,158344),(8,true,202,219272),(16,false,201,125576),(16,true,202,218760)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_68 : Node 1 := ⟨5,3221225472,certify (ns := bank6) (rs := [(1,false,178,144501),(1,true,178,144501),(2,false,202,144808),(2,true,203,219344),(4,false,202,144296),(4,true,203,219336),(8,false,202,140200),(8,true,203,219272),(16,false,202,107432),(16,true,203,218760)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_69 : Node 1 := ⟨5,4294836224,certify (ns := bank6) (rs := [(1,false,204,158417),(1,true,205,144501),(2,false,204,158416),(2,true,205,144437),(4,false,204,158408),(4,true,205,143925),(8,false,204,158344),(8,true,205,139829),(16,false,112,218760),(16,true,113,218760)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_70 : Node 1 := ⟨5,4294443008,certify (ns := bank6) (rs := [(1,false,206,144501),(1,true,207,144809),(2,false,206,144437),(2,true,207,144808),(4,false,205,158408),(4,true,208,144296),(8,false,205,158344),(8,true,208,140200),(16,false,143,218760),(16,true,144,218760)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_71 : Node 1 := ⟨5,4292870144,certify (ns := bank6) (rs := [(1,false,209,144809),(1,true,210,144501),(2,false,209,144808),(2,true,210,144437),(4,false,211,146760),(4,true,212,146760),(8,false,206,158344),(8,true,213,142664),(16,false,157,125576),(16,true,158,218760)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_72 : Node 1 := ⟨5,4286578688,certify (ns := bank6) (rs := [(1,false,212,144501),(1,true,214,146769),(2,false,212,144437),(2,true,214,146768),(4,false,212,143925),(4,true,214,146760),(8,false,207,158344),(8,true,215,158344),(16,false,182,125576),(16,true,183,218760)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_73 : Node 1 := ⟨5,3938451456,certify (ns := bank6) (rs := [(1,false,213,144501),(1,true,215,140203),(2,false,213,140853),(2,true,215,143786),(4,false,213,136757),(4,true,215,143785),(8,false,213,132213),(8,true,215,140200),(16,false,184,107061),(16,true,185,218760)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_74 : Node 1 := ⟨5,2147483648,certify (ns := bank6) (rs := [(1,false,191,144501),(1,true,216,219345),(2,false,191,144437),(2,true,216,219344),(4,false,191,143925),(4,true,216,219336),(8,false,191,139829),(8,true,216,219272),(16,false,191,107061),(16,true,216,218760)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_75 : Node 1 := ⟨6,18446744065119617024,certify (ns := bank6) (rs := [(1,false,217,1566929),(1,true,218,1455230),(2,false,217,1566928),(2,true,218,1455166),(4,false,217,1566920),(4,true,218,1454654),(8,false,217,1566856),(8,true,218,1450558),(16,false,217,1566344),(16,true,218,1417790),(32,false,219,2049672),(32,true,220,2049672),(3,false,204,195866),(3,true,205,181950),(5,false,204,195865),(5,true,205,181886),(9,false,204,195857),(9,true,205,181374),(17,false,204,195793),(17,true,205,177278),(33,false,94,256209),(33,true,95,256209),(6,false,204,195864),(6,true,205,181822),(10,false,204,195856),(10,true,205,181310),(18,false,204,195792),(18,true,205,177214),(34,false,94,256208),(34,true,95,256208),(12,false,204,195848),(12,true,205,180798),(20,false,204,195784),(20,true,205,176702),(36,false,94,256200),(36,true,95,256200),(24,false,204,195720),(24,true,205,172606),(40,false,94,256136),(40,true,95,256136),(48,false,94,255624),(48,true,95,255624)]) base204 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_76 : Node 1 := ⟨6,18446744039349813248,certify (ns := bank6) (rs := [(1,false,221,1455230),(1,true,222,1455601),(2,false,221,1455166),(2,true,222,1455600),(4,false,218,1566920),(4,true,223,1455088),(8,false,218,1566856),(8,true,223,1450992),(16,false,218,1566344),(16,true,223,1418224),(32,false,224,2049672),(32,true,225,2049672),(3,false,204,195866),(3,true,205,181950),(5,false,192,195865),(5,true,193,182257),(9,false,192,195857),(9,true,193,181745),(17,false,192,195793),(17,true,193,177649),(33,false,112,256209),(33,true,113,256209),(6,false,192,195864),(6,true,193,182256),(10,false,192,195856),(10,true,193,181744),(18,false,192,195792),(18,true,193,177648),(34,false,112,256208),(34,true,113,256208),(12,false,205,195848),(12,true,208,181232),(20,false,205,195784),(20,true,208,177136),(36,false,94,256200),(36,true,95,256200),(24,false,205,195720),(24,true,208,173040),(40,false,94,256136),(40,true,95,256136),(48,false,94,255624),(48,true,95,255624)]) base205 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_77 : Node 1 := ⟨6,18446462594437742592,certify (ns := bank6) (rs := [(1,false,219,1473745),(1,true,224,1455230),(2,false,219,1473744),(2,true,224,1455166),(4,false,219,1473736),(4,true,224,1454654),(8,false,219,1473672),(8,true,224,1450558),(16,false,226,2053768),(16,true,227,1417790),(32,false,226,2049672),(32,true,227,1155646),(3,false,112,184218),(3,true,143,181950),(5,false,112,184217),(5,true,143,181886),(9,false,112,184209),(9,true,143,181374),(17,false,30,256721),(17,true,40,195793),(33,false,30,256209),(33,true,40,163025),(6,false,112,184216),(6,true,143,181822),(10,false,112,184208),(10,true,143,181310),(18,false,30,256720),(18,true,40,195792),(34,false,30,256208),(34,true,40,163024),(12,false,112,184200),(12,true,143,180798),(20,false,30,256712),(20,true,40,195784),(36,false,30,256200),(36,true,40,163016),(24,false,30,256648),(24,true,40,195720),(40,false,30,256136),(40,true,40,162952),(48,false,112,255624),(48,true,113,255624)]) base112 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_78 : Node 1 := ⟨6,18446181123756130304,certify (ns := bank6) (rs := [(1,false,220,1473745),(1,true,225,1455230),(2,false,220,1473744),(2,true,225,1455166),(4,false,220,1473736),(4,true,225,1454654),(8,false,220,1473672),(8,true,225,1450558),(16,false,228,1566344),(16,true,229,2053768),(32,false,228,1304200),(32,true,229,2049672),(3,false,113,184218),(3,true,144,181950),(5,false,113,184217),(5,true,144,181886),(9,false,113,184209),(9,true,144,181374),(17,false,114,195793),(17,true,115,256721),(33,false,114,163025),(33,true,115,256209),(6,false,113,184216),(6,true,144,181822),(10,false,113,184208),(10,true,144,181310),(18,false,114,195792),(18,true,115,256720),(34,false,114,163024),(34,true,115,256208),(12,false,113,184200),(12,true,144,180798),(20,false,114,195784),(20,true,115,256712),(36,false,114,163016),(36,true,115,256200),(24,false,114,195720),(24,true,115,256648),(40,false,114,162952),(40,true,115,256136),(48,false,112,255624),(48,true,113,255624)]) base113 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_79 : Node 1 := ⟨6,18446743936270598144,certify (ns := bank6) (rs := [(1,false,230,1455601),(1,true,231,1455230),(2,false,230,1455600),(2,true,231,1455166),(4,false,232,1458056),(4,true,233,1458056),(8,false,221,1566856),(8,true,234,1453960),(16,false,221,1566344),(16,true,234,1421192),(32,false,235,2049672),(32,true,236,2049672),(3,false,206,181950),(3,true,207,182258),(5,false,192,195865),(5,true,193,182257),(9,false,205,195857),(9,true,208,181745),(17,false,205,195793),(17,true,208,177649),(33,false,194,256209),(33,true,195,256209),(6,false,192,195864),(6,true,193,182256),(10,false,205,195856),(10,true,208,181744),(18,false,205,195792),(18,true,208,177648),(34,false,194,256208),(34,true,195,256208),(12,false,174,195848),(12,true,175,184200),(20,false,174,195784),(20,true,175,180104),(36,false,112,256200),(36,true,113,256200),(24,false,206,195720),(24,true,213,176008),(40,false,94,256136),(40,true,95,256136),(48,false,94,255624),(48,true,95,255624)]) base206 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_80 : Node 1 := ⟨6,18446743523953737728,certify (ns := bank6) (rs := [(1,false,233,1455230),(1,true,237,1458065),(2,false,233,1455166),(2,true,237,1458064),(4,false,233,1454654),(4,true,237,1458056),(8,false,222,1566856),(8,true,238,1473672),(16,false,222,1566344),(16,true,238,1440904),(32,false,239,2049672),(32,true,240,2049672),(3,false,206,181950),(3,true,207,182258),(5,false,206,181886),(5,true,207,182257),(9,false,174,195857),(9,true,175,184209),(17,false,174,195793),(17,true,175,180113),(33,false,143,256209),(33,true,144,256209),(6,false,206,181822),(6,true,207,182256),(10,false,174,195856),(10,true,175,184208),(18,false,174,195792),(18,true,175,180112),(34,false,143,256208),(34,true,144,256208),(12,false,174,195848),(12,true,175,184200),(20,false,174,195784),(20,true,175,180104),(36,false,143,256200),(36,true,144,256200),(24,false,207,195720),(24,true,215,195720),(40,false,94,256136),(40,true,95,256136),(48,false,94,255624),(48,true,95,255624)]) base207 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_81 : Node 1 := ⟨6,18446720709087461376,certify (ns := bank6) (rs := [(1,false,234,1455230),(1,true,238,1450995),(2,false,234,1451582),(2,true,238,1454578),(4,false,234,1447486),(4,true,238,1454577),(8,false,234,1442942),(8,true,238,1450992),(16,false,223,1566344),(16,true,241,1421192),(32,false,242,1304200),(32,true,243,2049672),(3,false,211,184218),(3,true,212,184218),(5,false,211,184217),(5,true,212,184217),(9,false,205,195857),(9,true,208,181745),(17,false,193,195723),(17,true,198,176011),(33,false,143,256209),(33,true,144,256209),(6,false,205,195864),(6,true,208,182256),(10,false,211,184208),(10,true,212,184208),(18,false,193,195778),(18,true,198,180098),(34,false,143,256152),(34,true,144,256152),(12,false,211,184200),(12,true,212,184200),(20,false,193,195777),(20,true,198,180097),(36,false,143,256088),(36,true,144,256088),(24,false,193,195720),(24,true,198,176008),(40,false,143,256017),(40,true,144,256017),(48,false,94,255624),(48,true,95,255624)]) base208 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_82 : Node 1 := ⟨6,18444773718807281664,certify (ns := bank6) (rs := [(1,false,235,1455230),(1,true,239,1455601),(2,false,235,1455166),(2,true,239,1455600),(4,false,224,1473736),(4,true,242,967664),(8,false,224,1473672),(8,true,242,705520),(16,false,244,884040),(16,true,245,1421192),(32,false,244,883976),(32,true,245,1159048),(3,false,112,184218),(3,true,143,181950),(5,false,194,184217),(5,true,199,121329),(9,false,194,184209),(9,true,199,88561),(17,false,147,255657),(17,true,148,177649),(33,false,147,255649),(33,true,148,144881),(6,false,194,184216),(6,true,199,121328),(10,false,194,184208),(10,true,199,88560),(18,false,147,255656),(18,true,148,177648),(34,false,147,255648),(34,true,148,144880),(12,false,143,184200),(12,true,184,64556),(20,false,31,256712),(20,true,47,195784),(36,false,31,256200),(36,true,47,163016),(24,false,31,256648),(24,true,47,195720),(40,false,31,256136),(40,true,47,162952),(48,false,143,255624),(48,true,144,255624)]) base143 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_83 : Node 1 := ⟨6,18444492273895866368,certify (ns := bank6) (rs := [(1,false,236,1455230),(1,true,240,1455601),(2,false,236,1455166),(2,true,240,1455600),(4,false,225,1473736),(4,true,243,1455088),(8,false,225,1473672),(8,true,243,1450992),(16,false,246,1566344),(16,true,247,2053768),(32,false,246,1304200),(32,true,247,2049672),(3,false,113,184218),(3,true,144,181950),(5,false,195,184217),(5,true,200,182257),(9,false,195,184209),(9,true,200,181745),(17,false,172,195793),(17,true,173,256721),(33,false,172,163025),(33,true,173,256209),(6,false,195,184216),(6,true,200,182256),(10,false,195,184208),(10,true,200,181744),(18,false,172,195792),(18,true,173,256720),(34,false,172,163024),(34,true,173,256208),(12,false,144,184200),(12,true,185,181232),(20,false,114,195784),(20,true,115,256712),(36,false,114,163016),(36,true,115,256200),(24,false,114,195720),(24,true,115,256648),(40,false,114,162952),(40,true,115,256136),(48,false,143,255624),(48,true,144,255624)]) base144 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_84 : Node 1 := ⟨6,18374403900871474688,certify (ns := bank6) (rs := [(1,false,226,1458065),(1,true,244,579838),(2,false,226,1458064),(2,true,244,547070),(4,false,226,1458056),(4,true,244,284926),(8,false,226,561068),(8,true,244,1450558),(16,false,226,561067),(16,true,244,1417790),(32,false,226,561059),(32,true,244,1155646),(3,false,170,182258),(3,true,171,88318),(5,false,170,182257),(5,true,171,55550),(9,false,24,256785),(9,true,49,181374),(17,false,24,256721),(17,true,49,177278),(33,false,24,256209),(33,true,49,144510),(6,false,170,182256),(6,true,171,22782),(10,false,24,256784),(10,true,49,181310),(18,false,24,256720),(18,true,49,177214),(34,false,24,256208),(34,true,49,144446),(12,false,24,256776),(12,true,49,180798),(20,false,24,256712),(20,true,49,176702),(36,false,24,256200),(36,true,49,143934),(24,false,170,256648),(24,true,171,172606),(40,false,170,256136),(40,true,171,139838),(48,false,170,255624),(48,true,171,107070)]) base170 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_85 : Node 1 := ⟨6,18446744007280724096,certify (ns := bank6) (rs := [(1,false,248,1455230),(1,true,249,1455601),(2,false,248,1455166),(2,true,249,1455600),(4,false,227,1566920),(4,true,245,1454654),(8,false,227,1566856),(8,true,245,1450558),(16,false,227,1566344),(16,true,245,1417790),(32,false,244,2049672),(32,true,250,516378),(3,false,170,256794),(3,true,171,181950),(5,false,110,171939),(5,true,111,182257),(9,false,110,171938),(9,true,111,181745),(17,false,110,171930),(17,true,111,177649),(33,false,194,256209),(33,true,195,256209),(6,false,110,167843),(6,true,111,182256),(10,false,110,167842),(10,true,111,181744),(18,false,110,167834),(18,true,111,177648),(34,false,194,256208),(34,true,195,256208),(12,false,171,195848),(12,true,186,155528),(20,false,171,195784),(20,true,186,122760),(36,false,25,254499),(36,true,53,254499),(24,false,171,195720),(24,true,186,89992),(40,false,25,254498),(40,true,53,254498),(48,false,25,254490),(48,true,53,254490)]) base171 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_86 : Node 1 := ⟨6,18374402805671657472,certify (ns := bank6) (rs := [(1,false,228,1458065),(1,true,246,1455230),(2,false,228,1458064),(2,true,246,1455166),(4,false,228,1458056),(4,true,246,1454654),(8,false,251,1566856),(8,true,252,1450558),(16,false,251,1566344),(16,true,252,1417790),(32,false,253,2049672),(32,true,254,2049672),(3,false,172,182258),(3,true,187,174334),(5,false,172,182257),(5,true,187,170238),(9,false,206,195857),(9,true,213,184209),(17,false,206,195793),(17,true,213,180113),(33,false,176,256209),(33,true,177,256209),(6,false,172,182256),(6,true,187,166142),(10,false,206,195856),(10,true,213,184208),(18,false,206,195792),(18,true,213,180112),(34,false,176,256208),(34,true,177,256208),(12,false,206,195848),(12,true,213,184200),(20,false,206,195784),(20,true,213,180104),(36,false,176,256200),(36,true,177,256200),(24,false,172,195720),(24,true,173,256648),(40,false,194,255044),(40,true,195,255044),(48,false,194,255043),(48,true,195,255043)]) base172 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_87 : Node 1 := ⟨6,18302628885633695744,certify (ns := bank6) (rs := [(1,false,229,1458065),(1,true,247,1455230),(2,false,229,1458064),(2,true,247,1455166),(4,false,229,1458056),(4,true,247,1454654),(8,false,254,1473672),(8,true,255,2054280),(16,false,254,1440904),(16,true,255,2053768),(32,false,254,1178760),(32,true,255,2049672),(3,false,173,182258),(3,true,188,181950),(5,false,173,182257),(5,true,188,181886),(9,false,177,184209),(9,true,178,256785),(17,false,177,180113),(17,true,178,256721),(33,false,177,147345),(33,true,178,256209),(6,false,173,182256),(6,true,188,181822),(10,false,177,184208),(10,true,178,256784),(18,false,177,180112),(18,true,178,256720),(34,false,177,147344),(34,true,178,256208),(12,false,177,184200),(12,true,178,256776),(20,false,177,180104),(20,true,178,256712),(36,false,177,147336),(36,true,178,256200),(24,false,172,195720),(24,true,173,256648),(40,false,172,162952),(40,true,173,256136),(48,false,172,130184),(48,true,173,255624)]) base173 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_88 : Node 1 := ⟨6,18446741874686296064,certify (ns := bank6) (rs := [(1,false,256,1458065),(1,true,257,1455230),(2,false,256,1458064),(2,true,257,1455166),(4,false,256,1458056),(4,true,257,1454654),(8,false,258,1473672),(8,true,259,1473672),(16,false,230,1566344),(16,true,260,1440904),(32,false,261,1304200),(32,true,262,2049672),(3,false,209,182258),(3,true,210,181950),(5,false,209,182257),(5,true,210,181886),(9,false,174,195857),(9,true,175,184209),(17,false,206,195793),(17,true,213,180113),(33,false,176,256209),(33,true,177,256209),(6,false,209,182256),(6,true,210,181822),(10,false,174,195856),(10,true,175,184208),(18,false,206,195792),(18,true,213,180112),(34,false,176,256208),(34,true,177,256208),(12,false,174,195848),(12,true,175,184200),(20,false,206,195784),(20,true,213,180104),(36,false,176,256200),(36,true,177,256200),(24,false,114,195720),(24,true,115,256648),(40,false,112,256136),(40,true,113,256136),(48,false,94,255624),(48,true,95,255624)]) base209 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_89 : Node 1 := ⟨6,18446735277616529408,certify (ns := bank6) (rs := [(1,false,263,1455230),(1,true,264,1455601),(2,false,263,1455166),(2,true,264,1455600),(4,false,257,1458056),(4,true,265,1455088),(8,false,266,1453960),(8,true,267,1473672),(16,false,231,1566344),(16,true,268,1440904),(32,false,269,1304200),(32,true,270,2049672),(3,false,209,182258),(3,true,210,181950),(5,false,196,182257),(5,true,197,184217),(9,false,211,184209),(9,true,212,184209),(17,false,193,195793),(17,true,198,180113),(33,false,157,163025),(33,true,158,256209),(6,false,196,182256),(6,true,197,184216),(10,false,211,184208),(10,true,212,184208),(18,false,193,195792),(18,true,198,180112),(34,false,157,163024),(34,true,158,256208),(12,false,174,195848),(12,true,175,184200),(20,false,207,195784),(20,true,215,195784),(36,false,176,256200),(36,true,177,256200),(24,false,114,195720),(24,true,115,256648),(40,false,143,256136),(40,true,144,256136),(48,false,94,255624),(48,true,95,255624)]) base210 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_90 : Node 1 := ⟨6,18446725244572925952,certify (ns := bank6) (rs := [(1,false,258,1455601),(1,true,266,1447614),(2,false,258,1455600),(2,true,266,1443518),(4,false,258,1446387),(4,true,266,1454654),(8,false,258,1446386),(8,true,266,1450558),(16,false,232,1566344),(16,true,271,1417790),(32,false,272,1304200),(32,true,273,2049672),(3,false,211,184218),(3,true,212,184218),(5,false,205,195865),(5,true,208,182257),(9,false,205,195857),(9,true,208,181745),(17,false,206,195674),(17,true,213,171930),(33,false,194,256209),(33,true,195,256209),(6,false,205,195864),(6,true,208,182256),(10,false,205,195856),(10,true,208,181744),(18,false,206,195610),(18,true,213,167834),(34,false,194,256208),(34,true,195,256208),(12,false,211,184200),(12,true,212,184200),(20,false,206,195784),(20,true,213,180104),(36,false,194,256067),(36,true,195,256067),(24,false,206,195720),(24,true,213,176008),(40,false,194,256066),(40,true,195,256066),(48,false,94,255624),(48,true,95,255624)]) base211 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_91 : Node 1 := ⟨6,18446708889337462784,certify (ns := bank6) (rs := [(1,false,259,1455601),(1,true,267,1455230),(2,false,259,1455600),(2,true,267,1455166),(4,false,274,1458056),(4,true,275,1473736),(8,false,274,1453960),(8,true,275,1473672),(16,false,233,1566344),(16,true,276,1566344),(32,false,277,1304200),(32,true,278,2049672),(3,false,212,181950),(3,true,214,184218),(5,false,196,182257),(5,true,197,184217),(9,false,196,181745),(9,true,197,184209),(17,false,207,195793),(17,true,215,195793),(33,false,199,163025),(33,true,200,256209),(6,false,196,182256),(6,true,197,184216),(10,false,196,181744),(10,true,197,184208),(18,false,207,195792),(18,true,215,195792),(34,false,199,163024),(34,true,200,256208),(12,false,211,184200),(12,true,212,184200),(20,false,114,195784),(20,true,115,256712),(36,false,157,163016),(36,true,158,256200),(24,false,114,195720),(24,true,115,256648),(40,false,157,162952),(40,true,158,256136),(48,false,94,255624),(48,true,95,255624)]) base212 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_92 : Node 1 := ⟨6,18369883812881498112,certify (ns := bank6) (rs := [(1,false,260,1455601),(1,true,268,1455230),(2,false,260,1455600),(2,true,268,1455166),(4,false,279,1458056),(4,true,280,1446387),(8,false,279,1453960),(8,true,280,1446386),(16,false,271,1565210),(16,true,276,1421192),(32,false,281,1304200),(32,true,282,2049672),(3,false,213,181950),(3,true,215,177652),(5,false,283,182257),(5,true,284,181235),(9,false,283,181745),(9,true,284,181234),(17,false,193,195793),(17,true,198,180113),(33,false,199,163025),(33,true,200,256209),(6,false,283,182256),(6,true,284,180723),(10,false,283,181744),(10,true,284,180722),(18,false,193,195792),(18,true,198,180112),(34,false,199,163024),(34,true,200,256208),(12,false,206,195848),(12,true,213,184200),(20,false,172,195784),(20,true,173,256712),(36,false,157,130312),(36,true,158,255752),(24,false,172,195720),(24,true,173,256648),(40,false,157,97544),(40,true,158,255240),(48,false,143,254490),(48,true,144,254490)]) base213 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_93 : Node 1 := ⟨6,18446742977970757632,certify (ns := bank6) (rs := [(1,false,261,1455601),(1,true,269,1455230),(2,false,261,1455600),(2,true,269,1455166),(4,false,272,1458056),(4,true,277,1458056),(8,false,248,1566856),(8,true,285,1224584),(16,false,248,1566344),(16,true,285,962440),(32,false,235,1178760),(32,true,281,671624),(3,false,157,181950),(3,true,182,182258),(5,false,194,147369),(5,true,199,182257),(9,false,286,176033),(9,true,287,155537),(17,false,286,176025),(17,true,287,122769),(33,false,143,147345),(33,true,184,97379),(6,false,194,147368),(6,true,199,182256),(10,false,286,176032),(10,true,287,155536),(18,false,286,176024),(18,true,287,122768),(34,false,143,147344),(34,true,184,97315),(12,false,161,256580),(12,true,162,184200),(20,false,161,256579),(20,true,162,180104),(36,false,176,256200),(36,true,177,256200),(24,false,157,195720),(24,true,158,256648),(40,false,25,256136),(40,true,53,256136),(48,false,25,255624),(48,true,53,255624)]) base157 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_94 : Node 1 := ⟨6,18437736874454810624,certify (ns := bank6) (rs := [(1,false,262,1455601),(1,true,270,1455230),(2,false,262,1455600),(2,true,270,1455166),(4,false,273,1458056),(4,true,278,1458056),(8,false,236,1473672),(8,true,282,1453960),(16,false,288,1440904),(16,true,289,2053768),(32,false,288,1178760),(32,true,289,2049672),(3,false,158,181950),(3,true,183,182258),(5,false,195,184217),(5,true,200,182257),(9,false,144,184209),(9,true,185,181745),(17,false,201,195793),(17,true,202,256721),(33,false,201,163025),(33,true,202,256209),(6,false,195,184216),(6,true,200,182256),(10,false,144,184208),(10,true,185,181744),(18,false,201,195792),(18,true,202,256720),(34,false,201,163024),(34,true,202,256208),(12,false,177,184200),(12,true,178,256776),(20,false,172,195784),(20,true,173,256712),(36,false,172,163016),(36,true,173,256200),(24,false,114,195720),(24,true,115,256648),(40,false,114,162952),(40,true,115,256136),(48,false,157,130184),(48,true,158,255624)]) base158 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_95 : Node 1 := ⟨6,18446603336221196288,certify (ns := bank6) (rs := [(1,false,275,1455230),(1,true,290,1473745),(2,false,275,1455166),(2,true,290,1473744),(4,false,275,1454654),(4,true,290,1473736),(8,false,275,1450558),(8,true,290,1473672),(16,false,237,1566344),(16,true,291,1566344),(32,false,292,1304200),(32,true,293,2049672),(3,false,212,181950),(3,true,214,184218),(5,false,212,181886),(5,true,214,184217),(9,false,212,181374),(9,true,214,184209),(17,false,114,195793),(17,true,115,256721),(33,false,182,163025),(33,true,183,256209),(6,false,212,181822),(6,true,214,184216),(10,false,212,181310),(10,true,214,184208),(18,false,114,195792),(18,true,115,256720),(34,false,182,163024),(34,true,183,256208),(12,false,212,180798),(12,true,214,184200),(20,false,114,195784),(20,true,115,256712),(36,false,182,163016),(36,true,183,256200),(24,false,114,195720),(24,true,115,256648),(40,false,182,162952),(40,true,183,256136),(48,false,94,255624),(48,true,95,255624)]) base214 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_96 : Node 1 := ⟨6,18410856563934756864,certify (ns := bank6) (rs := [(1,false,276,1455230),(1,true,291,1458065),(2,false,276,1455166),(2,true,291,1458064),(4,false,276,1454654),(4,true,291,1458056),(8,false,280,1473672),(8,true,294,1384352),(16,false,280,1440904),(16,true,294,1384344),(32,false,295,1178760),(32,true,296,2049672),(3,false,213,174334),(3,true,215,182258),(5,false,213,170238),(5,true,215,182257),(9,false,187,184209),(9,true,188,256785),(17,false,187,180113),(17,true,188,256721),(33,false,184,83582),(33,true,185,255257),(6,false,213,166142),(6,true,215,182256),(10,false,187,184208),(10,true,188,256784),(18,false,187,180112),(18,true,188,256720),(34,false,184,83518),(34,true,185,255256),(12,false,187,184200),(12,true,188,256776),(20,false,187,180104),(20,true,188,256712),(36,false,184,50750),(36,true,185,254744),(24,false,207,195720),(24,true,215,195720),(40,false,182,162952),(40,true,183,256136),(48,false,182,130184),(48,true,183,255624)]) base215 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_97 : Node 1 := ⟨6,18446742976353828864,certify (ns := bank6) (rs := [(1,false,277,1455230),(1,true,292,1458065),(2,false,277,1455166),(2,true,292,1458064),(4,false,277,1454654),(4,true,292,1458056),(8,false,249,1566856),(8,true,297,1473672),(16,false,249,1566344),(16,true,297,1440904),(32,false,239,1178760),(32,true,295,2049672),(3,false,157,181950),(3,true,182,182258),(5,false,157,181886),(5,true,182,182257),(9,false,164,195857),(9,true,165,184209),(17,false,164,195793),(17,true,165,180113),(33,false,176,256209),(33,true,177,256209),(6,false,157,181822),(6,true,182,182256),(10,false,164,195856),(10,true,165,184208),(18,false,164,195792),(18,true,165,180112),(34,false,176,256208),(34,true,177,256208),(12,false,164,195848),(12,true,165,184200),(20,false,164,195784),(20,true,165,180104),(36,false,176,256200),(36,true,177,256200),(24,false,182,195720),(24,true,183,256648),(40,false,32,256136),(40,true,69,256136),(48,false,32,255624),(48,true,69,255624)]) base182 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_98 : Node 1 := ⟨6,18410715276690587648,certify (ns := bank6) (rs := [(1,false,278,1455230),(1,true,293,1458065),(2,false,278,1455166),(2,true,293,1458064),(4,false,278,1454654),(4,true,293,1458056),(8,false,240,1473672),(8,true,296,1473672),(16,false,298,1440904),(16,true,299,2053768),(32,false,298,1178760),(32,true,299,2049672),(3,false,158,181950),(3,true,183,182258),(5,false,158,181886),(5,true,183,182257),(9,false,177,184209),(9,true,178,256785),(17,false,187,180113),(17,true,188,256721),(33,false,187,147345),(33,true,188,256209),(6,false,158,181822),(6,true,183,182256),(10,false,177,184208),(10,true,178,256784),(18,false,187,180112),(18,true,188,256720),(34,false,187,147344),(34,true,188,256208),(12,false,177,184200),(12,true,178,256776),(20,false,187,180104),(20,true,188,256712),(36,false,187,147336),(36,true,188,256200),(24,false,114,195720),(24,true,115,256648),(40,false,114,162952),(40,true,115,256136),(48,false,182,130184),(48,true,183,255624)]) base183 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_99 : Node 1 := ⟨6,17213005032480309248,certify (ns := bank6) (rs := [(1,false,250,1455601),(1,true,300,444094),(2,false,250,1455600),(2,true,300,181950),(4,false,281,1345790),(4,true,295,1151477),(8,false,281,1084094),(8,true,295,1380852),(16,false,281,821950),(16,true,295,1380851),(32,false,281,559358),(32,true,295,1151474),(3,false,184,181950),(3,true,185,256794),(5,false,148,195865),(5,true,156,147369),(9,false,148,163153),(9,true,156,176033),(17,false,148,130385),(17,true,156,176025),(33,false,148,97561),(33,true,156,147345),(6,false,148,195864),(6,true,156,147368),(10,false,148,163152),(10,true,156,176032),(18,false,148,130384),(18,true,156,176024),(34,false,148,97560),(34,true,156,147344),(12,false,189,256776),(12,true,190,256776),(20,false,189,256712),(20,true,190,256712),(36,false,143,36771),(36,true,184,163016),(24,false,143,36778),(24,true,184,195720),(40,false,189,256136),(40,true,190,256136),(48,false,189,255624),(48,true,190,255624)]) base184 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_100 : Node 1 := ⟨6,16915520200403582976,certify (ns := bank6) (rs := [(1,false,282,1455230),(1,true,296,1450995),(2,false,282,1451582),(2,true,296,1454578),(4,false,282,1447486),(4,true,296,1454577),(8,false,282,1442942),(8,true,296,1450992),(16,false,301,1417790),(16,true,302,2053768),(32,false,301,1155646),(32,true,302,2049672),(3,false,190,184218),(3,true,191,256794),(5,false,190,184217),(5,true,191,256793),(9,false,144,184209),(9,true,185,181745),(17,false,187,180113),(17,true,188,256721),(33,false,187,147345),(33,true,188,256209),(6,false,144,184216),(6,true,185,182256),(10,false,190,184208),(10,true,191,256784),(18,false,187,176024),(18,true,188,256664),(34,false,187,143256),(34,true,188,256152),(12,false,190,184200),(12,true,191,256776),(20,false,187,171928),(20,true,188,256600),(36,false,187,139160),(36,true,188,256088),(24,false,187,167825),(24,true,188,256529),(40,false,187,135057),(40,true,188,256017),(48,false,184,107070),(48,true,185,255624)]) base185 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_101 : Node 1 := ⟨6,18446612720456335360,certify (ns := bank6) (rs := [(1,false,285,1447614),(1,true,297,1226225),(2,false,285,1443518),(2,true,297,1226224),(4,false,285,1225278),(4,true,297,1446387),(8,false,285,1221182),(8,true,297,1446386),(16,false,245,1566344),(16,true,300,1375258),(32,false,245,1303066),(32,true,300,1178760),(3,false,171,195866),(3,true,186,155546),(5,false,303,181886),(5,true,304,184217),(9,false,303,181374),(9,true,304,184209),(17,false,199,195793),(17,true,200,256721),(33,false,141,139162),(33,true,142,256209),(6,false,303,181822),(6,true,304,184216),(10,false,303,181310),(10,true,304,184208),(18,false,199,195792),(18,true,200,256720),(34,false,141,135066),(34,true,142,256208),(12,false,171,163144),(12,true,186,184200),(20,false,141,180104),(20,true,142,256579),(36,false,199,162883),(36,true,200,256067),(24,false,141,176008),(24,true,142,256578),(40,false,199,162882),(40,true,200,256066),(48,false,32,255624),(48,true,69,255624)]) base186 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_102 : Node 1 := ⟨6,18442390557419372544,certify (ns := bank6) (rs := [(1,false,288,1455230),(1,true,298,1455601),(2,false,288,1455166),(2,true,298,1455600),(4,false,252,1473736),(4,true,305,1429384),(8,false,252,1473672),(8,true,305,1396616),(16,false,246,1421192),(16,true,301,1375258),(32,false,306,1304200),(32,true,307,2049672),(3,false,172,177652),(3,true,187,181950),(5,false,283,181235),(5,true,284,182257),(9,false,283,181234),(9,true,284,181745),(17,false,201,195793),(17,true,202,256721),(33,false,189,255649),(33,true,190,255649),(6,false,283,180723),(6,true,284,182256),(10,false,283,180722),(10,true,284,181744),(18,false,201,195792),(18,true,202,256720),(34,false,189,255648),(34,true,190,255648),(12,false,187,184200),(12,true,188,256776),(20,false,207,195784),(20,true,215,195784),(36,false,199,162883),(36,true,200,256067),(24,false,207,195720),(24,true,215,195720),(40,false,199,162882),(40,true,200,256066),(48,false,176,255624),(48,true,177,255624)]) base187 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_103 : Node 1 := ⟨6,17870283321406128128,certify (ns := bank6) (rs := [(1,false,289,1455230),(1,true,299,1455601),(2,false,289,1455166),(2,true,299,1455600),(4,false,247,1458056),(4,true,302,1455088),(8,false,307,1453960),(8,true,308,2054280),(16,false,307,1421192),(16,true,308,2053768),(32,false,307,1159048),(32,true,308,2049672),(3,false,173,182258),(3,true,188,181950),(5,false,202,182257),(5,true,203,256793),(9,false,190,184209),(9,true,191,256785),(17,false,190,180113),(17,true,191,256721),(33,false,190,147345),(33,true,191,256209),(6,false,202,182256),(6,true,203,256792),(10,false,190,184208),(10,true,191,256784),(18,false,190,180112),(18,true,191,256720),(34,false,190,147344),(34,true,191,256208),(12,false,177,184200),(12,true,178,256776),(20,false,177,180104),(20,true,178,256712),(36,false,177,147336),(36,true,178,256200),(24,false,187,176008),(24,true,188,256648),(40,false,187,143240),(40,true,188,256136),(48,false,187,110472),(48,true,188,255624)]) base188 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_104 : Node 1 := ⟨6,17213020425657778176,certify (ns := bank6) (rs := [(1,false,253,1455601),(1,true,306,444094),(2,false,253,1455600),(2,true,306,181950),(4,false,253,1446387),(4,true,306,967230),(8,false,253,1446386),(8,true,306,705086),(16,false,253,856565),(16,true,306,1417790),(32,false,253,856564),(32,true,306,1155646),(3,false,189,256794),(3,true,190,256794),(5,false,143,184217),(5,true,184,130156),(9,false,143,184209),(9,true,184,97388),(17,false,143,110505),(17,true,184,195674),(33,false,143,110497),(33,true,184,162906),(6,false,143,184216),(6,true,184,130092),(10,false,143,184208),(10,true,184,97324),(18,false,143,110504),(18,true,184,195610),(34,false,143,110496),(34,true,184,162842),(12,false,189,256776),(12,true,190,256776),(20,false,143,36779),(20,true,184,195784),(36,false,143,36771),(36,true,184,163016),(24,false,143,36778),(24,true,184,195720),(40,false,143,36770),(40,true,184,162952),(48,false,189,255624),(48,true,190,255624)]) base189 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_105 : Node 1 := ⟨6,17212757775810035712,certify (ns := bank6) (rs := [(1,false,254,1455601),(1,true,307,1447614),(2,false,254,1455600),(2,true,307,1443518),(4,false,254,1446387),(4,true,307,1454654),(8,false,254,1446386),(8,true,307,1450558),(16,false,309,1566344),(16,true,310,2053768),(32,false,309,1304200),(32,true,310,2049672),(3,false,190,184218),(3,true,191,256794),(5,false,144,184217),(5,true,185,182257),(9,false,144,184209),(9,true,185,181745),(17,false,201,195793),(17,true,202,256721),(33,false,201,163025),(33,true,202,256209),(6,false,144,184216),(6,true,185,182256),(10,false,144,184208),(10,true,185,181744),(18,false,201,195792),(18,true,202,256720),(34,false,201,163024),(34,true,202,256208),(12,false,190,184200),(12,true,191,256776),(20,false,201,195651),(20,true,202,256579),(36,false,201,162883),(36,true,202,256067),(24,false,201,195650),(24,true,202,256578),(40,false,201,162882),(40,true,202,256066),(48,false,189,255624),(48,true,190,255624)]) base190 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_106 : Node 1 := ⟨6,16140901064495857664,certify (ns := bank6) (rs := [(1,false,255,1455601),(1,true,308,1455230),(2,false,255,1455600),(2,true,308,1455166),(4,false,310,1458056),(4,true,311,2054344),(8,false,310,1453960),(8,true,311,2054280),(16,false,310,1421192),(16,true,311,2053768),(32,false,310,1159048),(32,true,311,2049672),(3,false,191,181950),(3,true,216,256794),(5,false,202,182257),(5,true,203,256793),(9,false,202,181745),(9,true,203,256785),(17,false,202,177649),(17,true,203,256721),(33,false,202,144881),(33,true,203,256209),(6,false,202,182256),(6,true,203,256792),(10,false,202,181744),(10,true,203,256784),(18,false,202,177648),(18,true,203,256720),(34,false,202,144880),(34,true,203,256208),(12,false,190,184200),(12,true,191,256776),(20,false,190,180104),(20,true,191,256712),(36,false,190,147336),(36,true,191,256200),(24,false,190,176008),(24,true,191,256648),(40,false,190,143240),(40,true,191,256136),(48,false,190,110472),(48,true,191,255624)]) base191 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved5_107 : Node 1 := ⟨6,9223372036854775808,certify (ns := bank6) (rs := [(1,false,311,1455230),(1,true,312,2054353),(2,false,311,1455166),(2,true,312,2054352),(4,false,311,1454654),(4,true,312,2054344),(8,false,311,1450558),(8,true,312,2054280),(16,false,311,1417790),(16,true,312,2053768),(32,false,311,1155646),(32,true,312,2049672),(3,false,191,181950),(3,true,216,256794),(5,false,191,181886),(5,true,216,256793),(9,false,191,181374),(9,true,216,256785),(17,false,191,177278),(17,true,216,256721),(33,false,191,144510),(33,true,216,256209),(6,false,191,181822),(6,true,216,256792),(10,false,191,181310),(10,true,216,256784),(18,false,191,177214),(18,true,216,256720),(34,false,191,144446),(34,true,216,256208),(12,false,191,180798),(12,true,216,256776),(20,false,191,176702),(20,true,216,256712),(36,false,191,143934),(36,true,216,256200),(24,false,191,172606),(24,true,216,256648),(40,false,191,139838),(40,true,216,256136),(48,false,191,107070),(48,true,216,255624)]) base216 (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def bank5 : List (Node 1) := [proved5_0,proved5_1,proved5_2,proved5_3,proved5_4,proved5_5,proved5_6,proved5_7,proved5_8,proved5_9,proved5_10,proved5_11,proved5_12,proved5_13,proved5_14,proved5_15,proved5_16,proved5_17,proved5_18,proved5_19,proved5_20,proved5_21,proved5_22,proved5_23,proved5_24,proved5_25,proved5_26,proved5_27,proved5_28,proved5_29,proved5_30,proved5_31,proved5_32,proved5_33,proved5_34,proved5_35,proved5_36,proved5_37,proved5_38,proved5_39,proved5_40,proved5_41,proved5_42,proved5_43,proved5_44,proved5_45,proved5_46,proved5_47,proved5_48,proved5_49,proved5_50,proved5_51,proved5_52,proved5_53,proved5_54,proved5_55,proved5_56,proved5_57,proved5_58,proved5_59,proved5_60,proved5_61,proved5_62,proved5_63,proved5_64,proved5_65,proved5_66,proved5_67,proved5_68,proved5_69,proved5_70,proved5_71,proved5_72,proved5_73,proved5_74,proved5_75,proved5_76,proved5_77,proved5_78,proved5_79,proved5_80,proved5_81,proved5_82,proved5_83,proved5_84,proved5_85,proved5_86,proved5_87,proved5_88,proved5_89,proved5_90,proved5_91,proved5_92,proved5_93,proved5_94,proved5_95,proved5_96,proved5_97,proved5_98,proved5_99,proved5_100,proved5_101,proved5_102,proved5_103,proved5_104,proved5_105,proved5_106,proved5_107]

set_option maxRecDepth 10000 in
def proved4_0 : Node 2 := ⟨5,4294967294,certify (ns := bank5) (rs := [(1,false,0,219345),(1,true,1,144501),(2,false,0,219344),(2,true,1,144437),(4,false,0,219336),(4,true,1,143925),(8,false,0,219272),(8,true,1,139829),(16,false,0,218760),(16,true,1,107061),(3,false,2,27418),(3,true,3,18101),(5,false,2,27417),(5,true,3,18037),(9,false,2,27409),(9,true,3,17525),(17,false,2,27345),(17,true,3,13429),(6,false,2,27416),(6,true,3,17973),(10,false,2,27408),(10,true,3,17461),(18,false,2,27344),(18,true,3,13365),(12,false,2,27400),(12,true,3,16949),(20,false,2,27336),(20,true,3,12853),(24,false,2,27272),(24,true,3,8757)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved4_1 : Node 2 := ⟨5,4294967288,certify (ns := bank5) (rs := [(1,false,4,144501),(1,true,5,144809),(2,false,4,144437),(2,true,5,144808),(4,false,1,219336),(4,true,6,144296),(8,false,1,219272),(8,true,6,140200),(16,false,1,218760),(16,true,6,107432),(3,false,2,27418),(3,true,3,18101),(5,false,7,27417),(5,true,8,18345),(9,false,7,27409),(9,true,8,17833),(17,false,7,27345),(17,true,8,13737),(6,false,7,27416),(6,true,8,18344),(10,false,7,27408),(10,true,8,17832),(18,false,7,27344),(18,true,8,13736),(12,false,3,27400),(12,true,9,17320),(20,false,3,27336),(20,true,9,13224),(24,false,3,27272),(24,true,9,9128)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved4_2 : Node 2 := ⟨4,65534,certify (ns := bank5) (rs := [(1,false,2,22737),(1,true,3,13420),(2,false,2,22736),(2,true,3,13356),(4,false,2,22728),(4,true,3,12844),(8,false,2,22664),(8,true,3,8748)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved4_3 : Node 2 := ⟨4,65528,certify (ns := bank5) (rs := [(1,false,10,13420),(1,true,11,13665),(2,false,10,13356),(2,true,11,13664),(4,false,3,22728),(4,true,9,13152),(8,false,3,22664),(8,true,9,9056)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved4_4 : Node 2 := ⟨5,4294967264,certify (ns := bank5) (rs := [(1,false,12,144809),(1,true,13,144501),(2,false,12,144808),(2,true,13,144437),(4,false,14,146760),(4,true,15,146760),(8,false,4,219272),(8,true,16,142664),(16,false,4,218760),(16,true,16,109896),(3,false,10,18101),(3,true,11,18346),(5,false,7,27417),(5,true,8,18345),(9,false,3,27409),(9,true,9,17833),(17,false,3,27345),(17,true,9,13737),(6,false,7,27416),(6,true,8,18344),(10,false,3,27408),(10,true,9,17832),(18,false,3,27344),(18,true,9,13736),(12,false,17,27400),(12,true,18,19784),(20,false,17,27336),(20,true,18,15688),(24,false,10,27272),(24,true,19,11592)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved4_5 : Node 2 := ⟨5,4294967168,certify (ns := bank5) (rs := [(1,false,15,144501),(1,true,20,146769),(2,false,15,144437),(2,true,20,146768),(4,false,15,143925),(4,true,20,146760),(8,false,5,219272),(8,true,21,158344),(16,false,5,218760),(16,true,21,125576),(3,false,10,18101),(3,true,11,18346),(5,false,10,18037),(5,true,11,18345),(9,false,17,27409),(9,true,18,19793),(17,false,17,27345),(17,true,18,15697),(6,false,10,17973),(6,true,11,18344),(10,false,17,27408),(10,true,18,19792),(18,false,17,27344),(18,true,18,15696),(12,false,17,27400),(12,true,18,19784),(20,false,17,27336),(20,true,18,15688),(24,false,11,27272),(24,true,22,27272)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved4_6 : Node 2 := ⟨5,4294961856,certify (ns := bank5) (rs := [(1,false,16,144501),(1,true,21,140203),(2,false,16,140853),(2,true,21,143786),(4,false,16,136757),(4,true,21,143785),(8,false,16,132213),(8,true,21,140200),(16,false,6,218760),(16,true,23,109896),(3,false,24,19802),(3,true,25,19802),(5,false,24,19801),(5,true,25,19801),(9,false,3,27409),(9,true,9,17833),(17,false,8,27275),(17,true,26,11595),(6,false,3,27416),(6,true,9,18344),(10,false,24,19792),(10,true,25,19792),(18,false,8,27330),(18,true,26,15682),(12,false,24,19784),(12,true,25,19784),(20,false,8,27329),(20,true,26,15681),(24,false,8,27272),(24,true,26,11592)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved4_7 : Node 2 := ⟨4,65532,certify (ns := bank5) (rs := [(1,false,17,13420),(1,true,17,13420),(2,false,7,22736),(2,true,8,13664),(4,false,7,22728),(4,true,8,13152),(8,false,7,22664),(8,true,8,9056)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved4_8 : Node 2 := ⟨4,65472,certify (ns := bank5) (rs := [(1,false,18,13420),(1,true,18,13420),(2,false,27,13664),(2,true,28,15120),(4,false,27,13152),(4,true,28,15112),(8,false,8,22664),(8,true,26,11016)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved4_9 : Node 2 := ⟨4,60096,certify (ns := bank5) (rs := [(1,false,19,13420),(1,true,22,9059),(2,false,19,9772),(2,true,22,12642),(4,false,19,5676),(4,true,22,12641),(8,false,19,1132),(8,true,22,9056)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved4_10 : Node 2 := ⟨4,65504,certify (ns := bank5) (rs := [(1,false,29,13665),(1,true,30,13420),(2,false,29,13664),(2,true,30,13356),(4,false,24,15112),(4,true,25,15112),(8,false,10,22664),(8,true,19,11016)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved4_11 : Node 2 := ⟨4,65408,certify (ns := bank5) (rs := [(1,false,25,13420),(1,true,31,15121),(2,false,25,13356),(2,true,31,15120),(4,false,25,12844),(4,true,31,15112),(8,false,11,22664),(8,true,22,22664)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved4_12 : Node 2 := ⟨5,4294966784,certify (ns := bank5) (rs := [(1,false,32,146769),(1,true,33,144501),(2,false,32,146768),(2,true,33,144437),(4,false,32,146760),(4,true,33,143925),(8,false,34,158344),(8,true,35,158344),(16,false,12,218760),(16,true,36,125576),(3,false,29,18346),(3,true,30,18101),(5,false,29,18345),(5,true,30,18037),(9,false,17,27409),(9,true,18,19793),(17,false,10,27345),(17,true,19,15697),(6,false,29,18344),(6,true,30,17973),(10,false,17,27408),(10,true,18,19792),(18,false,10,27344),(18,true,19,15696),(12,false,17,27400),(12,true,18,19784),(20,false,10,27336),(20,true,19,15688),(24,false,37,27272),(24,true,38,27272)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved4_13 : Node 2 := ⟨5,4294965248,certify (ns := bank5) (rs := [(1,false,39,144501),(1,true,40,144809),(2,false,39,144437),(2,true,40,144808),(4,false,33,146760),(4,true,41,144296),(8,false,42,142664),(8,true,43,158344),(16,false,13,218760),(16,true,44,125576),(3,false,29,18346),(3,true,30,18101),(5,false,27,18345),(5,true,28,19801),(9,false,24,19793),(9,true,25,19793),(17,false,8,27345),(17,true,26,15697),(6,false,27,18344),(6,true,28,19800),(10,false,24,19792),(10,true,25,19792),(18,false,8,27344),(18,true,26,15696),(12,false,17,27400),(12,true,18,19784),(20,false,11,27336),(20,true,22,27336),(24,false,37,27272),(24,true,38,27272)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved4_14 : Node 2 := ⟨5,4294962912,certify (ns := bank5) (rs := [(1,false,34,144809),(1,true,42,136885),(2,false,34,144808),(2,true,42,132789),(4,false,34,135595),(4,true,42,143925),(8,false,34,135594),(8,true,42,139829),(16,false,14,218760),(16,true,45,107061),(3,false,24,19802),(3,true,25,19802),(5,false,3,27417),(5,true,9,18345),(9,false,3,27409),(9,true,9,17833),(17,false,10,27226),(17,true,19,7514),(6,false,3,27416),(6,true,9,18344),(10,false,3,27408),(10,true,9,17832),(18,false,10,27162),(18,true,19,3418),(12,false,24,19784),(12,true,25,19784),(20,false,10,27336),(20,true,19,15688),(24,false,10,27272),(24,true,19,11592)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved4_15 : Node 2 := ⟨5,4294959104,certify (ns := bank5) (rs := [(1,false,35,144809),(1,true,43,144501),(2,false,35,144808),(2,true,43,144437),(4,false,46,146760),(4,true,47,158408),(8,false,46,142664),(8,true,47,158344),(16,false,15,218760),(16,true,48,218760),(3,false,25,18101),(3,true,31,19802),(5,false,27,18345),(5,true,28,19801),(9,false,27,17833),(9,true,28,19793),(17,false,11,27345),(17,true,22,27345),(6,false,27,18344),(6,true,28,19800),(10,false,27,17832),(10,true,28,19792),(18,false,11,27344),(18,true,22,27344),(12,false,24,19784),(12,true,25,19784),(20,false,37,27336),(20,true,38,27336),(24,false,37,27272),(24,true,38,27272)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved4_16 : Node 2 := ⟨5,4277071872,certify (ns := bank5) (rs := [(1,false,36,144809),(1,true,44,144501),(2,false,36,144808),(2,true,44,144437),(4,false,49,146760),(4,true,50,135595),(8,false,49,142664),(8,true,50,135594),(16,false,45,217626),(16,true,48,109896),(3,false,19,18101),(3,true,22,13740),(5,false,51,18345),(5,true,52,17323),(9,false,51,17833),(9,true,52,17322),(17,false,8,27345),(17,true,26,15697),(6,false,51,18344),(6,true,52,16811),(10,false,51,17832),(10,true,52,16810),(18,false,8,27344),(18,true,26,15696),(12,false,10,27400),(12,true,19,19784),(20,false,53,27336),(20,true,54,27336),(24,false,53,27272),(24,true,54,27272)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved4_17 : Node 2 := ⟨4,65520,certify (ns := bank5) (rs := [(1,false,37,13665),(1,true,37,13665),(2,false,37,13664),(2,true,37,13664),(4,false,17,22728),(4,true,18,15112),(8,false,17,22664),(8,true,18,11016)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved4_18 : Node 2 := ⟨4,61440,certify (ns := bank5) (rs := [(1,false,38,13665),(1,true,38,13665),(2,false,38,13664),(2,true,38,13664),(4,false,55,15112),(4,true,56,22728),(8,false,55,11016),(8,true,56,22664)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved4_19 : Node 2 := ⟨5,4294934528,certify (ns := bank5) (rs := [(1,false,47,144501),(1,true,57,158417),(2,false,47,144437),(2,true,57,158416),(4,false,47,143925),(4,true,57,158408),(8,false,47,139829),(8,true,57,158344),(16,false,20,218760),(16,true,58,218760),(3,false,25,18101),(3,true,31,19802),(5,false,25,18037),(5,true,31,19801),(9,false,25,17525),(9,true,31,19793),(17,false,37,27345),(17,true,38,27345),(6,false,25,17973),(6,true,31,19800),(10,false,25,17461),(10,true,31,19792),(18,false,37,27344),(18,true,38,27344),(12,false,25,16949),(12,true,31,19784),(20,false,37,27336),(20,true,38,27336),(24,false,37,27272),(24,true,38,27272)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved4_20 : Node 2 := ⟨5,4286611584,certify (ns := bank5) (rs := [(1,false,48,144501),(1,true,58,146769),(2,false,48,144437),(2,true,58,146768),(4,false,48,143925),(4,true,58,146760),(8,false,50,158344),(8,true,59,73056),(16,false,50,125576),(16,true,59,73048),(3,false,19,10485),(3,true,22,18346),(5,false,19,6389),(5,true,22,18345),(9,false,60,19793),(9,true,61,27409),(17,false,60,15697),(17,true,61,27345),(6,false,19,2293),(6,true,22,18344),(10,false,60,19792),(10,true,61,27408),(18,false,60,15696),(18,true,61,27344),(12,false,60,19784),(12,true,61,27400),(20,false,60,15688),(20,true,61,27336),(24,false,11,27272),(24,true,22,27272)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved4_21 : Node 2 := ⟨4,61152,certify (ns := bank5) (rs := [(1,false,53,13665),(1,true,60,5804),(2,false,53,13664),(2,true,60,1708),(4,false,53,4451),(4,true,60,12844),(8,false,53,4450),(8,true,60,8748)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved4_22 : Node 2 := ⟨4,57344,certify (ns := bank5) (rs := [(1,false,54,13665),(1,true,61,13420),(2,false,54,13664),(2,true,61,13356),(4,false,62,15112),(4,true,63,22728),(8,false,62,11016),(8,true,63,22664)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved4_23 : Node 2 := ⟨4,64512,certify (ns := bank5) (rs := [(1,false,55,13420),(1,true,55,13420),(2,false,64,15120),(2,true,65,13664),(4,false,64,15112),(4,true,65,13152),(8,false,66,22664),(8,true,67,22664)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved4_24 : Node 2 := ⟨4,49152,certify (ns := bank5) (rs := [(1,false,56,13420),(1,true,56,13420),(2,false,67,13664),(2,true,68,22736),(4,false,67,13152),(4,true,68,22728),(8,false,67,9056),(8,true,68,22664)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved4_25 : Node 2 := ⟨4,65024,certify (ns := bank5) (rs := [(1,false,69,15121),(1,true,70,13420),(2,false,69,15120),(2,true,70,13356),(4,false,69,15112),(4,true,70,12844),(8,false,53,22664),(8,true,54,22664)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved4_26 : Node 2 := ⟨4,63488,certify (ns := bank5) (rs := [(1,false,71,13420),(1,true,72,13665),(2,false,71,13356),(2,true,72,13664),(4,false,70,15112),(4,true,73,13152),(8,false,60,11016),(8,true,61,22664)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved4_27 : Node 2 := ⟨4,32768,certify (ns := bank5) (rs := [(1,false,63,13420),(1,true,74,22737),(2,false,63,13356),(2,true,74,22736),(4,false,63,12844),(4,true,74,22728),(8,false,63,8748),(8,true,74,22664)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved4_28 : Node 2 := ⟨5,4294836224,certify (ns := bank5) (rs := [(1,false,75,158417),(1,true,76,144501),(2,false,75,158416),(2,true,76,144437),(4,false,75,158408),(4,true,76,143925),(8,false,75,158344),(8,true,76,139829),(16,false,77,218760),(16,true,78,218760),(3,false,69,19802),(3,true,70,18101),(5,false,69,19801),(5,true,70,18037),(9,false,69,19793),(9,true,70,17525),(17,false,37,27345),(17,true,38,27345),(6,false,69,19800),(6,true,70,17973),(10,false,69,19792),(10,true,70,17461),(18,false,37,27344),(18,true,38,27344),(12,false,69,19784),(12,true,70,16949),(20,false,37,27336),(20,true,38,27336),(24,false,37,27272),(24,true,38,27272)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved4_29 : Node 2 := ⟨5,4294443008,certify (ns := bank5) (rs := [(1,false,79,144501),(1,true,80,144809),(2,false,79,144437),(2,true,80,144808),(4,false,76,158408),(4,true,81,144296),(8,false,76,158344),(8,true,81,140200),(16,false,82,218760),(16,true,83,218760),(3,false,69,19802),(3,true,70,18101),(5,false,64,19801),(5,true,65,18345),(9,false,64,19793),(9,true,65,17833),(17,false,53,27345),(17,true,54,27345),(6,false,64,19800),(6,true,65,18344),(10,false,64,19792),(10,true,65,17832),(18,false,53,27344),(18,true,54,27344),(12,false,70,19784),(12,true,73,17320),(20,false,37,27336),(20,true,38,27336),(24,false,37,27272),(24,true,38,27272)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved4_30 : Node 2 := ⟨5,4278124032,certify (ns := bank5) (rs := [(1,false,77,146769),(1,true,82,144501),(2,false,77,146768),(2,true,82,144437),(4,false,77,146760),(4,true,82,143925),(8,false,84,219272),(8,true,85,139829),(16,false,84,218760),(16,true,85,107061),(3,false,53,18346),(3,true,60,10485),(5,false,53,18345),(5,true,60,6389),(9,false,10,27409),(9,true,19,19793),(17,false,10,27345),(17,true,19,15697),(6,false,53,18344),(6,true,60,2293),(10,false,10,27408),(10,true,19,19792),(18,false,10,27344),(18,true,19,15696),(12,false,10,27400),(12,true,19,19784),(20,false,10,27336),(20,true,19,15688),(24,false,53,27272),(24,true,54,27272)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved4_31 : Node 2 := ⟨5,4261412864,certify (ns := bank5) (rs := [(1,false,78,146769),(1,true,83,144501),(2,false,78,146768),(2,true,83,144437),(4,false,78,146760),(4,true,83,143925),(8,false,86,158344),(8,true,87,219272),(16,false,86,125576),(16,true,87,218760),(3,false,54,18346),(3,true,61,18101),(5,false,54,18345),(5,true,61,18037),(9,false,55,19793),(9,true,56,27409),(17,false,55,15697),(17,true,56,27345),(6,false,54,18344),(6,true,61,17973),(10,false,55,19792),(10,true,56,27408),(18,false,55,15696),(18,true,56,27344),(12,false,55,19784),(12,true,56,27400),(20,false,55,15688),(20,true,56,27336),(24,false,53,27272),(24,true,54,27272)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved4_32 : Node 2 := ⟨5,4292870144,certify (ns := bank5) (rs := [(1,false,88,144809),(1,true,89,144501),(2,false,88,144808),(2,true,89,144437),(4,false,90,146760),(4,true,91,146760),(8,false,79,158344),(8,true,92,142664),(16,false,93,125576),(16,true,94,218760),(3,false,71,18101),(3,true,72,18346),(5,false,64,19801),(5,true,65,18345),(9,false,70,19793),(9,true,73,17833),(17,false,66,27345),(17,true,67,27345),(6,false,64,19800),(6,true,65,18344),(10,false,70,19792),(10,true,73,17832),(18,false,66,27344),(18,true,67,27344),(12,false,55,19784),(12,true,56,27400),(20,false,53,27336),(20,true,54,27336),(24,false,37,27272),(24,true,38,27272)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved4_33 : Node 2 := ⟨5,4286578688,certify (ns := bank5) (rs := [(1,false,91,144501),(1,true,95,146769),(2,false,91,144437),(2,true,95,146768),(4,false,91,143925),(4,true,95,146760),(8,false,80,158344),(8,true,96,158344),(16,false,97,125576),(16,true,98,218760),(3,false,71,18101),(3,true,72,18346),(5,false,71,18037),(5,true,72,18345),(9,false,55,19793),(9,true,56,27409),(17,false,60,15697),(17,true,61,27345),(6,false,71,17973),(6,true,72,18344),(10,false,55,19792),(10,true,56,27408),(18,false,60,15696),(18,true,61,27344),(12,false,55,19784),(12,true,56,27400),(20,false,60,15688),(20,true,61,27336),(24,false,37,27272),(24,true,38,27272)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved4_34 : Node 2 := ⟨5,3938451456,certify (ns := bank5) (rs := [(1,false,92,144501),(1,true,96,140203),(2,false,92,140853),(2,true,96,143786),(4,false,92,136757),(4,true,96,143785),(8,false,92,132213),(8,true,96,140200),(16,false,99,107061),(16,true,100,218760),(3,false,62,19802),(3,true,63,27418),(5,false,62,19801),(5,true,63,27417),(9,false,70,19793),(9,true,73,17833),(17,false,60,15697),(17,true,61,27345),(6,false,70,19800),(6,true,73,18344),(10,false,62,19792),(10,true,63,27408),(18,false,60,11608),(18,true,61,27288),(12,false,62,19784),(12,true,63,27400),(20,false,60,7512),(20,true,61,27224),(24,false,60,3409),(24,true,61,27153)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved4_35 : Node 2 := ⟨5,4293953664,certify (ns := bank5) (rs := [(1,false,93,144501),(1,true,97,144809),(2,false,93,144437),(2,true,97,144808),(4,false,85,158408),(4,true,101,118088),(8,false,85,158344),(8,true,101,85320),(16,false,82,109896),(16,true,99,59930),(3,false,53,13740),(3,true,60,18101),(5,false,51,17323),(5,true,52,18345),(9,false,51,17322),(9,true,52,17833),(17,false,66,27345),(17,true,67,27345),(6,false,51,16811),(6,true,52,18344),(10,false,51,16810),(10,true,52,17832),(18,false,66,27344),(18,true,67,27344),(12,false,60,19784),(12,true,61,27400),(20,false,11,27336),(20,true,22,27336),(24,false,11,27272),(24,true,22,27272)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved4_36 : Node 2 := ⟨5,4160749568,certify (ns := bank5) (rs := [(1,false,94,144501),(1,true,98,144809),(2,false,94,144437),(2,true,98,144808),(4,false,83,146760),(4,true,100,144296),(8,false,102,142664),(8,true,103,219272),(16,false,102,109896),(16,true,103,218760),(3,false,54,18346),(3,true,61,18101),(5,false,67,18345),(5,true,68,27417),(9,false,62,19793),(9,true,63,27409),(17,false,62,15697),(17,true,63,27345),(6,false,67,18344),(6,true,68,27416),(10,false,62,19792),(10,true,63,27408),(18,false,62,15696),(18,true,63,27344),(12,false,55,19784),(12,true,56,27400),(20,false,55,15688),(20,true,56,27336),(24,false,60,11592),(24,true,61,27272)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved4_37 : Node 2 := ⟨5,4007657472,certify (ns := bank5) (rs := [(1,false,86,144809),(1,true,102,136885),(2,false,86,144808),(2,true,102,132789),(4,false,86,135595),(4,true,102,143925),(8,false,86,135594),(8,true,102,139829),(16,false,104,218760),(16,true,105,218760),(3,false,62,19802),(3,true,63,27418),(5,false,70,19801),(5,true,73,18345),(9,false,70,19793),(9,true,73,17833),(17,false,66,27345),(17,true,67,27345),(6,false,70,19800),(6,true,73,18344),(10,false,70,19792),(10,true,73,17832),(18,false,66,27344),(18,true,67,27344),(12,false,62,19784),(12,true,63,27400),(20,false,66,27203),(20,true,67,27203),(24,false,66,27202),(24,true,67,27202)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved4_38 : Node 2 := ⟨5,3758096384,certify (ns := bank5) (rs := [(1,false,87,144809),(1,true,103,144501),(2,false,87,144808),(2,true,103,144437),(4,false,105,146760),(4,true,106,219336),(8,false,105,142664),(8,true,106,219272),(16,false,105,109896),(16,true,106,218760),(3,false,63,18101),(3,true,74,27418),(5,false,67,18345),(5,true,68,27417),(9,false,67,17833),(9,true,68,27409),(17,false,67,13737),(17,true,68,27345),(6,false,67,18344),(6,true,68,27416),(10,false,67,17832),(10,true,68,27408),(18,false,67,13736),(18,true,68,27344),(12,false,62,19784),(12,true,63,27400),(20,false,62,15688),(20,true,63,27336),(24,false,62,11592),(24,true,63,27272)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved4_39 : Node 2 := ⟨5,2147483648,certify (ns := bank5) (rs := [(1,false,106,144501),(1,true,107,219345),(2,false,106,144437),(2,true,107,219344),(4,false,106,143925),(4,true,107,219336),(8,false,106,139829),(8,true,107,219272),(16,false,106,107061),(16,true,107,218760),(3,false,63,18101),(3,true,74,27418),(5,false,63,18037),(5,true,74,27417),(9,false,63,17525),(9,true,74,27409),(17,false,63,13429),(17,true,74,27345),(6,false,63,17973),(6,true,74,27416),(10,false,63,17461),(10,true,74,27408),(18,false,63,13365),(18,true,74,27344),(12,false,63,16949),(12,true,74,27400),(20,false,63,12853),(20,true,74,27336),(24,false,63,8757),(24,true,74,27272)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def bank4 : List (Node 2) := [proved4_0,proved4_1,proved4_2,proved4_3,proved4_4,proved4_5,proved4_6,proved4_7,proved4_8,proved4_9,proved4_10,proved4_11,proved4_12,proved4_13,proved4_14,proved4_15,proved4_16,proved4_17,proved4_18,proved4_19,proved4_20,proved4_21,proved4_22,proved4_23,proved4_24,proved4_25,proved4_26,proved4_27,proved4_28,proved4_29,proved4_30,proved4_31,proved4_32,proved4_33,proved4_34,proved4_35,proved4_36,proved4_37,proved4_38,proved4_39]

set_option maxRecDepth 10000 in
def proved3_0 : Node 3 := ⟨4,65534,certify (ns := bank4) (rs := [(1,false,0,22737),(1,true,1,13420),(2,false,0,22736),(2,true,1,13356),(4,false,0,22728),(4,true,1,12844),(8,false,0,22664),(8,true,1,8748),(3,false,2,2842),(3,true,3,1708),(5,false,2,2841),(5,true,3,1644),(9,false,2,2833),(9,true,3,1132),(6,false,2,2840),(6,true,3,1580),(10,false,2,2832),(10,true,3,1068),(12,false,2,2824),(12,true,3,556)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved3_1 : Node 3 := ⟨4,65528,certify (ns := bank4) (rs := [(1,false,4,13420),(1,true,5,13665),(2,false,4,13356),(2,true,5,13664),(4,false,1,22728),(4,true,6,13152),(8,false,1,22664),(8,true,6,9056),(3,false,2,2842),(3,true,3,1708),(5,false,7,2841),(5,true,8,1889),(9,false,7,2833),(9,true,8,1377),(6,false,7,2840),(6,true,8,1888),(10,false,7,2832),(10,true,8,1376),(12,false,3,2824),(12,true,9,864)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved3_2 : Node 3 := ⟨3,254,certify (ns := bank4) (rs := [(1,false,2,2257),(1,true,3,1123),(2,false,2,2256),(2,true,3,1059),(4,false,2,2248),(4,true,3,547)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved3_3 : Node 3 := ⟨3,248,certify (ns := bank4) (rs := [(1,false,10,1123),(1,true,11,1305),(2,false,10,1059),(2,true,11,1304),(4,false,3,2248),(4,true,9,792)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved3_4 : Node 3 := ⟨4,65504,certify (ns := bank4) (rs := [(1,false,12,13665),(1,true,13,13420),(2,false,12,13664),(2,true,13,13356),(4,false,14,15112),(4,true,15,15112),(8,false,4,22664),(8,true,16,11016),(3,false,10,1708),(3,true,11,1890),(5,false,7,2841),(5,true,8,1889),(9,false,3,2833),(9,true,9,1377),(6,false,7,2840),(6,true,8,1888),(10,false,3,2832),(10,true,9,1376),(12,false,17,2824),(12,true,18,2824)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved3_5 : Node 3 := ⟨4,65408,certify (ns := bank4) (rs := [(1,false,15,13420),(1,true,19,15121),(2,false,15,13356),(2,true,19,15120),(4,false,15,12844),(4,true,19,15112),(8,false,5,22664),(8,true,20,22664),(3,false,10,1708),(3,true,11,1890),(5,false,10,1644),(5,true,11,1889),(9,false,17,2833),(9,true,18,2833),(6,false,10,1580),(6,true,11,1888),(10,false,17,2832),(10,true,18,2832),(12,false,17,2824),(12,true,18,2824)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved3_6 : Node 3 := ⟨4,60096,certify (ns := bank4) (rs := [(1,false,16,13420),(1,true,20,9059),(2,false,16,9772),(2,true,20,12642),(4,false,16,5676),(4,true,20,12641),(8,false,16,1132),(8,true,20,9056),(3,false,21,2842),(3,true,22,2842),(5,false,21,2841),(5,true,22,2841),(9,false,3,2833),(9,true,9,1377),(6,false,3,2840),(6,true,9,1888),(10,false,21,2832),(10,true,22,2832),(12,false,21,2824),(12,true,22,2824)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved3_7 : Node 3 := ⟨3,252,certify (ns := bank4) (rs := [(1,false,17,1123),(1,true,17,1123),(2,false,7,2256),(2,true,8,1304),(4,false,7,2248),(4,true,8,792)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved3_8 : Node 3 := ⟨3,192,certify (ns := bank4) (rs := [(1,false,18,1123),(1,true,18,1123),(2,false,23,1304),(2,true,24,2256),(4,false,23,792),(4,true,24,2248)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved3_9 : Node 3 := ⟨3,224,certify (ns := bank4) (rs := [(1,false,25,1305),(1,true,26,1123),(2,false,25,1304),(2,true,26,1059),(4,false,21,2248),(4,true,22,2248)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved3_10 : Node 3 := ⟨3,128,certify (ns := bank4) (rs := [(1,false,22,1123),(1,true,27,2257),(2,false,22,1059),(2,true,27,2256),(4,false,22,547),(4,true,27,2248)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved3_11 : Node 3 := ⟨4,65024,certify (ns := bank4) (rs := [(1,false,28,15121),(1,true,29,13420),(2,false,28,15120),(2,true,29,13356),(4,false,28,15112),(4,true,29,12844),(8,false,30,22664),(8,true,31,22664),(3,false,25,1890),(3,true,26,1708),(5,false,25,1889),(5,true,26,1644),(9,false,17,2833),(9,true,18,2833),(6,false,25,1888),(6,true,26,1580),(10,false,17,2832),(10,true,18,2832),(12,false,17,2824),(12,true,18,2824)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved3_12 : Node 3 := ⟨4,63488,certify (ns := bank4) (rs := [(1,false,32,13420),(1,true,33,13665),(2,false,32,13356),(2,true,33,13664),(4,false,29,15112),(4,true,34,13152),(8,false,35,11016),(8,true,36,22664),(3,false,25,1890),(3,true,26,1708),(5,false,23,1889),(5,true,24,2841),(9,false,21,2833),(9,true,22,2833),(6,false,23,1888),(6,true,24,2840),(10,false,21,2832),(10,true,22,2832),(12,false,17,2824),(12,true,18,2824)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved3_13 : Node 3 := ⟨4,61152,certify (ns := bank4) (rs := [(1,false,30,13665),(1,true,35,5804),(2,false,30,13664),(2,true,35,1708),(4,false,30,4451),(4,true,35,12844),(8,false,30,4450),(8,true,35,8748),(3,false,21,2842),(3,true,22,2842),(5,false,3,2841),(5,true,9,1889),(9,false,3,2833),(9,true,9,1377),(6,false,3,2840),(6,true,9,1888),(10,false,3,2832),(10,true,9,1376),(12,false,21,2824),(12,true,22,2824)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved3_14 : Node 3 := ⟨4,57344,certify (ns := bank4) (rs := [(1,false,31,13665),(1,true,36,13420),(2,false,31,13664),(2,true,36,13356),(4,false,37,15112),(4,true,38,22728),(8,false,37,11016),(8,true,38,22664),(3,false,22,1708),(3,true,27,2842),(5,false,23,1889),(5,true,24,2841),(9,false,23,1377),(9,true,24,2833),(6,false,23,1888),(6,true,24,2840),(10,false,23,1376),(10,true,24,2832),(12,false,21,2824),(12,true,22,2824)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved3_15 : Node 3 := ⟨4,32768,certify (ns := bank4) (rs := [(1,false,38,13420),(1,true,39,22737),(2,false,38,13356),(2,true,39,22736),(4,false,38,12844),(4,true,39,22728),(8,false,38,8748),(8,true,39,22664),(3,false,22,1708),(3,true,27,2842),(5,false,22,1644),(5,true,27,2841),(9,false,22,1132),(9,true,27,2833),(6,false,22,1580),(6,true,27,2840),(10,false,22,1068),(10,true,27,2832),(12,false,22,556),(12,true,27,2824)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def bank3 : List (Node 3) := [proved3_0,proved3_1,proved3_2,proved3_3,proved3_4,proved3_5,proved3_6,proved3_7,proved3_8,proved3_9,proved3_10,proved3_11,proved3_12,proved3_13,proved3_14,proved3_15]

set_option maxRecDepth 10000 in
def proved2_0 : Node 4 := ⟨3,254,certify (ns := bank3) (rs := [(1,false,0,2257),(1,true,1,1123),(2,false,0,2256),(2,true,1,1059),(4,false,0,2248),(4,true,1,547),(3,false,2,282),(3,true,3,163),(5,false,2,281),(5,true,3,99),(6,false,2,280),(6,true,3,35)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved2_1 : Node 4 := ⟨3,248,certify (ns := bank3) (rs := [(1,false,4,1123),(1,true,5,1305),(2,false,4,1059),(2,true,5,1304),(4,false,1,2248),(4,true,6,792),(3,false,2,282),(3,true,3,163),(5,false,7,281),(5,true,8,281),(6,false,7,280),(6,true,8,280)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved2_2 : Node 4 := ⟨2,14,certify (ns := bank3) (rs := [(1,false,2,209),(1,true,3,90),(2,false,2,208),(2,true,3,26)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved2_3 : Node 4 := ⟨2,8,certify (ns := bank3) (rs := [(1,false,9,90),(1,true,10,209),(2,false,9,26),(2,true,10,208)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved2_4 : Node 4 := ⟨3,224,certify (ns := bank3) (rs := [(1,false,11,1305),(1,true,12,1123),(2,false,11,1304),(2,true,12,1059),(4,false,13,2248),(4,true,14,2248),(3,false,9,163),(3,true,10,282),(5,false,7,281),(5,true,8,281),(6,false,7,280),(6,true,8,280)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved2_5 : Node 4 := ⟨3,128,certify (ns := bank3) (rs := [(1,false,14,1123),(1,true,15,2257),(2,false,14,1059),(2,true,15,2256),(4,false,14,547),(4,true,15,2248),(3,false,9,163),(3,true,10,282),(5,false,9,99),(5,true,10,281),(6,false,9,35),(6,true,10,280)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def bank2 : List (Node 4) := [proved2_0,proved2_1,proved2_2,proved2_3,proved2_4,proved2_5]

set_option maxRecDepth 10000 in
def proved1_0 : Node 5 := ⟨2,14,certify (ns := bank2) (rs := [(1,false,0,209),(1,true,1,90),(2,false,0,208),(2,true,1,26),(3,false,2,26),(3,true,3,26)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def proved1_1 : Node 5 := ⟨2,8,certify (ns := bank2) (rs := [(1,false,4,90),(1,true,5,209),(2,false,4,26),(2,true,5,208),(3,false,2,26),(3,true,3,26)]) (baseSmall (by decide)) (by decide +kernel)⟩

set_option maxRecDepth 10000 in
def bank1 : List (Node 5) := [proved1_0,proved1_1]

set_option maxRecDepth 10000 in
def proved0_0 : Node 6 := ⟨1,2,certify (ns := bank1) (rs := [(1,false,0,17),(1,true,1,17)]) (baseSmall (by decide)) (by decide +kernel)⟩

end PEqualNP.Outside.L_meta_61289_aux

open PEqualNP.Outside.L_meta_61289_aux in
theorem PEqualNP.Outside.L_meta_61289 : (¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 6 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 28809313 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})})) := by
  rintro ⟨gs,length,mem⟩
  let env : ℕ → Mat := fun _ => goalSet
  apply proved0_0.checked gs length env
  · intro p
    have identity : ∀ b : Bool, (2:ℕ).testBit (code 1 (fun _ => b))=b := by decide
    change (2:ℕ).testBit (code 1 (fun _ => bit goalSet p))=goalBit p
    rw [identity]
    cases h : goalBit p <;> simp [bit,goalSet,h]
  · intro i hi
    exact mem
