import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115441

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev X := Fin 7 → Bool
abbrev Sig := X → Bool
def cn (b : Bool) : Sig := fun _ => b
def ng (a : Sig) : Sig := fun x => !(a x)
def ab (a b : Sig) : Sig := fun x => a x && b x
def aug (S : Set Sig) (u : Sig) : Set Sig := {w | w = u ∨ w = ng u ∨ w ∈ S}
def Free (S : Set Sig) := (∀ b, cn b ∈ S) ∧ ∀ u ∈ S, ng u ∈ S
def sub (p : X → X) (u : Sig) : Sig := fun x => u (p x)
def Fits (p : X → X) (S V : Set Sig) := ∀ u ∈ S, sub p u ∈ V

lemma nn (a : Sig) : ng (ng a) = a := by funext x; simp [ng]
lemma augOld {S : Set Sig} {a : Sig} (ha : a ∈ S) (u : Sig) : a ∈ aug S u := Or.inr (Or.inr ha)
lemma augFree {S : Set Sig} (h : Free S) (u : Sig) : Free (aug S u) := by
  refine ⟨fun b => augOld (h.1 b) _, ?_⟩
  intro t ht
  rcases ht with rfl | rfl | ht
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl (nn _)
  · exact augOld (h.2 _ ht) _
lemma exchange (S : Set Sig) (a b : Sig) : aug (aug S a) b = aug (aug S b) a := by
  ext w; simp only [aug, Set.mem_ofPred_eq]; tauto
lemma fitsGrow {p : X → X} {S V : Set Sig} (h : Fits p S V) (w : Sig) :
    Fits p (aug S w) (aug V (sub p w)) := by
  intro t ht
  rcases ht with rfl | rfl | ht
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact augOld (h _ ht) _
lemma fitsFree {p : X → X} {S V : Set Sig} (h : Fits p S V) (v : Free V) {w : Sig} (hw : sub p w ∈ V) : Fits p (aug S w) V := by
  intro t ht; rcases ht with rfl | rfl | ht
  · exact hw
  · exact v.2 _ hw
  · exact h _ ht

inductive Can : Set Sig → Sig → Nat → Prop where
  | done {S t k} : t ∈ S → Can S t k
  | gate {S t k a b} : a ∈ S → b ∈ S → Can (aug S (ab a b)) t k → Can S t (k+1)

lemma mapped {p : X → X} {S V : Set Sig} {t : Sig} {k : Nat} (h : Can S t k) (v : Fits p S V) : Can V (sub p t) k := by
  induction h generalizing V with
  | done e => exact .done (v _ e)
  | gate a b tail ih => exact .gate (v _ a) (v _ b) (ih (fitsGrow v _))

lemma agree {S : Set Sig} {t : Sig} {k : Nat} (h : Can S t k) (x y : X) (hxy : ∀ a ∈ S, a x = a y) : t x = t y := by
  induction h with
  | done e => exact hxy _ e
  | @gate S t k a b ha hb _ ih =>
    apply ih
    intro w hw
    rcases hw with rfl | rfl | hw
    · simp [ab,hxy a ha,hxy b hb]
    · simp [ng,ab,hxy a ha,hxy b hb]
    · exact hxy _ hw

lemma andFixed {p : X → X} {a b : Sig} {V : Set Sig} (fv : Free V) (ha : sub p a ∈ V) (hb : sub p b ∈ V)
    (hc : (∃ z, sub p a = cn z) ∨ ∃ z, sub p b = cn z) : sub p (ab a b) ∈ V := by
  rcases hc with ⟨z,h⟩ | ⟨z,h⟩
  · have eq : sub p (ab a b) = ab (cn z) (sub p b) := congrArg (fun w => ab w (sub p b)) h
    rw [eq]; cases z
    · exact fv.1 false
    · rwa [show ab (cn true) (sub p b) = sub p b by funext x; simp [ab,cn]]
  · have eq : sub p (ab a b) = ab (sub p a) (cn z) := congrArg (fun w => ab (sub p a) w) h
    rw [eq]; cases z
    · rw [show ab (sub p a) (cn false) = cn false by funext x; simp [ab,cn]]; exact fv.1 false
    · rwa [show ab (sub p a) (cn true) = sub p a by funext x; simp [ab,cn]]

lemma signedFixed {p : X → X} {w a : Sig} {c : Bool} (hw : sub p w = cn c) (h : a=w ∨ a=ng w) : ∃ z, sub p a = cn z := by
  rcases h with rfl | rfl
  · exact ⟨_,hw⟩
  · exact ⟨!c,congrArg ng hw⟩

lemma removeOne (p : X → X) (w t : Sig) {c : Bool} (hw : sub p w = cn c) (k : Nat) (S V : Set Sig)
    (fv : Free V) (hm : Fits p S V) (h : Can (aug S w) t k) :
    Can S t k ∨ t=w ∨ t=ng w ∨ ∃ l, l+1 ≤ k ∧ Can V (sub p t) l := by
  induction k generalizing S V with
  | zero =>
    cases h with | done ht => rcases ht with e | e | e <;> first | exact Or.inl (.done e) | tauto
  | succ k ih =>
    cases h with
    | done ht => rcases ht with e | e | e <;> first | exact Or.inl (.done e) | tauto
    | @gate _ _ _ a b ha hb tail =>
      by_cases good : a ∈ S ∧ b ∈ S
      · rw [exchange] at tail
        rcases ih (aug S (ab a b)) (aug V (sub p (ab a b))) (augFree fv _) (fitsGrow hm _) tail with r | r | r | ⟨l,hl,r⟩
        · exact Or.inl (.gate good.1 good.2 r)
        · tauto
        · tauto
        · exact Or.inr (Or.inr (Or.inr ⟨l+1,by omega,.gate (hm _ good.1) (hm _ good.2) r⟩))
      · have hv : Fits p (aug S w) V := fitsFree hm fv (hw ▸ fv.1 c)
        have abfix : (a=w ∨ a=ng w) ∨ b=w ∨ b=ng w := by
          change a=w ∨ a=ng w ∨ a ∈ S at ha
          change b=w ∨ b=ng w ∨ b ∈ S at hb
          tauto
        have r := andFixed fv (hv _ ha) (hv _ hb) (abfix.imp (signedFixed hw) (signedFixed hw))
        exact Or.inr (Or.inr (Or.inr ⟨k,by omega,mapped tail (fitsFree hv fv r)⟩))

lemma forcedZero {p : Bool → X → X} {w a b : Sig} (pw : ∀ c, sub (p c) w = cn c)
    (h : (a=w ∨ a=ng w) ∨ b=w ∨ b=ng w) : ∃ c, sub (p c) (ab a b) = cn false := by
  rcases h with (rfl | rfl) | rfl | rfl
  · refine ⟨false,?_⟩; change ab (sub (p false) _) _ = _; rw [pw]; rfl
  · refine ⟨true,?_⟩; change ab (ng (sub (p true) _)) _ = _; rw [pw]; rfl
  · refine ⟨false,?_⟩; change ab _ (sub (p false) _) = _; rw [pw]; funext x; simp [ab,cn]
  · refine ⟨true,?_⟩; change ab _ (ng (sub (p true) _)) = _; rw [pw]; funext x; simp [ab,ng,cn]

lemma removeTwo (p : Bool → X → X) (w t : Sig) (pw : ∀ c, sub (p c) w = cn c)
    (nt : ∀ c z, sub (p c) t ≠ cn z) (k : Nat) (S : Set Sig) (V : Bool → Set Sig)
    (fv : ∀ c, Free (V c)) (hm : ∀ c, Fits (p c) S (V c)) (h : Can (aug S w) t k) :
    Can S t k ∨ t=w ∨ t=ng w ∨ (∃ l<k, Can (aug S w) t l) ∨ ∃ c l, l+2 ≤ k ∧ Can (V c) (sub (p c) t) l := by
  induction k generalizing S V with
  | zero =>
    cases h with | done ht => rcases ht with e | e | e <;> first | exact Or.inl (.done e) | tauto
  | succ k ih =>
    cases h with
    | done ht => rcases ht with e | e | e <;> first | exact Or.inl (.done e) | tauto
    | @gate _ _ _ a b ha hb tail =>
      by_cases good : a ∈ S ∧ b ∈ S
      · rw [exchange] at tail
        rcases ih (aug S (ab a b)) (fun c => aug (V c) (sub (p c) (ab a b))) (fun c => augFree (fv c) _) (fun c => fitsGrow (hm c) _) tail with r | r | r | ⟨l,hl,r⟩ | ⟨c,l,hl,r⟩
        · exact Or.inl (.gate good.1 good.2 r)
        · tauto
        · tauto
        · rw [exchange] at r
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨l+1,by omega,.gate ha hb r⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c,l+1,by omega,.gate (hm c _ good.1) (hm c _ good.2) r⟩)))
      · have abfix : (a=w ∨ a=ng w) ∨ b=w ∨ b=ng w := by
          change a=w ∨ a=ng w ∨ a ∈ S at ha
          change b=w ∨ b=ng w ∨ b ∈ S at hb
          tauto
        obtain ⟨c,hc⟩ := forcedZero pw abfix
        have hfit : Fits (p c) (aug S w) (V c) := fitsFree (hm c) (fv c) (pw c ▸ (fv c).1 c)
        rcases removeOne (p c) (ab a b) t hc k (aug S w) (V c) (fv c) hfit tail with r | e | e | ⟨l,hl,r⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k,by omega,r⟩)))
        · exact (nt c false ((congrArg (sub (p c)) e).trans hc)).elim
        · exact (nt c true ((congrArg (sub (p c)) e).trans (congrArg ng hc))).elim
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c,l,by omega,r⟩)))


def raw (i : Fin 7) : Sig := fun x => x i
def fix (i : Fin 7) (c : Bool) (x : X) : X := Function.update x i c
def base : Set Sig := {w | (∃ c, w=cn c) ∨ ∃ i, w=raw i ∨ w=ng (raw i)}
def sans (i : Fin 7) : Set Sig := {w | (∃ c, w=cn c) ∨ ∃ j, j≠i ∧ (w=raw j ∨ w=ng (raw j))}
def Bound (t : Sig) (m : Nat) := ∀ k, Can base t k → m ≤ k
def Varies (t : Sig) := ∃ x y, t x ≠ t y
def Essential (t : Sig) (i : Fin 7) := ∃ x, t (fix i false x) ≠ t (fix i true x)

lemma baseFree : Free base := by
  refine ⟨fun b => Or.inl ⟨b,rfl⟩,?_⟩
  intro t ht
  rcases ht with ⟨c,rfl⟩ | ⟨i,rfl | rfl⟩
  · exact Or.inl ⟨!c,rfl⟩
  · exact Or.inr ⟨i,Or.inr rfl⟩
  · exact Or.inr ⟨i,Or.inl (nn _)⟩
lemma splitBase (i : Fin 7) : base = aug (sans i) (raw i) := by
  ext w; constructor
  · rintro (hc | ⟨j,hj⟩)
    · exact augOld (Or.inl hc : w ∈ sans i) _
    · by_cases eq : j=i
      · subst j; rcases hj with e|e; exact Or.inl e; exact Or.inr (Or.inl e)
      · exact augOld (Or.inr ⟨j,eq,hj⟩ : w ∈ sans i) _
  · rintro (rfl | rfl | hc | ⟨j,_,hj⟩)
    · exact Or.inr ⟨i,Or.inl rfl⟩
    · exact Or.inr ⟨i,Or.inr rfl⟩
    · exact Or.inl hc
    · exact Or.inr ⟨j,hj⟩
lemma fixRaw (i : Fin 7) (c : Bool) : sub (fix i c) (raw i) = cn c := by funext x; simp [sub,fix,raw,cn]
lemma mappedOmit (i : Fin 7) (c : Bool) : Fits (fix i c) (sans i) base := by
  intro w hw
  rcases hw with ⟨d,rfl⟩ | ⟨j,hj,rfl | rfl⟩
  · exact baseFree.1 d
  · exact Or.inr ⟨j,Or.inl (by funext x; simp [sub,fix,raw,hj])⟩
  · exact Or.inr ⟨j,Or.inr (by funext x; simp [sub,fix,raw,hj,ng])⟩
lemma cannotOmit {t : Sig} {i : Fin 7} (e : Essential t i) {k : Nat} (h : Can (sans i) t k) : False := by
  obtain ⟨x,hx⟩ := e
  apply hx; apply agree h; intro w hw
  rcases hw with ⟨c,rfl⟩ | ⟨j,hj,rfl | rfl⟩
  · rfl
  · simp [raw,fix,hj]
  · simp [raw,ng,fix,hj]
lemma variesNotConst {t : Sig} (v : Varies t) (b : Bool) : t ≠ cn b := by
  obtain ⟨x,y,h⟩ := v; rintro rfl; exact h rfl
lemma notPin {t : Sig} {i : Fin 7} {c : Bool} (v : Varies (sub (fix i c) t)) (h : t=raw i ∨ t=ng (raw i)) : False := by
  rcases signedFixed (fixRaw i c) h with ⟨b,hb⟩; exact variesNotConst v b hb
lemma floorOne {t : Sig} (i : Fin 7) (b c : Bool) {m : Nat} (e : Essential t i)
    (v : Varies (sub (fix i c) t)) (hm : Bound (sub (fix i b) t) m) : Bound t (m+1) := by
  intro k hk; rw [splitBase i] at hk
  rcases removeOne (fix i b) (raw i) t (fixRaw i b) k (sans i) base baseFree (mappedOmit i b) hk with h|h|h|⟨l,hl,h⟩
  · exact (cannotOmit e h).elim
  · exact (notPin v (Or.inl h)).elim
  · exact (notPin v (Or.inr h)).elim
  · have := hm _ h; omega
lemma floorTwo {t : Sig} (i : Fin 7) {m : Nat} (e : Essential t i) (v : ∀ c, Varies (sub (fix i c) t))
    (hm : ∀ c, Bound (sub (fix i c) t) m) : Bound t (m+2) := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk; rw [splitBase i] at hk
    rcases removeTwo (fix i) (raw i) t (fixRaw i) (fun c => variesNotConst (v c)) k (sans i) (fun _ => base) (fun _ => baseFree) (mappedOmit i) hk with h|h|h|⟨l,hl,h⟩|⟨c,l,hl,h⟩
    · exact (cannotOmit e h).elim
    · exact (notPin (v false) (Or.inl h)).elim
    · exact (notPin (v false) (Or.inr h)).elim
    · rw [←splitBase i] at h; exact (ih l hl h).trans (Nat.le_of_lt hl)
    · have := hm c l h; omega
lemma floorWeak {t : Sig} {a b : Nat} (h : Bound t a) (hle : b ≤ a) : Bound t b := fun k hk => hle.trans (h k hk)
lemma floorZero (t : Sig) : Bound t 0 := fun _ _ => Nat.zero_le _

def ev (g : Gate) (l : List Bool) := g.op.eval (g.inputs.map fun i => l.getD i false)
def run (gs : List Gate) (l : List Bool) := gs.foldl (fun w g => w ++ [ev g w]) l
def counted (g : Gate) : Bool := match g.op with | .not => false | _ => true

lemma snocBit (a : List Bool) (v : Bool) (i : Nat) :
    (a ++ [v]).getD i false = if i = a.length then v else a.getD i false := by
  by_cases lt : i < a.length
  · simp [Nat.ne_of_lt lt, List.getD, List.getElem?_append_left lt]
  by_cases eq : i = a.length
  · subst i; simp [List.getD]
  have high : (a ++ [v]).length ≤ i := by simp; omega
  rw [ite_eq_right eq, List.getD_eq_default _ _ high, List.getD_eq_default a false (by omega)]

lemma Can.pay {S : Set Sig} {t : Sig} {j : Nat} (h : Can S t j) : Can S t (j+1) := by
  induction h with
  | done e => exact .done e
  | gate a b _ ih => exact .gate a b ih

lemma consume {S : Set Sig} (fs : Free S) (e : X → List Bool) (old : ∀ i, (fun x => (e x).getD i false) ∈ S)
    (g : Gate) (fg : (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2)
    {t : Sig} {k : Nat} (cont : ∀ V : Set Sig, Free V → S ⊆ V → (fun x => ev g (e x)) ∈ V → Can V t k) :
    Can S t (if counted g then k+1 else k) := by
  obtain ⟨op,is⟩ := g
  rcases fg with ⟨ho,hl⟩
  change op = .and ∨ op = .or ∨ op = .not at ho
  change is.length ≤ 2 at hl
  let w := fun i : Nat => fun x : X => (e x).getD i false
  have pay {j : Nat} (h : Can S t j) : Can S t (j+1) := Can.pay h
  rcases ho with rfl | rfl | rfl
  · cases is with
    | nil => exact pay (cont S fs (fun _ h => h) (fs.1 true))
    | cons i l => cases l with
      | nil =>
        apply pay; apply cont S fs (fun _ h => h)
        simpa [ev,GateOp.eval] using old i
      | cons j l => cases l with
        | nil =>
          apply Can.gate (old i) (old j); apply cont _ (augFree _ _) (fun _ h => augOld h _)
          · apply Or.inl; funext x; simp [ev,ab,GateOp.eval]
          · exact fs
        | cons k ks => simp at hl
  · cases is with
    | nil => exact pay (cont S fs (fun _ h => h) (fs.1 false))
    | cons i l => cases l with
      | nil =>
        apply pay; apply cont S fs (fun _ h => h)
        simpa [ev,GateOp.eval] using old i
      | cons j l => cases l with
        | nil =>
          apply Can.gate (fs.2 _ (old i)) (fs.2 _ (old j)); apply cont _ (augFree fs _) (fun _ h => augOld h _)
          apply Or.inr; apply Or.inl; funext x
          cases (e x).getD i false <;> cases (e x).getD j false <;> simp_all [ev,GateOp.eval,ng,ab]
        | cons k ks => simp at hl
  · cases is with
    | nil => exact cont S fs (fun _ h => h) (fs.1 true)
    | cons i l => exact cont S fs (fun _ h => h) (fs.2 _ (old i))

lemma track (gs : List Gate) (legal : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2)
    (o : Nat) (e : X → List Bool) (l : Nat) (len : ∀ x, (e x).length = l) (S : Set Sig) (fs : Free S)
    (old : ∀ i, (fun x => (e x).getD i false) ∈ S) : Can S (fun x => (run gs (e x)).getD o false) (gs.countP counted) := by
  induction gs generalizing S e l with
  | nil => exact Can.done (old o)
  | cons g gs ih =>
    simp only [List.countP_cons]
    rw [show (fun x => (run (g::gs) (e x)).getD o false) = (fun x => (run gs (e x ++ [ev g (e x)])).getD o false) from rfl]
    rw [show gs.countP counted + (if counted g then 1 else 0) = (if counted g then gs.countP counted + 1 else gs.countP counted) by cases counted g <;> simp]
    apply consume fs e old g (legal _ (by simp))
    intro V fv inc new
    apply ih (fun q hq => legal _ (List.mem_cons_of_mem _ hq)) (fun x => e x ++ [ev g (e x)]) (l+1) (by intro x; simp [len]) V fv
    intro j
    by_cases h : j=l
    · simpa only [snocBit,len,ite_eq_left h] using new
    · simpa only [snocBit,len,ite_eq_right h] using inc (old j)

lemma circuitBound (C : Circuit) (fan : FanInTwo C) (t : Sig) (hc : ∀ x, C.eval (List.ofFn x) = t x) : Can base t (C.gates.countP counted) := by
  have law : ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 := fan
  have h := track C.gates law C.output List.ofFn 7 (fun _ => List.length_ofFn) base baseFree (by
    intro j
    by_cases hj : j<7
    · apply Or.inr; refine ⟨⟨j,hj⟩,Or.inl ?_⟩; funext x
      rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using hj), List.getElem_ofFn]; rfl
    · apply Or.inl; refine ⟨false,?_⟩; funext x; simp [List.getD,cn,hj])
  exact (show (fun x => (run C.gates (List.ofFn x)).getD C.output false) = t by funext x; exact hc x) ▸ h

lemma noSavings {t : Sig} {m : Nat} (lower : Bound t m) (W : Circuit) (fw : Monotone2 W) (small : W.size ≤ m+1)
    (correct : ∀ x, W.eval (List.ofFn x) = t x) :
    ∀ s, HasCircuitSize 7 t s → ∃ D : Circuit, Monotone2 D ∧ D.size ≤ s ∧ ∀ x, D.eval (List.ofFn x) = t x := by
  rintro s ⟨C,fan,size,hc⟩
  by_cases used : ∃ g ∈ C.gates, g.op = .not
  · obtain ⟨g,hg,hop⟩ := used
    have short : C.gates.countP counted < C.gates.length := List.countP_lt_length_iff.mpr ⟨g,hg,by simp [counted,hop]⟩
    have k := lower _ (circuitBound C fan t hc)
    change C.gates.length ≤ s at size
    exact ⟨W,fw,by omega,correct⟩
  · refine ⟨C,?_,size,hc⟩
    intro g hg; obtain ⟨ho,hl⟩ := fan g hg
    change g.op = .and ∨ g.op = .or ∨ g.op = .not at ho
    exact ⟨ho.elim Or.inl (fun v => Or.inr (v.resolve_right (fun h => used ⟨g,hg,h⟩))),hl⟩

def target (x : X) : Bool := Nat.testBit 317524101396768534278770314812604852736 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)
def mask (m : Nat) (i : Fin 7) := m.testBit i.val
def face1 : Sig := sub (fix 6 false) target
def face2 : Sig := sub (fix 4 false) face1
def face3 : Sig := sub (fix 2 true) face2
def face4 : Sig := sub (fix 1 false) face3
def face5 : Sig := sub (fix 0 true) face4
def face6 : Sig := sub (fix 3 false) face5
lemma loface6 : Bound face6 0 := floorZero _
lemma loface5 : Bound face5 1 := floorOne (t := face5) 3 false false ⟨mask 0, by decide +kernel⟩ ⟨mask 0, mask 32, by decide +kernel⟩ loface6
lemma loface4 : Bound face4 2 := floorOne (t := face4) 0 true true ⟨mask 8, by decide +kernel⟩ ⟨mask 0, mask 8, by decide +kernel⟩ loface5
def face7 : Sig := sub (fix 1 true) face3
def face8 : Sig := sub (fix 0 true) face7
def face9 : Sig := sub (fix 3 false) face8
lemma loface9 : Bound face9 0 := floorZero _
lemma loface8 : Bound face8 1 := floorOne (t := face8) 3 false false ⟨mask 0, by decide +kernel⟩ ⟨mask 0, mask 32, by decide +kernel⟩ loface9
lemma loface7 : Bound face7 2 := floorOne (t := face7) 0 true false ⟨mask 8, by decide +kernel⟩ ⟨mask 0, mask 32, by decide +kernel⟩ loface8
lemma loface3 : Bound face3 4 := by
  apply floorTwo (m := 2) 1 ⟨mask 32, by decide +kernel⟩
  · intro c; cases c
    · exact ⟨mask 0, mask 9, by decide +kernel⟩
    · exact ⟨mask 0, mask 9, by decide +kernel⟩
  · intro c; cases c
    · exact loface4
    · exact loface7
lemma loface2 : Bound face2 5 := floorOne (t := face2) 2 true false ⟨mask 33, by decide +kernel⟩ ⟨mask 0, mask 9, by decide +kernel⟩ loface3
def face10 : Sig := sub (fix 4 true) face1
def face11 : Sig := sub (fix 5 false) face10
def face12 : Sig := sub (fix 1 false) face11
def face13 : Sig := sub (fix 0 true) face12
def face14 : Sig := sub (fix 2 false) face13
lemma loface14 : Bound face14 0 := floorZero _
lemma loface13 : Bound face13 1 := floorOne (t := face13) 2 false false ⟨mask 0, by decide +kernel⟩ ⟨mask 0, mask 8, by decide +kernel⟩ loface14
lemma loface12 : Bound face12 2 := floorOne (t := face12) 0 true true ⟨mask 4, by decide +kernel⟩ ⟨mask 0, mask 4, by decide +kernel⟩ loface13
def face15 : Sig := sub (fix 1 true) face11
def face16 : Sig := sub (fix 0 true) face15
def face17 : Sig := sub (fix 2 false) face16
lemma loface17 : Bound face17 0 := floorZero _
lemma loface16 : Bound face16 1 := floorOne (t := face16) 2 false false ⟨mask 0, by decide +kernel⟩ ⟨mask 0, mask 8, by decide +kernel⟩ loface17
lemma loface15 : Bound face15 2 := floorOne (t := face15) 0 true false ⟨mask 8, by decide +kernel⟩ ⟨mask 0, mask 4, by decide +kernel⟩ loface16
lemma loface11 : Bound face11 4 := by
  apply floorTwo (m := 2) 1 ⟨mask 4, by decide +kernel⟩
  · intro c; cases c
    · exact ⟨mask 0, mask 5, by decide +kernel⟩
    · exact ⟨mask 0, mask 4, by decide +kernel⟩
  · intro c; cases c
    · exact loface12
    · exact loface15
lemma loface10 : Bound face10 5 := floorOne (t := face10) 5 false false ⟨mask 10, by decide +kernel⟩ ⟨mask 0, mask 5, by decide +kernel⟩ loface11
lemma loface1 : Bound face1 7 := by
  apply floorTwo (m := 5) 4 ⟨mask 5, by decide +kernel⟩
  · intro c; cases c
    · exact ⟨mask 0, mask 9, by decide +kernel⟩
    · exact ⟨mask 0, mask 5, by decide +kernel⟩
  · intro c; cases c
    · exact loface2
    · exact loface10
def face18 : Sig := sub (fix 6 true) target
def face19 : Sig := sub (fix 4 false) face18
def face20 : Sig := sub (fix 1 true) face19
def face21 : Sig := sub (fix 3 false) face20
def face22 : Sig := sub (fix 0 false) face21
def face23 : Sig := sub (fix 2 false) face22
lemma loface23 : Bound face23 0 := floorZero _
lemma loface22 : Bound face22 1 := floorOne (t := face22) 2 false true ⟨mask 32, by decide +kernel⟩ ⟨mask 0, mask 32, by decide +kernel⟩ loface23
lemma loface21 : Bound face21 2 := floorOne (t := face21) 0 false false ⟨mask 4, by decide +kernel⟩ ⟨mask 0, mask 36, by decide +kernel⟩ loface22
def face24 : Sig := sub (fix 3 true) face20
def face25 : Sig := sub (fix 0 false) face24
def face26 : Sig := sub (fix 2 false) face25
lemma loface26 : Bound face26 0 := floorZero _
lemma loface25 : Bound face25 1 := floorOne (t := face25) 2 false true ⟨mask 32, by decide +kernel⟩ ⟨mask 0, mask 32, by decide +kernel⟩ loface26
lemma loface24 : Bound face24 2 := floorOne (t := face24) 0 false false ⟨mask 0, by decide +kernel⟩ ⟨mask 0, mask 36, by decide +kernel⟩ loface25
lemma loface20 : Bound face20 4 := by
  apply floorTwo (m := 2) 3 ⟨mask 1, by decide +kernel⟩
  · intro c; cases c
    · exact ⟨mask 0, mask 5, by decide +kernel⟩
    · exact ⟨mask 0, mask 1, by decide +kernel⟩
  · intro c; cases c
    · exact loface21
    · exact loface24
lemma loface19 : Bound face19 5 := floorOne (t := face19) 1 true false ⟨mask 36, by decide +kernel⟩ ⟨mask 0, mask 5, by decide +kernel⟩ loface20
def face27 : Sig := sub (fix 4 true) face18
def face28 : Sig := sub (fix 5 false) face27
def face29 : Sig := sub (fix 1 false) face28
def face30 : Sig := sub (fix 0 true) face29
def face31 : Sig := sub (fix 2 false) face30
lemma loface31 : Bound face31 0 := floorZero _
lemma loface30 : Bound face30 1 := floorOne (t := face30) 2 false false ⟨mask 0, by decide +kernel⟩ ⟨mask 0, mask 8, by decide +kernel⟩ loface31
lemma loface29 : Bound face29 2 := floorOne (t := face29) 0 true true ⟨mask 4, by decide +kernel⟩ ⟨mask 0, mask 4, by decide +kernel⟩ loface30
def face32 : Sig := sub (fix 1 true) face28
def face33 : Sig := sub (fix 0 true) face32
def face34 : Sig := sub (fix 2 false) face33
lemma loface34 : Bound face34 0 := floorZero _
lemma loface33 : Bound face33 1 := floorOne (t := face33) 2 false false ⟨mask 0, by decide +kernel⟩ ⟨mask 0, mask 8, by decide +kernel⟩ loface34
lemma loface32 : Bound face32 2 := floorOne (t := face32) 0 true false ⟨mask 8, by decide +kernel⟩ ⟨mask 0, mask 4, by decide +kernel⟩ loface33
lemma loface28 : Bound face28 4 := by
  apply floorTwo (m := 2) 1 ⟨mask 4, by decide +kernel⟩
  · intro c; cases c
    · exact ⟨mask 0, mask 5, by decide +kernel⟩
    · exact ⟨mask 0, mask 4, by decide +kernel⟩
  · intro c; cases c
    · exact loface29
    · exact loface32
lemma loface27 : Bound face27 5 := floorOne (t := face27) 5 false false ⟨mask 10, by decide +kernel⟩ ⟨mask 0, mask 5, by decide +kernel⟩ loface28
lemma loface18 : Bound face18 7 := by
  apply floorTwo (m := 5) 4 ⟨mask 6, by decide +kernel⟩
  · intro c; cases c
    · exact ⟨mask 0, mask 5, by decide +kernel⟩
    · exact ⟨mask 0, mask 5, by decide +kernel⟩
  · intro c; cases c
    · exact loface19
    · exact loface27
lemma lotarget : Bound target 9 := by
  apply floorTwo (m := 7) 6 ⟨mask 5, by decide +kernel⟩
  · intro c; cases c
    · exact ⟨mask 0, mask 9, by decide +kernel⟩
    · exact ⟨mask 0, mask 5, by decide +kernel⟩
  · intro c; cases c
    · exact loface1
    · exact loface18

def witness : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [3, 12]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [9, 14]⟩, ⟨.and, [7, 15]⟩], 16⟩
lemma legalW : Monotone2 witness := by simp [Monotone2,witness]
set_option maxRecDepth 8192 in
lemma replay : ∀ x : X, witness.eval (List.ofFn x) = target x := by decide +kernel

end PEqualNP.Outside.L_meta_115441

theorem PEqualNP.Outside.L_meta_115441 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 317524101396768534278770314812604852736 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 317524101396768534278770314812604852736 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) := by
  exact PEqualNP.Outside.L_meta_115441.noSavings PEqualNP.Outside.L_meta_115441.lotarget PEqualNP.Outside.L_meta_115441.witness PEqualNP.Outside.L_meta_115441.legalW (by decide +kernel) PEqualNP.Outside.L_meta_115441.replay
