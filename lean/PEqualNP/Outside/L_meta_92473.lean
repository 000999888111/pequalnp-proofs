import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_92473_aux
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d<2 ∨ (u=true ∧ d<4)
def flipOp (d : Nat) := if d=2 then 3 else if d=3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d=0 ∨ d=1 ∨ (u=true ∧ d=2) ∨ (u=true ∧ d=3) := by
  rcases h with h | ⟨h,j⟩
  · omega
  · have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [bin,flipOp,BitVec.and_comm,BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d)=d := by
  rcases allowed_four h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  all_goals simp_all [flipOp,allowed]

def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0,S => S={target} ∧ proper target
  | k+1,S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S=insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl,hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k+1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k+1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)

private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => simpa using hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩

private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k+1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega

def bit (i : Fin 64) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp [bit,zero]
private lemma bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit,neg,i.isLt]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d=0 then bit i a && bit i b else if d=1 then bit i a || bit i b else
      if d=2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp [bit]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a=b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j,hj⟩

def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp [nrm,h]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp [neg]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg,neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_,?_⟩
  · rintro rfl
    exact h.2 (by simp [neg,zero,one])
  · rintro rfl
    exact h.1 (by simp [neg,zero,one])
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> simp [prime,bit]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e<4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,bit_prime,ha,hb,bit_bin,bit_neg,Bool.true_and,Bool.false_and,Bool.and_true,Bool.and_false,Bool.false_or,
        Bool.or_false,Bool.true_or,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases hx : bit i a <;> cases hy : bit i b <;> simp [hx,hy,bit_neg,bit_prime]

def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero

def execute (gs : List Gate) (w : List Sig) : List Sig :=
  gs.foldl (fun l g => l ++ [gv l g]) w

def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)

private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply bit_ext <;> intro i <;>
    simp [bit_bin,bit_zero,bit_one]

private lemma neg_laws : neg zero = one ∧ neg one = zero := by simp [neg,zero,one]

private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz,ho⟩),hz,ho⟩)

def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b

private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u=true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩ := bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩ := bin_laws b
  by_cases he : a=b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩

theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (by simp)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _ => ⟨norm_ne_one a,norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v=zero ∨ v=one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]

def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → isNot g=false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g=false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> simp [bit_prime,bit_zero,bit_one]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> simp))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp at hl
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl,h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl,h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp [gv,neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)

private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c=1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' S', k' ≤ k+c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha

private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → ∀ g ∈ gs, isNot g=false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0,{target},by simp,Live.stop hp,by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩ := ih (w++[gv w g]) (fun a ha => legal a (by simp [ha]))
      (fun hu a ha => mono hu a (by simp [ha])) hout
    have rep := gate_rep u w g (legal g (by simp)) (fun hu => mono hu g (by simp))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1)=1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp [h.1],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩ := pull_gate ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp [hn] at hl ⊢ <;> omega

private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl

private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg,bit_zero]
    | cons a l => exact bit_neg _ _

private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l++[g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w++[gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (by simp))]

abbrev Wire (R : Type) := R → Bool

def inv {R} (a : Wire R) : Wire R := fun r => !(a r)

def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d=0 then combine false a b else if d=1 then combine true a b else
    if d=2 then combine false a (inv b) else combine false (inv a) b

def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b

noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0

noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum

def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u=true ∧ inv v ∈ pool)

def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a

def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,b => b=roots
  | p+1,c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c=combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p+1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p+1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero =>
    obtain rfl := h
    exact start
  | succ p ih =>
    obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩ := h
    exact two op h ha hb (ih h)

def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x::xs else xs

def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0,zs => List.Perm [goal] zs
  | s+1,zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a::b::rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s =>
    obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩ := h
    exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s+1) (a::b::rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s+1) (a::b::rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih =>
    obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩ := h
    exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))

theorem mass_cons {R} (a : Wire R) (xs) : mass (a::xs)=cost a + mass xs := by
  simp [mass]

theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k <;> simp [kept,mass_cons]

theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨!v,rfl⟩

theorem inv_inv' {R} (a : Wire R) : inv (inv a)=a := by
  funext r
  simp [inv]
theorem cost_inv {R} (a : Wire R) : cost (inv a)=cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h,inv_constant⟩
  by_cases h : Constant a
  · simp only [cost,if_pos h,if_pos (this.mpr h)]
  · simp only [cost,if_neg h,if_neg (fun x => h (this.mp x))]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u=true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) :
    Constant (combine op a b) := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g
  cases op <;> exact ⟨_,rfl⟩

theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) :
    Available u bank (combine op a b) := by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using hb
    · simpa [combine] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using ha
    · simpa [combine] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)

theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) :
    Available u (w::bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))

theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p,bank,hp,from_constant op c ha hb,fun _ h => h,?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost,ca,cb,both_constant op ca cb]
    · simp [cost,ca,cb]
    · simp [cost,ca,cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p+1,_,Reach.two op hp ha hb,Or.inl (by simp),fun _ h => available_cons _ h,
      by simp [cost,ca,cb]⟩
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b=combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x=cost a ∧ cost y=cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,avail_inv hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,avail_inv hu ha,hb,cost_inv a,rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (comb d a b) := by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩ := comb_prime hd ha hb
  rw [e,←cx,←cy]
  exact extend_two roots op hp hx hy

theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) :
    x=a ∨ x∈xs := by cases k <;> simp_all [kept]

theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q+mass ws ≤ p+s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop =>
    exact ⟨p,bank,hp,hs _ (by simp),by simp [mass,cost,nc]⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩ := ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,←(eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩ := extend_comb roots op hd hp (hs a (by simp)) (hs b (by simp))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v
        apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [mass_cons,mass_cons]
    omega

def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S :=
  fun r => a (rows r)

theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) =
    kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by
  cases k <;> simp [kept]

theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by
  unfold comb
  split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih =>
    simp only [List.map_cons,restrict_kept,restrict_comb] at ih ⊢
    exact Run.two op hd ka kb ih

theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p+s := by
  obtain ⟨q,bs,hq,ht,hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega

abbrev Row := Fin 64
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)

theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]; simp [r.isLt]

theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact bit_table (observe v) ⟨j,hj⟩

theorem observe_table (f : Wire Row) : observe (table f) = f := by
  funext r
  exact bit_table f r

theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by
  funext r
  exact bit_neg _ _

theorem obs_bin (d : Nat) (a b : Sig) :
    observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r
  simp only [observe,bit_bin,comb]
  split_ifs <;> rfl

theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl

theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k <;> simp [kept,hn,ha]

theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by
  cases k <;> simp [kept]

theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv
      simpa [eqv]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by cases h : kb <;> simp [mid,kept,h,hab,ar]
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin,kept_fin,er]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases aj : j=a <;>
        by_cases bj : j=b <;> simp_all [ka,kb]
    have hf : bin d a b ∉ tail := by
      intro hz
      exact fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b::tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by simp [ht])
    change Run _ _ _ ((bin d a b::kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons,map_kept,map_kept,obs_bin] at progress
    have perm : (a::b::rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab,ar,br,hr]) hv
      ext j
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all [er]
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)

theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [←table_observe (neg (table f)),obs_neg,observe_table]

theorem table_prime (d : Bool) (f g : Wire Row) :
    table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext
  intro r
  rw [bit_table,bit_prime,bit_table,bit_table]
  cases d <;> rfl

theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [←nrm_neg,←this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)

theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p+k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k',S',hk,run',sub'⟩ := pull_gate (c:=1) run (rep.imp id (fun h => ⟨rfl,h⟩))
      (fun a hm => by simpa [or_comm] using sub a hm)
    obtain ⟨l,V,hl,hr,hs⟩ := ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩

def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord=true) : w.map (nrm u)=w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by simpa [plainWord] using List.all_eq_true.mp h a ha)
  rw [e,List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simpa [plainWord] using nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l,V,hl,hr,hs⟩ := reach_live_sub h (Live.stop hp) (by simpa using mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots := by simp [List.map_map,Function.comp_def,table_observe]
  rw [e,nrm_map nR] at hs
  exact hs

theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b,by simp,?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,by simp,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩

theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v,hv,hd⟩ := live_row_difference h diff
  by_cases veq : v=a
  · simpa [veq] using hv
  · exact False.elim (hd (isolated v (sub v hv) veq))

def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) :
    bit r (rename f a) = bit (f r) a := bit_table _ _
theorem observe_rename (f : Row → Row) (a : Sig) :
    observe (rename f a) = restrictRows f (observe a) := by funext r; exact bit_rename f a r
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) :
    rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext
  intro r
  simp only [bit_rename,bit_bin]

theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) :
    Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩ := onto ⟨j,hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [bit_rename,bit_rename,hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j,hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j,hj⟩).symm)
  · exact (bit_rename f one ⟨j,hj⟩).trans ((bit_one _).trans (bit_one ⟨j,hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz,fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)),fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simpa using Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm
      obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp hm
      exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih

theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u=false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) :
    ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hp,hn⟩

def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
theorem reach_up {R u} {roots : List (Wire R)} {p bank} (h : Reach false roots p bank) : Reach u roots p bank := by
  have up {bank : List (Wire R)} {a} (h : Available false bank a) : Available u bank a :=
    h.imp id (Or.imp id (fun h => Bool.noConfusion h.1))
  induction h using Reach.ind with
  | start => exact Reach.start
  | two op h ha hb ih => exact Reach.two op ih (up ha) (up hb)
theorem lower_down {u roots T L} (h : Lower true roots T L) : Lower u roots T L := by
  cases u
  · exact fun p bank hr ha => h p bank (reach_up hr) (ha.imp id (Or.imp id (fun h => Bool.noConfusion h.1)))
  · exact h

def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop :=
  ∀ k, k ≤ cap → ¬Live u T k S

def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v

theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L+1) := by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)

theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b,h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  have hr' : represented [] v := hr
  exact (hr'.resolve_left (by simp)) hv

theorem mass_append {R} (a b : List (Wire R)) : mass (a++b) = mass a + mass b := by
  simp [mass]
theorem mass_constants {R} (xs : List (Wire R)) (hc : ∀ x ∈ xs, Constant x) :
    mass xs = xs.length := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    have ha := hc a (by simp)
    simp only [mass_cons,List.length_cons,cost,if_pos ha,ih (fun x hx => hc x (by simp [hx]))]
    omega

theorem lower_slice {u} {roots other : List Sig} {T G : Sig} (pT : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true) (pG : proper G)
    (r : Row → Row) (eq : rename r T = G)
    (covered : ∀ a ∈ roots, Available u (other.map observe) (observe (rename r a)))
    (singles : Finset Sig) (necessary : ∀ a ∈ singles, Essential T roots a)
    (constant : ∀ a ∈ singles, Constant (observe (rename r a)))
    (L : Nat) (prior : Lower u other G L) : Lower u roots T (L + singles.card) := by
  classical
  intro p bank hh ha
  obtain ⟨k,S,hk,run,sub⟩ := reach_live pT nT nR hh ha
  have subS : singles ⊆ S := by
    intro a hs
    obtain ⟨i,j,hd,hiso⟩ := necessary a hs
    exact raw_required run roots a sub i j hd hiso
  let front := singles.toList ++ (S \ singles).toList
  have nd : front.Nodup := by
    simp only [front,List.nodup_append]
    refine ⟨Finset.nodup_toList _,Finset.nodup_toList _,?_⟩
    intro a ha b hb he
    subst b
    exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hb)).2 (Finset.mem_toList.mp ha)
  have fe : front.toFinset=S := by ext a; simp [front,Finset.union_sdiff_of_subset subS]
  have run' := list_run run front nd fe
  have gc : restrictRows r (observe T) = observe G := (observe_rename _ _).symm.trans (congrArg observe eq)
  have supp : supply u (other.map observe) ((front.map observe).map (restrictRows r)) := by
    intro v hv
    obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
    obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
    rw [←observe_rename]
    exact covered a (sub _ (fe ▸ List.mem_toFinset.mpr hmem))
  have bound := projected_bound r run' (gc ▸ observe_proper pG) Reach.start supp
    (L:=L) (gc ▸ prior)
  have massLo : singles.card ≤ mass ((front.map observe).map (restrictRows r)) := by
    simp only [front,List.map_append,mass_append]
    let xs := (singles.toList.map observe).map (restrictRows r)
    have only : ∀ v ∈ xs, Constant v := by
      intro v hv
      obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
      obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
      rw [←observe_rename]
      exact constant _ (Finset.mem_toList.mp hmem)
    have sz := mass_constants xs only
    simp only [xs,List.length_map,Finset.length_toList] at sz
    change singles.card ≤ mass xs + _
    rw [sz]
    omega
  omega

def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))

theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x
  simp [h.mem_erase_iff]

theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap-1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp =>
    have mem : T ∈ ws.toFinset := he.symm ▸ Finset.mem_singleton_self _
    exact out (List.mem_toFinset.mp mem)
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest=(ws.erase a).erase b by rfl,erase_fin (hn.erase _) b,
        erase_fin hn a]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin,kept_fin,er,he]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j=a <;>
        by_cases jb : j=b <;> simp_all [ka,kb]
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept,ar,hab]
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h
      exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b::kept ka a (kept kb b rest)).toFinset = _
      simp [ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by
      rw [←List.toFinset_card_of_nodup nd,eq]
      omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)

def Sep (T : Sig) (width : Nat) (pos negRow : Fin width → Row)
    (asig : Sig → BitVec width × BitVec width) : Prop :=
  (∀ i, bit (pos i) T = true ∧ bit (negRow i) T = false) ∧
  ∀ w i, (asig w).1.getLsbD i.val = bit (pos i) w ∧
    (asig w).2.getLsbD i.val = bit (negRow i) w

def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2

def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws

theorem covered_bit {n : Nat} {oriented : Bool} {sig : Sig → BitVec n × BitVec n} {ws : List Sig} {i : Fin n} :
    (covered oriented sig ws).getLsbD i.val = true ↔
    ∃ a ∈ ws, (column oriented (sig a)).getLsbD i.val = true := by
  induction ws with
  | nil => simp [covered]
  | cons a ws ih =>
    simp only [covered,BitVec.getLsbD_or,Bool.or_eq_true,ih,List.mem_cons,exists_eq_or_imp]

theorem cover_sound {u T k S} (h : Live u T k S) {ws : List Sig} (he : ws.toFinset=S)
    {width : Nat} {r s : Fin width → Row} {sig} (correct : Sep T width r s sig)
    (oriented : Bool) (zeroNot : oriented=true → u=false) :
    covered oriented sig ws = BitVec.allOnes width := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin width := ⟨j,hj⟩
  have yes := (correct.1 i).1
  have no := (correct.1 i).2
  rw [BitVec.getLsbD_allOnes]; simp only [hj,decide_true]
  apply (covered_bit (i:=i)).mpr
  cases oriented with
  | false =>
    obtain ⟨a,ha,hd⟩ := live_row_difference h (show bit (r i) T ≠ bit (s i) T by simp [yes,no])
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,Bool.false_eq_true,ite_false,BitVec.getLsbD_xor,(correct.2 a i).1,(correct.2 a i).2]
    cases hx : bit (r i) a <;> cases hy : bit (s i) a <;> simp_all
  | true =>
    obtain ⟨a,ha,hp,hn⟩ := mono_row_difference h (zeroNot rfl) yes no
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,ite_true,BitVec.getLsbD_and,BitVec.getLsbD_not,i.isLt,decide_true,
      Bool.true_and,(correct.2 a i).1,(correct.2 a i).2,hp,hn,Bool.not_false,Bool.and_self]

theorem cover_required {u T ws k} (h : Live u T k (List.toFinset ws)) {n : Nat} {r s : Fin n → Row} {sig}
    (correct : Sep T n r s sig) :
    covered (!u) sig ws = BitVec.allOnes n := by
  apply cover_sound h rfl correct
  simp

def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p

def masked (d a : Sig) := a &&& d
def availableB (u : Bool) (d : Sig) (pool : List Sig) (a : Sig) :=
  let m := masked d a
  m == zero || m == d || (pool.map (masked d)).any (fun v => v==m) ||
    (u && (let c := masked d (neg a); (pool.map (masked d)).any (fun v => v==c)))

theorem masked_eq {f : Row → Row} {d a b : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = masked d b) :
    restrictRows f (observe a) = restrictRows f (observe b) := by
  funext r
  have h := congrArg (bit (f r)) eq
  change bit (f r) a = bit (f r) b
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using h

theorem masked_zero {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = zero) : restrictRows f (observe a) = fun _ => false := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a = false
  rw [bit_zero] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using he

theorem masked_one {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = d) : restrictRows f (observe a) = fun _ => true := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a = true
  rw [dom r] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using he

def poolSupply (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (pool : List Sig) :=
  ∀ a ∈ pool, Available u bank (restrictRows f (observe a))

theorem availableB_sound {u} {f : Row → Row} {d a : Sig} {bank pool}
    (dom : ∀ r, bit (f r) d = true) (supplyB : poolSupply u f bank pool)
    (check : availableB u d pool a = true) : Available u bank (restrictRows f (observe a)) := by
  simp only [availableB,List.any_map,Function.comp_def,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at check
  rcases check with ((hz | ho) | ⟨v,hv,he⟩) | ⟨hu,v,hv,he⟩
  · exact Or.inr (Or.inl ⟨false,masked_zero dom hz⟩)
  · exact Or.inr (Or.inl ⟨true,masked_one dom ho⟩)
  · exact masked_eq dom he ▸ supplyB v hv
  · have h := avail_inv hu (masked_eq dom he ▸ supplyB v hv)
    rw [obs_neg] at h
    have e : inv (restrictRows f (inv (observe a))) = restrictRows f (observe a) := by
      funext r
      simp [inv,restrictRows]
    rwa [e] at h

def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 0xffffffffffffffff
def xN : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000
  | _ => 0xffffffff00000000
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W
  rw [BitVec.getLsbD_ofNat]
  simp [r.isLt]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext
  intro r
  rw [bit_bin,bit_W,bit_W,bit_W]
  by_cases h0 : o = 0
  · subst h0
    exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1
    exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb
    rw [nbeq h0,nbeq h1,nbeq h2,if_neg h0,if_neg h1,if_neg h2]
    change (Nat.xor b (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _ => rfl⟩
    simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _ => rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp [bin,h0,h1,h2]
theorem W_zero : W 0 = zero := rfl
theorem W_full : W full = one := by
  apply bit_ext
  intro r
  rw [bit_W,bit_one]
  revert r
  decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2^64) (hb : b < 2^64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this

def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat
def SliceN (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice u (rootsW R) (W T) (W s.1) s.2.1 ∧ ∀ v ∈ s.2.2, v ∈ R

def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2^64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))

abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2^64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem BaseP.lt {T R} (h : BaseP T R) : T < 2^64 := h.1
theorem BaseP.plain {T R} (h : BaseP T R) : plainWord (W T) = true := h.2.1
theorem BaseP.nodup {T R} (h : BaseP T R) : (rootsW R).Nodup := h.2.2.1
theorem BaseP.plainR {T R} (h : BaseP T R) : (rootsW R).all plainWord = true := h.2.2.2.1
theorem BaseP.ess {T R} (h : BaseP T R) : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := h.2.2.2.2.1
theorem BaseP.prop {T R} (h : BaseP T R) : proper (W T) := h.2.2.2.2.2

theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rw [←hE] at hi
    obtain ⟨e,hem,rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [bit_W,bit_W]
      simpa using h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
      rw [bit_W,bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0
    simp [plainWord,this]
  · rw [List.all_eq_true]
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by simpa using pr i hi)
    simp [plainWord,this]
  · cases R with
    | nil => simp at hne
    | cons i R =>
      obtain ⟨r,s,hd,_⟩ := ess (W (xN i)) (by simp [rootsW])
      constructor
      · intro hh
        rw [hh,bit_zero,bit_zero] at hd
        exact hd rfl
      · intro hh
        rw [hh,bit_one,bit_one] at hd
        exact hd rfl

theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K+1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.prop b.plain b.plainR b.ess h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K+1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.nodup,rootsW,List.length_map] at this
  omega

def rowOf : List Nat → Nat → Nat → Nat
  | [],w,_ => w
  | v::vs,w,r => rowOf vs (w + ((r % 2) <<< v)) (r / 2)
def sliceChk (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) : Bool :=
  vs.all (fun v => R.contains v) &&
  (List.range 64).all (fun r => let q := rowOf vs w r
    Nat.blt q 64 && d.testBit q && (T.testBit q == G.testBit r)) &&
  R.all (fun i => (List.range 64).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 64).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 64).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))

theorem mkSlice {u R T E R' G E' d L vs w} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk R T R' G d vs w = true) : SliceN u R T (d,L,vs) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',List.any_eq_true,Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  have obs : restrictRows f (observe (W T)) = observe (W G) := by
    funext r
    change bit (f r) (W T) = bit r (W G)
    rw [fe,bit_W]
    exact (hr r.val r.isLt).2
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · refine Or.inr (Or.inl ⟨false,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · refine Or.inr (Or.inl ⟨true,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · have e : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [e]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · rw [obs]
    exact observe_proper b'.prop
  · rw [obs]
    exact hL

def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d ||
    bif u then
      let dm := Nat.xor d m
      P.any (fun x => Nat.beq x m || Nat.beq x dm)
    else P.any (Nat.beq m)
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v::l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c::cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d

abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop :=
  ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) :
    RF f (Nat.land v d) = RF f v := by
  funext r
  have h := dom r
  rw [bit_W] at h
  rw [rf_apply,rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by
  funext r
  rw [rf_apply]
  exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by
  funext r
  exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) :
    RF f (Nat.xor d m) = inv (RF f m) := by
  funext r
  have h := dom r
  rw [bit_W] at h
  change RF f (Nat.xor d m) r = !(RF f m r)
  rw [rf_apply,rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [←rf_land dom v]
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,rf_zero]
        exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
        exact ⟨true,rfl⟩
    rw [cost,if_pos c]
    exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  unfold av at h
  simp only [Bool.or_eq_true] at h
  rw [←rf_land dom v]
  rcases h with (h | h) | h
  · rw [Nat.eq_of_beq_eq_true h,rf_zero]
    exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
    exact Or.inr (Or.inl ⟨true,rfl⟩)
  · cases u
    · rw [Bool.cond_false] at h
      obtain ⟨x, hx, he⟩ := List.any_eq_true.mp h
      rw [Nat.eq_of_beq_eq_true he]
      exact hP x hx
    · rw [Bool.cond_true] at h
      obtain ⟨x, hx, he⟩ := List.any_eq_true.mp h
      simp only [Bool.or_eq_true] at he
      rcases he with he | he
      · rw [←Nat.eq_of_beq_eq_true he]
        exact hP x hx
      · have e := hP x hx
        rw [Nat.eq_of_beq_eq_true he, rf_xor dom] at e
        have e' := avail_inv rfl e
        rwa [inv_inv'] at e'
theorem rf_nb (f : Row → Row) (o a b : Nat) : RF f (nb o a b) = comb o (RF f a) (RF f b) := by
  unfold RF
  rw [W_nb,obs_bin,restrict_comb]
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p+1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧
      ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e,he,heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by
    unfold RF
    rw [W_nb,heq,obs_bin,restrict_comb]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩ := comb_prime (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv => available_cons _ (hP v hv),?_,fun v hv => available_cons _ hv⟩
  rw [hn,e1]
  exact Or.inl (by simp)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p+cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p+1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next,h1,h2,h3,_⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next,h1,?_⟩
        intro v hv
        rw [cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]
          exact h3
    obtain ⟨next,h1,this⟩ := big
    obtain ⟨out,o1,o2⟩ := ih h1 this
    exact ⟨out,by rw [List.length_cons,show p+(cs.length+1) = p+1+cs.length by omega]; exact o1,o2⟩

abbrev CutV := Nat × Nat × Nat × List Nat
def keepB (u : Bool) (d : Nat) (P : List Nat) (ka : Bool) (a : Nat) : Bool := bif ka then av u d P a else true
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  rest.all (av u c.1 c.2.2.2) && keepB u c.1 c.2.2.2 ka a && keepB u c.1 c.2.2.2 kb b &&
  (bif av u c.1 c.2.2.2 z then
    Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 (Nat.add (Nat.add (sumc c.1 rest) (cn c.1 z)) (Nat.add (keepC c.1 ka a) (keepC c.1 kb b))))
  else av u c.1 c.2.2.2 a && av u c.1 c.2.2.2 b &&
    Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 (Nat.add (Nat.add (sumc c.1 rest) (cn c.1 z)) (Nat.add (keepC c.1 ka a) (keepC c.1 kb b)))))
def same (u : Bool) (p : Nat × Nat) (v : Nat) : Bool :=
  bif u then Nat.testBit v p.1 == Nat.testBit v p.2 else !(Nat.testBit v p.1) || Nat.testBit v p.2
def sepEval (u : Bool) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (p : Nat × Nat) : Bool :=
  same u p z && (!ka || same u p a) && (!kb || same u p b) && rest.all (same u p)
def sepOK (T : Nat) (p : Nat × Nat) : Bool := Nat.blt p.1 64 && Nat.blt p.2 64 && T.testBit p.1 && !(T.testBit p.2)

def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig :=
  W z :: kept ka (W a) (kept kb (W b) (rest.map W))
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => simp [sumc]
  | cons v l ih =>
    rw [List.map_cons,mass_cons]
    exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp [keepC,kept]
  · rw [kept,if_pos rfl,mass_cons]
    exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp [kidW,kept,List.map_map,Function.comp_def,RF]

def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p

theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩ := hc
  simp only [cutEval,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
      k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
    cases hz : av u c.1 c.2.2.2 (nb o a b)
    · rw [hz,cond_false,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq] at h4
      obtain ⟨next,n1,n2,n3,_⟩ := pay_nb o a b ho hr hP (av_ok dom hP h4.1.1) (av_ok dom hP h4.1.2)
      refine ⟨_,next,n1,n2,n3,?_⟩
      have := h4.2
      exact this
    · rw [hz,cond_true,Nat.blt_eq] at h4
      exact ⟨_,bank,hr,hP,av_ok dom hP hz,h4⟩
  obtain ⟨q,bank',r1,r2,r3,r4⟩ := key
  intro k' hk run
  have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
    rw [kid_map]
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact r3
    have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
      intro v hv
      cases kb
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
        exact av_ok dom r2 (h1 x hx)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact av_ok dom r2 h3
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
          exact av_ok dom r2 (h1 x hx)
    cases ka
    · exact kb' v hv
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact av_ok dom r2 h2
      · exact kb' v hv
  have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
  rw [kid_map,mass_cons] at bound
  have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
  have m2 := mass_keep dom kb b (rest.map (RF f))
  have m3 := sumc_ok dom rest
  have m4 := cn_ok dom (nb o a b)
  omega

theorem kid_mem {rest : List Nat} {a b z : Nat} {ka kb : Bool} {v : Sig} (hv : v ∈ kidW rest a b z ka kb) :
    ∃ x, v = W x ∧ (x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest) := by
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨z,rfl,Or.inl rfl⟩
  have low : ∀ v ∈ kept kb (W b) (rest.map W), ∃ x, v = W x ∧ ((kb = true ∧ x = b) ∨ x ∈ rest) := by
    intro v hv
    cases kb
    · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
      exact ⟨x,e.symm,Or.inr hx⟩
    · rcases List.mem_cons.mp hv with e | hv
      · exact ⟨b,e,Or.inl ⟨rfl,rfl⟩⟩
      · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
        exact ⟨x,e.symm,Or.inr hx⟩
  cases ka
  · obtain ⟨x,h1,h2⟩ := low v hv
    exact ⟨x,h1,Or.inr (Or.inr h2)⟩
  · rcases List.mem_cons.mp hv with e | hv
    · exact ⟨a,e,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    · obtain ⟨x,h1,h2⟩ := low v hv
      exact ⟨x,h1,Or.inr (Or.inr h2)⟩
theorem sep_sound {u T k rest a b o ka kb p} (hT : sepOK T p = true)
    (h : sepEval u rest a b (nb o a b) ka kb p = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  simp only [sepOK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨p1,p2⟩,t1⟩,t2⟩ := hT
  simp only [sepEval,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have all : ∀ v ∈ kidW rest a b (nb o a b) ka kb, ∃ x, v = W x ∧ same u p x = true := by
    intro v hv
    obtain ⟨x,rfl,hx⟩ := kid_mem hv
    refine ⟨x,rfl,?_⟩
    rcases hx with rfl | ⟨q,rfl⟩ | ⟨q,rfl⟩ | hx
    · exact h1
    · subst q; exact h2.resolve_left (by simp)
    · subst q; exact h3.resolve_left (by simp)
    · exact h4 x hx
  intro k' _ run
  cases u
  · obtain ⟨v,hv,hp,hn⟩ := mono_row_difference run rfl (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W]; exact t1) (by rw [bit_W]; exact t2)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    rw [bit_W] at hp hn
    simp only [same,cond_false,Bool.or_eq_true,Bool.not_eq_true'] at hx
    rcases hx with hx | hx
    · rw [hx] at hp; exact Bool.noConfusion hp
    · rw [hx] at hn; exact Bool.noConfusion hn
  · obtain ⟨v,hv,hne⟩ := live_row_difference run (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W,bit_W,t1,t2]; simp)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    apply hne
    rw [bit_W,bit_W]
    simpa only [same,cond_true,beq_iff_eq] using hx

def posOK (T : Nat) (pm : Nat × Nat) : Bool :=
  Nat.blt pm.1 64 && T.testBit pm.1 && Nat.beq pm.2 (Nat.shiftLeft 1 pm.1)
theorem testBit_land_shl1 (w p : Nat) : Nat.beq (Nat.land w (Nat.shiftLeft 1 p)) 0 = !(w.testBit p) := by
  have hsh : ∀ k, (Nat.shiftLeft 1 p).testBit k = decide (k = p) := by
    intro k
    have hs : (Nat.shiftLeft 1 p).testBit k = (decide (p ≤ k) && (1 : Nat).testBit (k - p)) := Nat.testBit_shiftLeft ..
    rw [hs]
    by_cases h : p ≤ k
    · simp only [h, decide_true, Bool.true_and]
      cases hk : k - p with
      | zero => simp [show k = p by omega]
      | succ m =>
        have hne : k ≠ p := by omega
        simp only [hne, decide_false]
        have : (1 : Nat) < 2 ^ (m + 1) := by
          have : 2 ≤ 2 ^ (m + 1) := Nat.le_self_pow (by omega) 2
          omega
        exact Nat.testBit_lt_two_pow this
    · have hne : k ≠ p := by omega
      simp [h, hne]
  cases hw : w.testBit p
  · suffices h0 : Nat.land w (Nat.shiftLeft 1 p) = 0 by rw [h0]; rfl
    apply Nat.eq_of_testBit_eq; intro k
    rw [tb_land, hsh, Nat.zero_testBit]
    by_cases hk : k = p
    · subst hk; simp [hw]
    · simp [hk]
  · suffices hne : Nat.land w (Nat.shiftLeft 1 p) ≠ 0 by
      cases he : Nat.beq (Nat.land w (Nat.shiftLeft 1 p)) 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true he) hne
    intro h0
    have := congrArg (fun x => x.testBit p) h0
    simp [tb_land, hsh, hw] at this

def sepStep (u : Bool) (pm acc w : Nat) : Nat :=
  bif u then Nat.land acc (bif Nat.beq (Nat.land w pm) 0 then Nat.xor full w else w)
  else bif Nat.beq (Nat.land w pm) 0 then acc else Nat.land acc w
def sepFold (u : Bool) (pm acc : Nat) : List Nat → Nat
  | [] => acc
  | w :: ws => bif Nat.beq acc 0 then 0 else sepFold u pm (sepStep u pm acc w) ws
def sepMask (u : Bool) (T : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (pm : Nat) : Nat :=
  let m0 := sepStep u pm (Nat.xor full T) z
  let m1 := bif ka then sepStep u pm m0 a else m0
  let m2 := bif kb then sepStep u pm m1 b else m1
  sepFold u pm m2 rest
def sepAuto (u : Bool) (T : Nat) (posRows : List (Nat × Nat)) (rest : List Nat) (a b z : Nat) (ka kb : Bool) : Bool :=
  posRows.any fun pm => !(Nat.beq (sepMask u T rest a b z ka kb pm.2) 0)
theorem full_testBit (n : Nat) : full.testBit n = decide (n < 64) := by
  by_cases h : n < 64
  · have : ∀ r : Fin 64, full.testBit r.val = true := by decide +kernel
    simp [h, this ⟨n, h⟩]
  · have hlt : full < 2 ^ 64 := by decide
    have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt h)))
    simp [h, this]
theorem sepStep_bit {p acc w n : Nat} {ub : Bool} (hn : n < 64)
    (h : (sepStep ub (Nat.shiftLeft 1 p) acc w).testBit n = true) : acc.testBit n = true ∧ same ub (p, n) w = true := by
  unfold sepStep at h
  rw [testBit_land_shl1] at h
  cases ub
  · simp only [Bool.cond_false] at h
    cases hw : w.testBit p
    · rw [hw, Bool.not_false, Bool.cond_true] at h
      exact ⟨h, by simp [same, hw]⟩
    · rw [hw, Bool.not_true, Bool.cond_false, tb_land, Bool.and_eq_true] at h
      exact ⟨h.1, by simp [same, h.2]⟩
  · simp only [Bool.cond_true, tb_land, Bool.and_eq_true] at h
    refine ⟨h.1, ?_⟩
    cases hw : w.testBit p
    · rw [hw, Bool.not_false, Bool.cond_true, tb_xor, full_testBit, decide_eq_true hn, Bool.true_xor, Bool.not_eq_true'] at h
      simp [same, hw, h.2]
    · rw [hw, Bool.not_true, Bool.cond_false] at h
      simp [same, hw, h.2]
theorem sepStep_le {ub : Bool} {pm acc w : Nat} (ha : acc < 2 ^ 64) : sepStep ub pm acc w < 2 ^ 64 := by
  unfold sepStep
  cases ub
  · cases Nat.beq (Nat.land w pm) 0
    · exact Nat.lt_of_le_of_lt Nat.and_le_left ha
    · exact ha
  · exact Nat.lt_of_le_of_lt Nat.and_le_left ha
theorem sepFold_lt {ub : Bool} {pm : Nat} (l : List Nat) (acc : Nat) (ha : acc < 2 ^ 64) :
    sepFold ub pm acc l < 2 ^ 64 := by
  induction l generalizing acc with
  | nil => exact ha
  | cons w l ih =>
    unfold sepFold
    cases Nat.beq acc 0
    · exact ih _ (sepStep_le ha)
    · exact Nat.two_pow_pos 64
theorem sepFold_bit {ub : Bool} {p n : Nat} (hn : n < 64) (l : List Nat) (acc : Nat)
    (h : (sepFold ub (Nat.shiftLeft 1 p) acc l).testBit n = true) :
    acc.testBit n = true ∧ l.all (same ub (p, n)) = true := by
  induction l generalizing acc with
  | nil => exact ⟨h, rfl⟩
  | cons w l ih =>
    unfold sepFold at h
    cases hz : Nat.beq acc 0
    · rw [hz, Bool.cond_false] at h
      obtain ⟨h1, h2⟩ := ih _ h
      obtain ⟨ha, hw⟩ := sepStep_bit hn h1
      exact ⟨ha, by simp [hw, h2]⟩
    · rw [hz, Bool.cond_true, Nat.zero_testBit] at h
      exact Bool.noConfusion h
theorem sepAuto_sound {u T posRows k rest a b o ka kb} (hTlt : T < 2 ^ 64)
    (hpos : posRows.all (posOK T) = true)
    (h : sepAuto u T posRows rest a b (nb o a b) ka kb = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨⟨p, pm⟩, hp, hne⟩ := List.any_eq_true.mp h
  have hp' := List.all_eq_true.mp hpos (p, pm) hp
  simp only [posOK, Bool.and_eq_true, Nat.blt_eq] at hp'
  obtain ⟨⟨hp1, hp2⟩, hpm⟩ := hp'
  have hpm_eq : pm = Nat.shiftLeft 1 p := Nat.eq_of_beq_eq_true hpm
  subst hpm_eq
  have hnz : sepMask u T rest a b (nb o a b) ka kb (Nat.shiftLeft 1 p) ≠ 0 := by
    intro hz; rw [hz, Nat.beq_refl] at hne; exact Bool.noConfusion hne
  have hex : ∃ n, (sepMask u T rest a b (nb o a b) ka kb (Nat.shiftLeft 1 p)).testBit n = true := by
    by_contra hnone
    apply hnz
    apply Nat.eq_of_testBit_eq; intro n
    rw [Nat.zero_testBit]
    cases hb : (sepMask u T rest a b (nb o a b) ka kb (Nat.shiftLeft 1 p)).testBit n
    · rfl
    · exact False.elim (hnone ⟨n, hb⟩)
  obtain ⟨n, hn_bit⟩ := hex
  have hlt_m : sepMask u T rest a b (nb o a b) ka kb (Nat.shiftLeft 1 p) < 2 ^ 64 := by
    unfold sepMask
    have h0 : Nat.xor full T < 2 ^ 64 := Nat.xor_lt_two_pow (by decide) hTlt
    let m0 := sepStep u (Nat.shiftLeft 1 p) (Nat.xor full T) (nb o a b)
    have h1 : m0 < 2 ^ 64 := sepStep_le h0
    let m1 := bif ka then sepStep u (Nat.shiftLeft 1 p) m0 a else m0
    have h2 : m1 < 2 ^ 64 := by cases ka <;> [exact h1; exact sepStep_le h1]
    let m2 := bif kb then sepStep u (Nat.shiftLeft 1 p) m1 b else m1
    have h3 : m2 < 2 ^ 64 := by cases kb <;> [exact h2; exact sepStep_le h2]
    exact sepFold_lt rest m2 h3
  have hn64 : n < 64 := by
    by_contra hge
    have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt_m (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)))
    rw [this] at hn_bit; exact Bool.noConfusion hn_bit
  unfold sepMask at hn_bit
  obtain ⟨hm2, hrest⟩ := sepFold_bit hn64 rest _ hn_bit
  have ⟨hm1, hb_ok⟩ : (bif ka then sepStep u (Nat.shiftLeft 1 p) (sepStep u (Nat.shiftLeft 1 p) (Nat.xor full T) (nb o a b)) a else sepStep u (Nat.shiftLeft 1 p) (Nat.xor full T) (nb o a b)).testBit n = true ∧ (!kb || same u (p, n) b) = true := by
    cases kb
    · exact ⟨hm2, by simp⟩
    · obtain ⟨h1, h2⟩ := sepStep_bit hn64 hm2; exact ⟨h1, by simp [h2]⟩
  have ⟨hm0, ha_ok⟩ : (sepStep u (Nat.shiftLeft 1 p) (Nat.xor full T) (nb o a b)).testBit n = true ∧ (!ka || same u (p, n) a) = true := by
    cases ka
    · exact ⟨hm1, by simp⟩
    · obtain ⟨h1, h2⟩ := sepStep_bit hn64 hm1; exact ⟨h1, by simp [h2]⟩
  obtain ⟨hxt, hz_ok⟩ := sepStep_bit hn64 hm0
  rw [tb_xor, full_testBit, decide_eq_true hn64, Bool.true_xor, Bool.not_eq_true'] at hxt
  have hsepOK : sepOK T (p, n) = true := by simp [sepOK, Nat.blt_eq, hp1, hn64, hp2, hxt]
  have hsepEv : sepEval u rest a b (nb o a b) ka kb (p, n) = true := by
    simp [sepEval, hz_ok, ha_ok, hb_ok, hrest]
  exact sep_sound hsepOK hsepEv

def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n, bit p T = true → bit n T = false → ∃ v, H.owns v p n := H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    exact ⟨T,rfl,hp,hn⟩
  · rintro v p n ⟨rfl,hp,hn⟩
    exact ⟨by simp,hp,hn⟩
  · rintro v w p n ⟨rfl,_⟩ ⟨rfl,_⟩
    rfl
  · rintro v p n p' n' ⟨rfl,hp,_⟩ ⟨_,_,hn⟩
    exact ⟨rfl,hp,hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d=0 ∨ d=1) (hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n
    split <;> split <;> assumption
  refine ⟨⟨own,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    obtain ⟨v,hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_,Or.inr ⟨?_,rfl⟩⟩
      rw [show v = z from e] at hv
      exact hv
    · exact ⟨v,Or.inl ⟨hm,hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm,hv⟩ | ⟨hv,rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm),(H.valid hv).2⟩
    · obtain ⟨_,hp,hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
  · intro v w p n h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,rfl⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [←H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [←H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,e1⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,e2⟩
    · exact Or.inl ⟨vU,H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw,?_⟩
      by_cases h : d=0
      · rw [if_pos h] at e2 ⊢
        exact e2
      · rw [if_neg h] at e1 ⊢
        exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card=k+1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,_⟩ := run
    exact kwLeaf T
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,_,_,hab,hfresh,tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight
      omega
    have hb : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight le1
      omega
    have eq : (insert (bin d a b) U).card=k+1 := by
      rw [Finset.card_insert_of_notMem fresh]
      omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d=0 ∨ d=1 := by
      rcases hd with h | ⟨h,_⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
def findW (l : List Nat) (p n : Nat) : Nat := (l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n))).getD 0
def kwOK (T : Nat) (q : KwD) : Bool :=
  T.testBit q.1 && T.testBit q.2.2.2.1 && T.testBit q.2.2.2.2.2 && !(T.testBit q.2.1) && !(T.testBit q.2.2.1) && !(T.testBit q.2.2.2.2.1)
def kwList (l : List Nat) (q : KwD) : Bool :=
  let a := findW l q.1 q.2.2.1
  let b := findW l q.1 q.2.2.2.2.1
  only l q.1 q.2.2.1 a && only l q.2.2.2.1 q.2.1 a &&
  (bif Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1 then !(Nat.testBit a q.1 && !(Nat.testBit a q.2.1))
   else only l q.1 q.2.2.2.2.1 b && only l q.2.2.2.2.2 q.2.1 b && !(Nat.beq a b))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
  simp only [only,Bool.and_eq_true,Nat.blt_eq,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨hp,hn⟩,hl⟩ := h
  refine ⟨hp,hn,?_⟩
  obtain ⟨v,hv⟩ := H.total ⟨p,hp⟩ ⟨n,hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm,h1,h2⟩ := H.valid hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv
    exact hv
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k+1) (lt : ∀ x ∈ l, x < 2^64) (q : KwD)
    (hT : kwOK T q = true) (h : kwList l q = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd,List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd,List.length_map]; omega)
  simp only [kwOK,Bool.and_eq_true,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1,t2⟩,t3⟩,t4⟩,t5⟩,t6⟩ := hT
  simp only [kwList,Bool.and_eq_true] at h
  obtain ⟨⟨h1,h2⟩,h3⟩ := h
  obtain ⟨hp,hna,o1⟩ := only_own H h1 t1 t5
  obtain ⟨hpa,hn,o2⟩ := only_own H h2 t2 t4
  have own := H.rect o1 o2
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc,cond_false] at h3
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h3
    obtain ⟨⟨h4,h5⟩,h6⟩ := h3
    obtain ⟨_,hnb,o3⟩ := only_own H h4 t1 t6
    obtain ⟨hpb,_,o4⟩ := only_own H h5 t3 t4
    have own' := H.rect o3 o4
    have ee := H.unique own own'
    have mem : ∀ {a : Nat}, W a ∈ (l.map W).toFinset → ∃ x ∈ l, W x = W a := by
      intro a ha
      obtain ⟨x,hx,e⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      exact ⟨x,hx,e⟩
    have fw : ∀ p n, findW l p n < 2^64 := by
      intro p n
      unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 64
      | some x => exact lt x (List.mem_of_find?_eq_some hf)
    have := W_inj (fw _ _) (fw _ _) ee
    rw [this,Nat.beq_refl] at h6
    exact Bool.noConfusion h6
  · rw [hc,cond_true] at h3
    have v := (H.valid own).2
    rw [bit_W,bit_W] at v
    rw [v.1,v.2] at h3
    exact Bool.noConfusion h3

def hiM : Nat → Nat
  | 0 => 0x2222222222222222
  | 1 => 0x0c0c0c0c0c0c0c0c
  | 2 => 0x00f000f000f000f0
  | 3 => 0x0000ff000000ff00
  | _ => 0x00000000ffff0000
def loM : Nat → Nat
  | 0 => 0x4444444444444444
  | 1 => 0x3030303030303030
  | 2 => 0x0f000f000f000f00
  | 3 => 0x00ff000000ff0000
  | _ => 0x0000ffff00000000
def keM : Nat → Nat
  | 0 => 0x9999999999999999
  | 1 => 0xc3c3c3c3c3c3c3c3
  | 2 => 0xf00ff00ff00ff00f
  | 3 => 0xff0000ffff0000ff
  | _ => 0xffff00000000ffff
def shM : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | _ => 16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.shiftLeft (Nat.land v (hiM i)) (shM i))) (Nat.shiftRight (Nat.land v (loM i)) (shM i))
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts
  decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
  apply bit_ext
  intro r
  rw [bit_W,bit_rename,bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : (Nat.shiftLeft (Nat.land v (hiM i)) (shM i)).testBit r.val = (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      exact Nat.testBit_shiftLeft ..
    have s2 : (Nat.shiftRight (Nat.land v (loM i)) (shM i)).testBit r.val = (Nat.land v (loM i)).testBit (shM i + r.val) := by
      exact Nat.testBit_shiftRight ..
    unfold swapN
    rw [tb_lor,tb_lor,s1,s2,tb_land,tb_land,tb_land]
  rw [e]
  rcases (swap_facts ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
  · change (sig i r).val = r.val at h2
    rw [h2]
    simp only [] at h1 h3 h4
    rw [h1,h4]
    cases hd : decide (shM i ≤ r.val)
    · simp
    · rw [hd,Bool.true_and] at h3
      rw [h3]; simp
  · change (sig i r).val = r.val - shM i at h3
    rw [h3]
    simp only [] at h1 h2 h4 h5
    rw [h1,h4,h5,decide_eq_true h2]
    simp
  · change (sig i r).val = shM i + r.val at h2
    rw [h2]
    simp only [] at h1 h3 h4
    rw [h1,h4]
    cases hd : decide (shM i ≤ r.val)
    · simp
    · rw [hd,Bool.true_and] at h3
      rw [h3]; simp
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
def sigN : List Nat → Row → Row
  | [], r => r
  | i::l, r => sig i (sigN l r)
theorem rename_comp (f g : Row → Row) (a : Sig) : rename f (rename g a) = rename (fun r => g (f r)) a := by
  apply bit_ext; intro r; rw [bit_rename, bit_rename, bit_rename]
theorem permN_ok (l : List Nat) (hl : l.all (fun i => Nat.blt i 5) = true) :
    (∀ v, W (permN l v) = rename (sigN l) (W v)) ∧ Function.Surjective (sigN l) := by
  induction l with
  | nil =>
    refine ⟨fun v => ?_, fun r => ⟨r, rfl⟩⟩
    apply bit_ext; intro r; rw [bit_rename]; rfl
  | cons i l ih =>
    simp only [List.all_cons, Bool.and_eq_true, Nat.blt_eq] at hl
    obtain ⟨ihW, ihS⟩ := ih hl.2
    have hsi : Function.Surjective (sig i) := fun r => ⟨sig i r, (swap_facts ⟨i, hl.1⟩ r).2⟩
    refine ⟨fun v => ?_, fun r => by obtain ⟨r1, hr1⟩ := hsi r; obtain ⟨r2, hr2⟩ := ihS r1; exact ⟨r2, by simp [sigN, hr2, hr1]⟩⟩
    change W (permN l (swapN i v)) = rename (sigN (i::l)) (W v)
    rw [ihW (swapN i v), swap_ok i hl.1 v, rename_comp]
    rfl
def symOK (T : Nat) (l : List Nat) : Bool := (l.all fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true] at hT
  obtain ⟨hW, onto⟩ := permN_ok l hT.1
  intro k' hk run
  have r2 := live_rename run (sigN l) onto
  rw [←hW T, Nat.eq_of_beq_eq_true hT.2] at r2
  apply h k' hk
  have : ((s.map (permN l)).map W).toFinset = (s.map W).toFinset.image (rename (sigN l)) := by
    ext v
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, hW]
  rw [this]
  exact r2

abbrev StD := List Nat × List (List Nat)
def picks : List Nat → List (Nat × List Nat)
  | [] => []
  | x::xs => (x,xs) :: (picks xs).map fun p => (p.1,x::p.2)
def pairs : List Nat → List (Nat × Nat × List Nat)
  | [] => []
  | x::xs => ((picks xs).map fun p => (x,p.1,p.2)) ++ (pairs xs).map fun p => (p.1,p.2.1,x::p.2.2)
theorem picks_ok {l : List Nat} {a : Nat} (h : a ∈ l) : ∃ p ∈ picks l, p.1 = a ∧ (a::p.2).Perm l := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨(a,xs),by simp [picks],rfl,List.Perm.refl _⟩
    · obtain ⟨p,hp,rfl,q⟩ := ih h
      refine ⟨(p.1,x::p.2),?_,rfl,?_⟩
      · simp only [picks,List.mem_cons,List.mem_map]
        exact Or.inr ⟨p,hp,rfl⟩
      · exact (List.Perm.swap x p.1 p.2).trans (q.cons x)
theorem pairs_ok {l : List Nat} {a b : Nat} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    ∃ p ∈ pairs l, (p.1::p.2.1::p.2.2).Perm l ∧ ((p.1 = a ∧ p.2.1 = b) ∨ (p.1 = b ∧ p.2.1 = a)) := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    have first (c : Nat) (hc : c ∈ xs) : ∃ p ∈ pairs (x::xs), (p.1::p.2.1::p.2.2).Perm (x::xs) ∧ p.1 = x ∧ p.2.1 = c := by
      obtain ⟨p,hp,rfl,q⟩ := picks_ok hc
      refine ⟨(x,p.1,p.2),?_,q.cons x,rfl,rfl⟩
      simp only [pairs,List.mem_append,List.mem_map]
      exact Or.inl ⟨p,hp,rfl⟩
    rcases List.mem_cons.mp ha with rfl | ha2
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd rfl hab
      · obtain ⟨p,h1,h2,h3,h4⟩ := first b hb
        exact ⟨p,h1,h2,Or.inl ⟨h3,h4⟩⟩
    · rcases List.mem_cons.mp hb with e | hb
      · subst e
        obtain ⟨p,h1,h2,h3,h4⟩ := first a ha2
        exact ⟨p,h1,h2,Or.inr ⟨h3,h4⟩⟩
      · obtain ⟨p,hp,q,e⟩ := ih ha2 hb
        refine ⟨(p.1,p.2.1,x::p.2.2),?_,?_,e⟩
        · simp only [pairs,List.mem_append,List.mem_map]
          exact Or.inr ⟨p,hp,rfl⟩
        · exact ((List.Perm.swap x p.2.1 p.2.2).cons p.1).trans ((List.Perm.swap x p.1 _).trans (q.cons x))

def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def beqL : List Nat → List Nat → Bool
  | [],[] => true
  | x::xs,y::ys => Nat.beq x y && beqL xs ys
  | _,_ => false
theorem beqL_ok {a b : List Nat} (h : beqL a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons => simp [beqL] at h
  | cons x xs ih => cases b with
    | nil => simp [beqL] at h
    | cons y ys =>
      simp only [beqL,Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1,ih h.2]
def ins (z : Nat) : List Nat → List Nat
  | [] => [z]
  | x::xs => bif Nat.ble z x then z::x::xs else x :: ins z xs
theorem mem_ins {z v : Nat} {l : List Nat} : v ∈ ins z l ↔ v = z ∨ v ∈ l := by
  induction l with
  | nil => simp [ins]
  | cons x xs ih =>
    unfold ins
    cases Nat.ble z x
    · simp only [cond_false,List.mem_cons,ih]
      tauto
    · simp
def kidN (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  ins z (bif ka then ins a (bif kb then ins b rest else rest) else bif kb then ins b rest else rest)
theorem kid_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidN rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v
  cases ka <;> cases kb <;> simp [kidN,kidW,kept,mem_ins] <;> aesop

def keeps : List (Bool × Bool) := [(true,true),(true,false),(false,true),(false,false)]
def bl (b : Bool) : Nat := bif b then 1 else 0
def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | m + 1, i => f i && span f m (i + 1)
theorem span_ok {f : Nat → Bool} : ∀ {m lo : Nat}, span f m lo = true → ∀ i, lo ≤ i → i < lo + m → f i = true
  | 0, _, _, _, h1, h2 => by omega
  | m + 1, lo, h, i, h1, h2 => by
    simp only [span, Bool.and_eq_true] at h
    by_cases he : i = lo
    · subst he; exact h.1
    · exact span_ok h.2 i (by omega) (by omega)
abbrev sp (f : Nat → Bool) (m lo : Nat) : Prop := ∀ j, lo ≤ j → j < lo + m → f j = true
theorem range_split {P : Nat → Prop} {a b c : Nat}
    (h1 : ∀ i, a ≤ i → i < b → P i) (h2 : ∀ i, b ≤ i → i < c → P i) :
    ∀ i, a ≤ i → i < c → P i := fun i ha hc =>
  if h : i < b then h1 i ha h else h2 i (by omega) hc

def mkCutF (u : Bool) (zAt : Nat → SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := zAt c.1
  (s.1, s.2.1, c.2.length, mkPool u (initPool s.1 s.2.2) c.2)

structure FTabs where
  nCuts : Nat
  cutAt : Nat → CutV
  posRows : List (Nat × Nat)
  nKws : Nat
  kwAt : Nat → KwD
  nPerms : Nat
  permAt : Nat → List Nat

def sortN (l : List Nat) : List Nat := l.foldr ins []
theorem mem_sortN {v : Nat} {l : List Nat} : v ∈ sortN l ↔ v ∈ l := by
  induction l with
  | nil => simp [sortN]
  | cons x xs ih =>
    change v ∈ ins x (sortN xs) ↔ _
    rw [mem_ins,ih]
    simp

inductive BTree (α : Type) where
  | l (vs : List α)
  | n (a b : BTree α)
abbrev TL {α : Type} (vs : List α) : BTree α := BTree.l vs
abbrev TN {α : Type} (a b : BTree α) : BTree α := BTree.n a b
def BTree.go {α : Type} : BTree α → Nat → List α
  | .l vs, _ => vs
  | .n a b, k => bif Nat.beq (k % 2) 0 then a.go (k / 2) else b.go (k / 2)
def BTree.get {α : Type} (d : α) (t : BTree α) (i : Nat) : α :=
  (t.go (i / 8)).getD (i % 8) d

def hintOK (u : Bool) (k : Nat) (nextN : Nat) (nextAt : Nat → List Nat) (t : FTabs)
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i 2000 then
    Nat.blt i t.nCuts && cutEval u k rest a b z ka kb (t.cutAt i)
  else bif Nat.blt i 5000 then
    let j := i - 2000
    let kd := kidN rest a b z ka kb
    !u && Nat.blt j t.nKws && Nat.beq kd.length (k+1) && kwList kd (t.kwAt j)
  else
    let code := i - 5000
    let pi := code % t.nPerms
    let nj := code / t.nPerms
    Nat.blt pi t.nPerms && Nat.blt nj nextN &&
      let pl := t.permAt pi
      let kd := kidN rest a b z ka kb
      beqL (bif pl.isEmpty then kd else sortN (kd.map (permN pl))) (nextAt nj)

def unpackW (swAt : Nat → Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | n + 1, x, acc =>
    let v := x % 4096
    bif Nat.beq v 0 then acc else swAt (v - 1) :: unpackW swAt n (x / 4096) acc
def getW (swAt : Nat → Nat) (p : Nat × Nat) : List Nat :=
  unpackW swAt 5 p.1 (unpackW swAt 5 p.2 [])
def unpackSh1 : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, x =>
    let v := x % 4096
    bif Nat.beq v 0 then [] else (v - 1) :: unpackSh1 n (x / 4096)
def takeSh : List Nat → List Nat × List Nat
  | [] => ([], [])
  | w :: ws =>
    let h := unpackSh1 5 w
    bif w.testBit 60 then
      let r := takeSh ws
      (h ++ r.1, r.2)
    else (h, ws)
def unpackSp : List Nat → List (Nat × Nat × Nat)
  | [] => []
  | w :: ws =>
    let v0 := w % 1073741824
    let v1 := (w / 1073741824) % 1073741824
    let h0 := v0 / 2048
    let h1 := v1 / 2048
    let rest := unpackSp ws
    let r1 := bif Nat.beq h1 0 then rest else (v1 % 64, (v1 / 64) % 32, h1 - 1) :: rest
    bif Nat.beq h0 0 then r1 else (v0 % 64, (v0 / 64) % 32, h0 - 1) :: r1
def splitIdx (idx : Nat) : List (Nat × Nat × Nat) → List (Nat × Nat) × List (Nat × Nat × Nat)
  | [] => ([], [])
  | (p, cid, h) :: xs =>
    bif Nat.beq p idx then
      let r := splitIdx idx xs
      ((cid, h) :: r.1, r.2)
    else ([], (p, cid, h) :: xs)
def allPairsIdx (f : Nat × Nat × List Nat → List (Nat × Nat) → Bool) :
    Nat → List (Nat × Nat × List Nat) → List (Nat × Nat × Nat) → Bool
  | _, [], _ => true
  | idx, p :: ps, sp =>
    let r := splitIdx idx sp
    f p r.1 && allPairsIdx f (idx + 1) ps r.2
theorem allPairsIdx_ok {f idx ps sp} (h : allPairsIdx f idx ps sp = true) :
    ∀ p ∈ ps, ∃ hs, f p hs = true := by
  induction ps generalizing idx sp with
  | nil => intro p hp; cases hp
  | cons q ps ih =>
    intro p hp
    simp only [allPairsIdx, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨_, h.1⟩
    · exact ih h.2 p hp

def keepsIdx : List (Bool × Bool × Nat) := [(true,true,0),(true,false,1),(false,true,2),(false,false,3)]
def kidOK (u : Bool) (T : Nat) (k rlen : Nat) (nextN : Nat) (nextAt : Nat → List Nat) (t : FTabs)
    (shCuts : List CutV) (rest : List Nat) (hints : List (Nat × Nat)) (a b z oBase : Nat) (kk : Bool × Bool × Nat) : Bool :=
  Nat.blt k (Nat.add rlen (Nat.add (bl kk.1) (bl kk.2.1))) ||
  hints.any (fun ch => (Nat.beq ch.1 0 || Nat.beq ch.1 (Nat.add oBase kk.2.2)) &&
    hintOK u k nextN nextAt t rest a b z kk.1 kk.2.1 ch.2) ||
  shCuts.any (cutEval u k rest a b z kk.1 kk.2.1) ||
  sepAuto u T t.posRows rest a b z kk.1 kk.2.1

def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (T : Nat) (k : Nat) (nextN : Nat) (nextAt : Nat → List Nat) (t : FTabs)
    (shCuts : List CutV) (s : List Nat) (p : Nat × Nat × List Nat) (hints : List (Nat × Nat)) : Bool :=
  let rlen := p.2.2.length
  (opsOf u).all fun o =>
    let z := nb o p.1 p.2.1
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      let oBase := Nat.add (Nat.mul o 4) 1
      keepsIdx.all (kidOK u T k rlen nextN nextAt t shCuts p.2.2 hints p.1 p.2.1 z oBase)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2^64)
  | x::y::l => Nat.blt x y && asc (y::l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2^64 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil =>
      simp only [asc,Nat.blt_eq] at h
      simpa using h
    | cons y l =>
      simp only [asc,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨?_,i1⟩,?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (by simp))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1,h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd,?_⟩
  refine nd.map_on ?_
  intro x hx y hy e
  exact W_inj (h2 x hx) (h2 y hy) e

def stOKF (u : Bool) (T : Nat) (t : FTabs) (k : Nat) (nextN : Nat) (nextAt : Nat → List Nat)
    (s : List Nat) (hs : List Nat) : Bool :=
  let sh := takeSh hs
  let shCuts := (sh.1.filter (fun i => Nat.blt i t.nCuts)).map t.cutAt
  asc s && !(mem1 T s) && allPairsIdx (pairOK u T k nextN nextAt t shCuts s) 0 (pairs s) (unpackSp sh.2)

abbrev FTabsP (u : Bool) (R : List Nat) (T : Nat) (t : FTabs) : Prop :=
  (∀ i < t.nCuts, CutP u R T (t.cutAt i)) ∧
  t.posRows.all (posOK T) = true ∧
  (∀ i < t.nKws, kwOK T (t.kwAt i) = true) ∧
  (∀ i < t.nPerms, symOK T (t.permAt i) = true)
theorem FTabsP.c {u R T t} (h : FTabsP u R T t) : ∀ i < t.nCuts, CutP u R T (t.cutAt i) := h.1
theorem FTabsP.s {u R T t} (h : FTabsP u R T t) : t.posRows.all (posOK T) = true := h.2.1
theorem FTabsP.k {u R T t} (h : FTabsP u R T t) : ∀ i < t.nKws, kwOK T (t.kwAt i) = true := h.2.2.1
theorem FTabsP.p {u R T t} (h : FTabsP u R T t) : ∀ i < t.nPerms, symOK T (t.permAt i) = true := h.2.2.2

def LevelNF (u : Bool) (T k n : Nat) (stAt : Nat → List Nat) : Prop :=
  ∀ j < n, Impossible u (W T) k ((stAt j).map W).toFinset

theorem cutsGoodF {u R T nZ nC} {zAt : Nat → SliceD} {cAt : Nat → Nat × List (Nat × Nat × Nat)}
    (hZ : ∀ i < nZ, SliceN u R T (zAt i))
    (hC : span (fun i => Nat.blt (cAt i).1 nZ) nC 0 = true) :
    ∀ i < nC, CutP u R T (mkCutF u zAt (cAt i)) := by
  intro i hi
  have hlt : (cAt i).1 < nZ := by simpa only [Nat.blt_eq] using span_ok hC i (Nat.zero_le i) (by omega)
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩ := hZ (cAt i).1 hlt
  have ps : PS u f (roots.map observe) (initPool (zAt (cAt i).1).1 (zAt (cAt i).1).2.2) := by
    intro v hv'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank,b1,b2⟩ := mkPool_ok (cAt i).2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  refine ⟨f,roots,bank,dom,nc,?_,b2,lo⟩
  simpa [mkCutF] using b1

theorem stStepF {u R T E t k nextN nextAt s hs} (hB : baseOK T R E = true) (ht : FTabsP u R T t)
    (hn : LevelNF u T k nextN nextAt)
    (h : stOKF u T t k nextN nextAt s hs = true) : Impossible u (W T) (k+1) (s.map W).toFinset := by
  have b := baseOK_ok hB
  simp only [stOKF,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨ha,hT⟩,hz⟩ := h
  obtain ⟨nd,ndW⟩ := asc_nodup ha
  have lt := (asc_ok ha).2
  have hTm : W T ∉ s.map W := by
    intro hm
    obtain ⟨x,hx,e⟩ := List.mem_map.mp hm
    have := W_inj (lt x hx) b.lt e
    subst this
    have : mem1 x s = true := List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
    rw [hT] at this
    exact Bool.noConfusion this
  apply enum_step ndW hTm
  intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
  obtain ⟨a,ham,rfl⟩ := List.mem_map.mp ha'
  obtain ⟨c,hcm,rfl⟩ := List.mem_map.mp hb'
  have hac : a ≠ c := fun h => hab (by rw [h])
  have inOps : ∀ {o : Nat}, allowed u o → o ∈ opsOf u := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · have : o = 0 ∨ o = 1 := by omega
        simpa [opsOf] using this
      · exact Bool.noConfusion h
    · have : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases h with h | ⟨_,h⟩ <;> omega
      simpa [opsOf] using this
  have opk : ∀ {o : Nat}, allowed u o → opOK u o = true := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · simpa only [opOK,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  obtain ⟨p,hp,perm,ho⟩ := pairs_ok ham hcm hac
  obtain ⟨x,hx⟩ := allPairsIdx_ok hz p hp

  have core : ∀ (o : Nat) (ja jb : Bool), allowed u o → W (nb o p.1 p.2.1) = bin d (W a) (W c) →
      (p.2.2.length + (bl ja + bl jb) ≤ k) →
      Impossible u (W T) k (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).toFinset := by
    intro o ja jb ho4 hW hl
    have hf := List.all_eq_true.mp hx o (inOps ho4)
    simp only [Bool.or_eq_true] at hf
    have pm (v : Nat) : v ∈ s ↔ v = p.1 ∨ v = p.2.1 ∨ v ∈ p.2.2 := by
      rw [←perm.mem_iff]
      simp
    rcases hf with ((hf | hf) | hf) | hf
    · exfalso
      obtain ⟨y,hy,e⟩ := List.any_eq_true.mp hf
      apply fresh
      rw [←hW,←Nat.eq_of_beq_eq_true e]
      exact List.mem_map_of_mem hy
    · exfalso
      apply hprop.1
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      rfl
    · exfalso
      apply hprop.2
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      exact W_full
    have hki : ∃ ki, (ja, jb, ki) ∈ keepsIdx := by
      cases ja <;> cases jb
      · exact ⟨3, by simp [keepsIdx]⟩
      · exact ⟨2, by simp [keepsIdx]⟩
      · exact ⟨1, by simp [keepsIdx]⟩
      · exact ⟨0, by simp [keepsIdx]⟩
    obtain ⟨ki, hkim⟩ := hki
    have hk := List.all_eq_true.mp hf (ja, jb, ki) hkim
    simp only [kidOK,Bool.or_eq_true] at hk
    have ndp : ((p.1::p.2.1::p.2.2).map W).Nodup := (perm.map W).nodup_iff.mpr ndW
    simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
    have nk : (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).Nodup := by
      have n1 := kept_nd jb (W p.2.1) _ ndp.2.2 ndp.2.1
      have n2 : W p.1 ∉ kept jb (W p.2.1) (p.2.2.map W) := by
        cases jb
        · exact ndp.1.2
        · simp only [kept,ite_true,List.mem_cons,not_or]
          exact ndp.1
      refine List.nodup_cons.mpr ⟨?_,kept_nd ja _ _ n1 n2⟩
      intro hm
      apply fresh
      rw [←hW]
      have sub : W (nb o p.1 p.2.1) ∈ (p.1::p.2.1::p.2.2).map W := by
        rcases mem_kept hm with h | h
        · rw [h]; simp
        · rcases mem_kept h with h | h
          · rw [h]; simp
          · simp [h]
      exact (perm.map W).mem_iff.mp sub
    rcases hk with ((hk | hk) | hk) | hk
    · exfalso
      rw [Nat.blt_eq] at hk
      have : k < p.2.2.length + (bl ja + bl jb) := hk
      omega
    · obtain ⟨ch,_,hch⟩ := List.any_eq_true.mp hk
      have hi := (Bool.and_eq_true _ _ |>.mp hch).2
      let i := ch.2
      change hintOK u k nextN nextAt t p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb i = true at hi
      unfold hintOK at hi
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^64 := by
        intro x hx
        have hx' : x = nb o p.1 p.2.1 ∨ x ∈ s := by
          unfold kidN at hx
          rw [mem_ins] at hx
          rcases hx with hx | hx
          · exact Or.inl hx
          · right
            rw [pm]
            cases ja <;> cases jb <;> simp only [Bool.cond_true,Bool.cond_false,mem_ins] at hx <;> tauto
        rcases hx' with rfl | hx'
        · have l1 : p.1 < 2^64 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^64 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^64 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
          unfold nb
          cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
            first | exact la | exact Nat.or_lt_two_pow l1 l2 | exact Nat.xor_lt_two_pow l1 la | exact Nat.xor_lt_two_pow l2 la
        · exact lt x hx'
      cases h1 : Nat.blt i 2000
      · rw [h1,Bool.cond_false] at hi
        cases h2 : Nat.blt i 5000
        · rw [h2,Bool.cond_false] at hi
          simp only [Bool.and_eq_true, Nat.blt_eq] at hi
          obtain ⟨⟨hpi, hnj⟩, he⟩ := hi
          rw [←kid_fin]
          cases hpl : (t.permAt ((i - 5000) % t.nPerms)).isEmpty
          · rw [hpl, Bool.cond_false] at he
            apply perm_sound (t.permAt ((i - 5000) % t.nPerms)) (ht.p _ hpi)
            have : (((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map (permN (t.permAt ((i - 5000) % t.nPerms)))).map W).toFinset = ((nextAt ((i - 5000) / t.nPerms)).map W).toFinset := by
              rw [←beqL_ok he]
              ext v
              simp only [List.mem_toFinset,List.mem_map,mem_sortN]
            rw [this]
            exact hn _ hnj
          · rw [hpl, Bool.cond_true] at he
            rw [beqL_ok he]
            exact hn _ hnj
        · rw [h2,Bool.cond_true] at hi
          simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hi
          obtain ⟨⟨⟨hu, hlt_kw⟩, hlen⟩, hkw⟩ := hi
          rw [←kid_fin]
          have sz := Nat.eq_of_beq_eq_true hlen
          have nd' : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).Nodup := by
            apply List.dedup_eq_self.mp
            apply (List.dedup_sublist _).eq_of_length
            have c1 : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).toFinset.card = (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).length := by
              rw [kid_fin,List.toFinset_card_of_nodup nk]
            rw [List.card_toFinset] at c1
            rw [c1,List.length_map]
            have il : ∀ (z : Nat) (l : List Nat), (ins z l).length = l.length + 1 := by
              intro z l
              induction l with
              | nil => rfl
              | cons x xs ih =>
                unfold ins
                cases Nat.ble z x
                · rw [Bool.cond_false,List.length_cons,ih,List.length_cons]
                · rfl
            unfold kidN kidW
            cases ja <;> cases jb <;> simp [kept,il]
          subst hu
          exact kw_sound nd' sz sub (t.kwAt (i - 2000)) (ht.k _ hlt_kw) hkw
      · rw [h1,Bool.cond_true] at hi
        simp only [Bool.and_eq_true, Nat.blt_eq] at hi
        exact cut_sound (ht.c _ hi.1) (opk ho4) nk hi.2
    · obtain ⟨c, hc, hce⟩ := List.any_eq_true.mp hk
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
      have hlt : i < t.nCuts := Nat.blt_eq.mp (List.mem_filter.mp hi).2
      exact cut_sound (ht.c i hlt) (opk ho4) nk hce
    · exact sepAuto_sound b.lt ht.s hk
  have rp : (((s.map W).erase (W a)).erase (W c)).Perm (p.2.2.map W) := by
    have e : (W a :: W c :: p.2.2.map W).Perm (s.map W) := by
      rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact perm.map W
      · exact (List.Perm.swap _ _ _).trans (perm.map W)
    have e1 := e.erase (W a)
    rw [List.erase_cons_head] at e1
    have e2 := e1.erase (W c)
    rw [List.erase_cons_head] at e2
    exact e2.symm
  have lenr : (((s.map W).erase (W a)).erase (W c)).length = p.2.2.length := by
    rw [rp.length_eq,List.length_map]
  have fits : p.2.2.length + (bl ka + bl kb) ≤ k := by
    have h := hlen
    unfold childTwo at h
    cases ka <;> cases kb <;> simp [kept,lenr] at h <;> simp [bl] <;> omega
  rw [Nat.add_sub_cancel]
  rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have r := core d ka kb hd (W_nb _ _ _) fits
    have e : (childTwo (s.map W) (W p.1) (W p.2.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb).toFinset := by
      unfold childTwo kidW
      rw [W_nb]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff]
    rw [e]
    exact r
  · have hfl := flip_flip hd
    have r := core (flipOp d) kb ka hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) (by omega)
    have e : (childTwo (s.map W) (W p.2.1) (W p.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb (flipOp d) p.1 p.2.1) kb ka).toFinset := by
      unfold childTwo kidW
      rw [W_nb,bin_flip hd]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff] <;> tauto
    rw [e]
    exact r

theorem levelStepF {u R T E t k nextN nextAt curN} {curSt : Nat → List Nat} {curH : Nat → List Nat}
    (hB : baseOK T R E = true) (ht : FTabsP u R T t)
    (hI : LevelNF u T k nextN nextAt)
    (h : ∀ j, 0 ≤ j → j < curN → stOKF u T t k nextN nextAt (curSt j) (curH j) = true) :
    LevelNF u T (k+1) curN curSt :=
  fun j hj => stStepF hB ht hI (h j (Nat.zero_le j) hj)

theorem lowSearchF {u R T E K curN} {curSt : Nat → List Nat} (hB : baseOK T R E = true)
    (hI : LevelNF u T K curN curSt) (h0 : 0 < curN) (heq : beqL (curSt 0) (R.map xN) = true) :
    LowN u R T (K+1) := by
  apply lowOf hB
  have h := hI 0 h0
  rw [beqL_ok heq] at h
  simpa only [rootsW,List.map_map,Function.comp_def] using h

noncomputable def swT : BTree Nat := TN (TN (TN (TN (TN (TN (
  TL [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xfcfcfcfcfcfcfcfc,0xffccffccffccffcc,0xfff0fff0fff0fff0,0xfe00fe00fe00fe,0xffaaffaaffaaffaa]) (
  TL [0x2222222222222222,0xffccccccffcccccc,0xffffffff00000000,0xffffffffff000000,0xccccffccccccffcc,0xccffccccccffcccc,0x3300330033003300,0x3333000033330000])) (
  TL [0xd0d0d0d0d0d0d0d0,0xa0a0a0a0a0a0a0a,0x3333330033333300,0xf0caf8c0f0caf8c,0x2a2a2a2a2a2a2a2a,0xff00ffaaff00ffaa,0xc0c0c0eac0c0c0ea,0xaa000000aa])) (TN (
  TL [0xa0a0a0a0a0a0a0a0,0xc0c0c0c0c0c0c0c0,0x8080808080808080,0xaaa0aaa0aaa0aaa,0xe8e8e8c0e8e8e8c0,0x8f8f8f808f8f8f80,0x4c4c4c4c4c4c4c4c,0xaaaaaa88aaaaaa88]) (
  TL [0x202020202020202,0xc4c4c4c4c4c4c4c4,0xddd0ddd0ddd0ddd0,0xf0c0f0c0f0c0f0c0,0xff00ffccff00ffcc,0xdddddd00dddddd00,0xcc44cc44cc44cc44,0xf050f050f050f050]))) (TN (TN (
  TL [0xfffffefefffffefe,0xf3f2f3f2f3f2f3f2,0xff00fe00ff00fe00,0xfffffffafffffffa,0xf0f0f0e0f0f0f0e,0xfffa0000fffa,0xccccccc8ccccccc8,0xffee0000ffee]) (
  TL [0xaaaa8888aaaa8888,0x88888a8a88888a8a,0x8880888088808880,0xeeec0000eeec,0xa080a080a080a08,0xaa880000aa88,0x55445f4c55445f4c,0xaa0aaa0aaa0aaa0a])) (TN (
  TL [0xa222a000a222a,0xecececccecececcc,0xfafafaf0fafafaf0,0x5a5a5af05a5a5af0,0x8888880088888800,0x7f7f7f007f7f7f00,0xf0f0f000f0f0f00,0xf8f8f8f8f8f8f8f8]) (
  TL [0xf000f000f000f0,0x44cc44cc44cc44cc,0xc8c8c8c8c8c8c8c8,0xc0ccc0ccc0ccc0cc,0xaa00aa00aa00aa,0x4444444444444444,0xeeeeee00eeeeee,0xf000f000f000f000])))) (TN (TN (TN (
  TL [0xffffff00ffffff00,0xeeee0000eeee,0xfff00000fff0,0xfafafafafafafafa,0xfffff0f0fffff0f0,0xffffffeeffffffee,0xfafa0000fafa,0xfffcfffcfffcfffc]) (
  TL [0xff3cff3cff3cff3c,0x3c3c00003c3c,0x2828282828282828,0x8282828282828282,0x2a2a2aaa2a2a2aaa,0x808080aa808080aa,0xf0f0f000f0f0f000,0x888888aa888888aa])) (TN (
  TL [0xaaaa0000aaaa,0xfcfcfc00fcfcfc00,0xffffc0c0ffffc0c0,0xaaaaaa80aaaaaa80,0xfcfcfcc0fcfcfcc0,0xa8a8a800a8a8a800,0x5757570057575700,0xa8a8a8a8a8a8a8a8]) (
  TL [0xc0c0c0ccc0c0c0cc,0x808080808080808,0x888800008888,0xcececececececece,0xff0aff0aff0aff0a,0xa0a00000a0a,0xcccceeeecccceeee,0xcc00cc00cc00cc]))) (TN (TN (
  TL [0xfffffffcfffffffc,0xfffefffefffefffe,0xaaaaaaa8aaaaaaa8,0xfffffffefffffffe,0xaaaafffeaaaafffe,0xfe000000fe,0xf0e00000f0e,0xf0f0fefef0f0fefe]) (
  TL [0xc8c8c8c0c8c8c8c0,0xe0e0e0c0e0e0e0c,0xa0a0a000a0a0a00,0xc0c0ccc0c0c0ccc,0xc0c0c0f0c0c0c0f0,0xffff8080ffff8080,0xecececececececec,0xffa0ffa0ffa0ffa0])) (TN (
  TL [0xf0f0f080f0f0f08,0x3f3f3f003f3f3f00,0xcfcfcf00cfcfcf00,0xc0c0c0c0c0c0c0c,0x5f4c5f4c5f4c5f4c,0xccc0ccc0ccc0ccc0,0xeeeceeeceeeceeec,0x44444c4c44444c4c]) (
  TL [0xe000e000e000e000,0x1010f0f01010f0f0,0xfeeefeeefeeefeee,0xf0000000f0000000,0xf0f0f000f0f0f0,0xbabababababababa,0x3222322232223222,0xfcccccccfccccccc]))))) (TN (TN (TN (TN (TN (
  TL [0xfefefefefefefefe,0xff00ff00ff00ff00,0xee00ee00ee00ee,0xeeeeeeeeeeeeeeee,0xfffffafafffffafa,0xffffffccffffffcc,0xfffafffafffafffa,0xfffffcfcfffffcfc]) (
  TL [0xff000000ff00,0xff000000ff0000])) (
  TL [0xc0c0cae0c0c0cae,0x2a2a2a002a2a2a00,0xffc0ffc0ffc0ffc0,0xffffffc0ffffffc0,0xffc00000ffc0,0xffa8ffa8ffa8ffa8,0xa8a80000a8a8,0x3c3c3c3c3c3c3c3c])) (TN (
  TL [0xaaaaaa00aaaaaa00,0xff88ff88ff88ff88,0xffff8888ffff8888,0xeaeaeac0eaeaeac0,0x5f5f5f005f5f5f00,0xaa88aa88aa88aa88,0xe0e0e0c0e0e0e0c0,0xfcfcfc54fcfcfc54]) (
  TL [0xaa80aa80aa80aa80,0xc0c0c000c0c0c000,0xaaa8aaa8aaa8aaa8,0xfffc0000fffc,0xffffaa88ffffaa88,0xccccccc0ccccccc0,0xf0f0f0c0f0f0f0c,0x8888a8a88888a8a8]))) (TN (TN (
  TL [0xf0f0f0e0f0f0f0e0,0xfffe0000fffe,0xff32ff32ff32ff32,0xffffaaaaffffaaaa,0xfffffff0fffffff0,0xf0e0f0e0f0e0f0e,0xffeeffeeffeeffee,0xffffeeeeffffeeee]) (
  TL [0xffccf0c0ffccf0c0,0x8888888088888880,0xfafafaf8fafafaf8,0xa0a0a080a0a0a08,0x4444444c4444444c,0x505050f0505050f0,0xa0a0aaa0a0a0aaa,0xf8f8f8f0f8f8f8f0])) (TN (
  TL [0xaaa0aaa0aaa0aaa0,0xffec0000ffec,0xffffa0a0ffffa0a0,0xf080f080f080f08,0x7070707070707070,0xffcc0000ffcc,0xf0c0f0c0f0c0f0c,0x8f8f8f008f8f8f00]) (
  TL [0xf0f00000f0f00000,0x10f0f0f010f0f0f0,0xe0e0e0e0e0e0e0e0,0xee00ee00ee00ee00,0xfaaafaaafaaafaaa,0xfcccfcccfcccfccc,0xeeeeeee0eeeeeee,0xff000000ff000000])))) (TN (TN (TN (
  TL [0xffff0000ffff0000,0xfefe0000fefe,0xaaaafefeaaaafefe,0xfa00fa00fa00fa,0xffffffaaffffffaa,0xe0e0e0e0e0e0e0e,0xffffccccffffcccc,0xf0a0f0a0f0a0f0a]) (
  TL [0xcfcfcfc0cfcfcfc0,0x545454fc545454fc,0x8a8a8a008a8a8a00,0x8a8a8a8a8a8a8a8a,0x80808aa080808aa,0xaeaeae0caeaeae0c,0x5070507050705070,0xa0a2a2a0a0a2a2a])) (TN (
  TL [0x3c3c3c003c3c3c00,0xc3c3c300c3c3c300,0x20202aa020202aa,0xfaf8faf8faf8faf8,0xffffa080ffffa080,0x5a5a78785a5a7878,0xaa88a080aa88a080,0xaaaaa0a0aaaaa0a0]) (
  TL [0xc0c00000c0c0,0xfcfc0000fcfc,0xff0cff0cff0cff0c,0xc0c00000c0c,0x3030303030303030,0xccccfcfcccccfcfc,0xcc0ccc0ccc0ccc0c,0xcc000000cc]))) (TN (TN (
  TL [0xeeeefffeeeeefffe,0xaafe0000aafe,0xffff00eeffff00ee,0x333200003332,0xee000000ee,0x323200003232,0x2aaa2aaa2aaa2aaa,0x8888888888888888]) (
  TL [0xcccc0000cccc,0xfff8fff8fff8fff8,0xecec0000ecec,0xff70ff70ff70ff70,0xffffff88ffffff88,0xff880000ff88,0x8888f8f88888f8f8,0xff00fff0ff00fff0])) (TN (
  TL [0x5f5f5f4c5f5f5f4c,0xaaaaaaa0aaaaaaa0,0x4c4c4ccc4c4c4ccc,0xcccccc00cccccc00,0xeeeeeecceeeeeecc,0x444444cc444444cc,0x8f8f8f888f8f8f88,0x2f2f2f002f2f2f00]) (
  TL [0x1010101010101010,0x3000300030003000,0xa0a0f0f0a0a0f0f0,0x5050505050505050,0x5500550055005500,0x3332333233323332,0x5550555055505550,0x7700770077007700])))))
noncomputable def swAt (i : Nat) : Nat := swT.get 0 i

def s11_T : Nat := 0xe8e8e8e8e8e8e8e8
def s11_R : List Nat := [0, 1, 2]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s11_Y : ∀ i < 0, SliceN true s11_R s11_T (s11_zAt i) := by omega
noncomputable def s11_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s11_cutAt (i : Nat) : CutV := mkCutF true s11_zAt (s11_cAt i)
noncomputable def s11_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s11_permAt (_ : Nat) : List Nat := []
noncomputable def s11_t : FTabs := ⟨0, s11_cutAt, [(3,8),(5,32),(6,64)], 0, s11_kwAt, 0, s11_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s11_W : FTabsP true s11_R s11_T s11_t :=
  ⟨cutsGoodF s11_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s11_T (s11_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s11_T (s11_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s11_st2 (_ : Nat) : List Nat := []
theorem s11_I2 : LevelNF true s11_T 2 0 s11_st2 := by intro j hj; omega
noncomputable def s11_stT3 : BTree (Nat × Nat) := 
  TL [(50339841,0)]
noncomputable def s11_st3 (i : Nat) : List Nat := getW swAt (s11_stT3.get (0,0) i)
noncomputable def s11_hT3 : BTree (List Nat) := 
  TL [[]]
noncomputable def s11_h3 (i : Nat) : List Nat := s11_hT3.get [] i
noncomputable def s11_chk3 (j : Nat) : Bool := stOKF true s11_T s11_t 2 0 s11_st2 (s11_st3 j) (s11_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s11_C3 : sp s11_chk3 1 0 := span_ok (by decide +kernel)
theorem s11_I3 : LevelNF true s11_T 3 1 s11_st3 := levelStepF s11_B s11_W s11_I2 s11_C3
theorem s11_L : LowN true s11_R s11_T 4 := lowSearchF s11_B s11_I3 (by omega) (by decide +kernel)

def s16_T : Nat := 0xfee8fee8fee8fee8
def s16_R : List Nat := [0, 1, 2, 3]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
theorem s16_S0 : SliceN true s16_R s16_T (0x5555555555555555,4,[1, 2, 3]) := mkSlice (w:=0) s16_B s11_B s11_L (by decide +kernel)
theorem s16_S1 : SliceN true s16_R s16_T (0x3333333333333333,4,[0, 2, 3]) := mkSlice (w:=0) s16_B s11_B s11_L (by decide +kernel)
theorem s16_S2 : SliceN true s16_R s16_T (0xf0f0f0f0f0f0f0f,4,[0, 1, 3]) := mkSlice (w:=0) s16_B s11_B s11_L (by decide +kernel)
theorem s16_S3 : SliceN true s16_R s16_T (0xff00ff00ff00ff,4,[0, 1, 2]) := mkSlice (w:=0) s16_B s11_B s11_L (by decide +kernel)
def s16_zAt : Nat → SliceD
  | 0 => (0x5555555555555555,4,[1,2,3])
  | 1 => (0x3333333333333333,4,[0,2,3])
  | 2 => (0xf0f0f0f0f0f0f0f,4,[0,1,3])
  | 3 => (0xff00ff00ff00ff,4,[0,1,2])
  | _ => (0,0,[])
theorem s16_Y : ∀ i < 4, SliceN true s16_R s16_T (s16_zAt i) := by
  intro i hi; interval_cases i
  · exact s16_S0
  · exact s16_S1
  · exact s16_S2
  · exact s16_S3
noncomputable def s16_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[]),(1,[]),(2,[]),(3,[])]
noncomputable def s16_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s16_cT.get (0,[]) i
noncomputable def s16_cutAt (i : Nat) : CutV := mkCutF true s16_zAt (s16_cAt i)
noncomputable def s16_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s16_permAt : Nat → List Nat
  | 0 => []
  | 1 => [2]
  | 2 => [1]
  | 3 => [2,1]
  | 4 => [1,2]
  | 5 => [1,2,1]
  | 6 => [1,0]
  | 7 => [0,1]
  | 8 => [0,2,1]
  | 9 => [1,2,0,1]
  | 10 => [0,1,2]
  | 11 => [0,1,2,1]
  | _ => []
noncomputable def s16_t : FTabs := ⟨4, s16_cutAt, [(3,8),(5,32),(9,512),(6,64),(12,4096),(10,1024),(7,128)], 0, s16_kwAt, 12, s16_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s16_W : FTabsP true s16_R s16_T s16_t :=
  ⟨cutsGoodF s16_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s16_T (s16_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s16_T (s16_permAt j)) 12 0 = true) i (Nat.zero_le i) hi⟩
def s16_st2 (_ : Nat) : List Nat := []
theorem s16_I2 : LevelNF true s16_T 2 0 s16_st2 := by intro j hj; omega
noncomputable def s16_stT3 : BTree (Nat × Nat) := 
  TL [(0x6005004001,0),(0x3002001007,0)]
noncomputable def s16_st3 (i : Nat) : List Nat := getW swAt (s16_stT3.get (0,0) i)
noncomputable def s16_hT3 : BTree (List Nat) := 
  TL [[12290],[]]
noncomputable def s16_h3 (i : Nat) : List Nat := s16_hT3.get [] i
noncomputable def s16_chk3 (j : Nat) : Bool := stOKF true s16_T s16_t 2 0 s16_st2 (s16_st3 j) (s16_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s16_C3 : sp s16_chk3 2 0 := span_ok (by decide +kernel)
theorem s16_I3 : LevelNF true s16_T 3 2 s16_st3 := levelStepF s16_B s16_W s16_I2 s16_C3
noncomputable def s16_stT4 : BTree (Nat × Nat) := 
  TL [(0x5008003002001,0),(0xa009003002001,0),(0xa00300200100b,0)]
noncomputable def s16_st4 (i : Nat) : List Nat := getW swAt (s16_stT4.get (0,0) i)
noncomputable def s16_hT4 : BTree (List Nat) := 
  TL [[8193,10254848],[4,10267401],[]]
noncomputable def s16_h4 (i : Nat) : List Nat := s16_hT4.get [] i
noncomputable def s16_chk4 (j : Nat) : Bool := stOKF true s16_T s16_t 3 2 s16_st3 (s16_st4 j) (s16_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s16_C4 : sp s16_chk4 3 0 := span_ok (by decide +kernel)
theorem s16_I4 : LevelNF true s16_T 4 3 s16_st4 := levelStepF s16_B s16_W s16_I3 s16_C4
noncomputable def s16_stT5 : BTree (Nat × Nat) := 
  TL [(0xa00300c002001,0)]
noncomputable def s16_st5 (i : Nat) : List Nat := getW swAt (s16_stT5.get (0,0) i)
noncomputable def s16_hT5 : BTree (List Nat) := 
  TL [[0x4003002001,0x272870c09c99c2,0x271c71809c69c5,0x2744b1c09ca9c7,0x2742b2009cb1c8]]
noncomputable def s16_h5 (i : Nat) : List Nat := s16_hT5.get [] i
noncomputable def s16_chk5 (j : Nat) : Bool := stOKF true s16_T s16_t 4 3 s16_st4 (s16_st5 j) (s16_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s16_C5 : sp s16_chk5 1 0 := span_ok (by decide +kernel)
theorem s16_I5 : LevelNF true s16_T 5 1 s16_st5 := levelStepF s16_B s16_W s16_I4 s16_C5
noncomputable def s16_stT6 : BTree (Nat × Nat) := 
  TL [(0xa003002001,0)]
noncomputable def s16_st6 (i : Nat) : List Nat := getW swAt (s16_stT6.get (0,0) i)
noncomputable def s16_hT6 : BTree (List Nat) := 
  TL [[0x4003002001,0x271650409c4940,0x272050c09c6142,0x272451409c8944]]
noncomputable def s16_h6 (i : Nat) : List Nat := s16_hT6.get [] i
noncomputable def s16_chk6 (j : Nat) : Bool := stOKF true s16_T s16_t 5 1 s16_st5 (s16_st6 j) (s16_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s16_C6 : sp s16_chk6 1 0 := span_ok (by decide +kernel)
theorem s16_I6 : LevelNF true s16_T 6 1 s16_st6 := levelStepF s16_B s16_W s16_I5 s16_C6
theorem s16_L : LowN true s16_R s16_T 7 := lowSearchF s16_B s16_I6 (by omega) (by decide +kernel)

def s15_T : Nat := 0xfffefee8fffefee8
def s15_R : List Nat := [0, 1, 2, 3, 4]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
theorem s15_S0 : SliceN true s15_R s15_T (0x5555555555555555,7,[1, 2, 3, 4]) := mkSlice (w:=0) s15_B s16_B s16_L (by decide +kernel)
theorem s15_S1 : SliceN true s15_R s15_T (0x3333333333333333,7,[0, 2, 3, 4]) := mkSlice (w:=0) s15_B s16_B s16_L (by decide +kernel)
theorem s15_S2 : SliceN true s15_R s15_T (0x1111111111111111,4,[2, 3, 4]) := mkSlice (w:=0) s15_B s11_B s11_L (by decide +kernel)
theorem s15_S3 : SliceN true s15_R s15_T (0x505050505050505,4,[1, 3, 4]) := mkSlice (w:=0) s15_B s11_B s11_L (by decide +kernel)
theorem s15_S4 : SliceN true s15_R s15_T (0xf000f000f000f,4,[0, 1, 4]) := mkSlice (w:=0) s15_B s11_B s11_L (by decide +kernel)
theorem s15_S5 : SliceN true s15_R s15_T (0xf0f00000f0f,4,[0, 1, 3]) := mkSlice (w:=0) s15_B s11_B s11_L (by decide +kernel)
theorem s15_S6 : SliceN true s15_R s15_T (0xff000000ff,4,[0, 1, 2]) := mkSlice (w:=0) s15_B s11_B s11_L (by decide +kernel)
theorem s15_S7 : SliceN true s15_R s15_T (0x55005500550055,4,[1, 2, 4]) := mkSlice (w:=0) s15_B s11_B s11_L (by decide +kernel)
theorem s15_S8 : SliceN true s15_R s15_T (0xf0f0f0f0f0f0f0f,7,[0, 1, 3, 4]) := mkSlice (w:=0) s15_B s16_B s16_L (by decide +kernel)
theorem s15_S9 : SliceN true s15_R s15_T (0x555500005555,4,[1, 2, 3]) := mkSlice (w:=0) s15_B s11_B s11_L (by decide +kernel)
theorem s15_S10 : SliceN true s15_R s15_T (0x33003300330033,4,[0, 2, 4]) := mkSlice (w:=0) s15_B s11_B s11_L (by decide +kernel)
theorem s15_S11 : SliceN true s15_R s15_T (0x333300003333,4,[0, 2, 3]) := mkSlice (w:=0) s15_B s11_B s11_L (by decide +kernel)
theorem s15_S12 : SliceN true s15_R s15_T (0xff00ff00ff00ff,7,[0, 1, 2, 4]) := mkSlice (w:=0) s15_B s16_B s16_L (by decide +kernel)
theorem s15_S13 : SliceN true s15_R s15_T (0x303030303030303,4,[0, 3, 4]) := mkSlice (w:=0) s15_B s11_B s11_L (by decide +kernel)
theorem s15_S14 : SliceN true s15_R s15_T (0xffff0000ffff,7,[0, 1, 2, 3]) := mkSlice (w:=0) s15_B s16_B s16_L (by decide +kernel)
def s15_zAt : Nat → SliceD
  | 0 => (0x5555555555555555,7,[1,2,3,4])
  | 1 => (0x3333333333333333,7,[0,2,3,4])
  | 2 => (0x1111111111111111,4,[2,3,4])
  | 3 => (0x505050505050505,4,[1,3,4])
  | 4 => (0xf000f000f000f,4,[0,1,4])
  | 5 => (0xf0f00000f0f,4,[0,1,3])
  | 6 => (0xff000000ff,4,[0,1,2])
  | 7 => (0x55005500550055,4,[1,2,4])
  | 8 => (0xf0f0f0f0f0f0f0f,7,[0,1,3,4])
  | 9 => (0x555500005555,4,[1,2,3])
  | 10 => (0x33003300330033,4,[0,2,4])
  | 11 => (0x333300003333,4,[0,2,3])
  | 12 => (0xff00ff00ff00ff,7,[0,1,2,4])
  | 13 => (0x303030303030303,4,[0,3,4])
  | 14 => (0xffff0000ffff,7,[0,1,2,3])
  | _ => (0,0,[])
theorem s15_Y : ∀ i < 15, SliceN true s15_R s15_T (s15_zAt i) := by
  intro i hi; interval_cases i
  · exact s15_S0
  · exact s15_S1
  · exact s15_S2
  · exact s15_S3
  · exact s15_S4
  · exact s15_S5
  · exact s15_S6
  · exact s15_S7
  · exact s15_S8
  · exact s15_S9
  · exact s15_S10
  · exact s15_S11
  · exact s15_S12
  · exact s15_S13
  · exact s15_S14
noncomputable def s15_cT : BTree (Nat × List (Nat × Nat × Nat)) := TN (TN (TN (TN (
  TL [(0,[]),(1,[]),(2,[]),(0,[(1,0,1)]),(1,[(1,0,1)]),(0,[(1,0,2),(1,0,3),(1,2,3)]),(0,[(1,1,2),(1,1,3),(1,2,3)]),(3,[])]) (
  TL [(1,[(1,1,2)]),(14,[(1,0,1),(1,4,3)]),(12,[(1,0,1),(1,4,3)]),(1,[(1,0,1),(1,4,3)]),(0,[(1,1,2),(1,4,3)]),(1,[(1,0,1),(1,4,2),(3,3,5)]),(14,[]),(12,[(1,0,2)])])) (
  TL [(8,[(1,0,1),(2,4,3)]),(14,[(1,0,1),(1,1,2)]),(12,[(1,1,2),(1,0,2)]),(14,[(1,1,2),(1,0,2)]),(0,[(1,0,3)]),(1,[(1,0,3)]),(1,[(1,1,2),(1,1,3),(1,2,3)]),(0,[(1,2,3),(1,1,2)])])) (TN (
  TL [(11,[]),(0,[(1,0,2),(1,1,2)]),(0,[(1,0,2),(1,0,3)]),(0,[(1,1,2),(1,1,3)]),(12,[]),(1,[(1,2,3)]),(8,[]),(13,[])]) (
  TL [(8,[(1,0,1)]),(1,[(1,1,2),(2,4,0)]),(0,[(1,1,2),(2,4,0)]),(0,[(1,0,1),(1,4,2),(2,5,3)]),(0,[(1,0,1),(2,4,3)]),(1,[(1,0,1),(1,1,2)]),(12,[(1,0,1),(1,4,2),(2,5,3)]),(1,[(1,0,1),(1,4,2)])]))) (TN (TN (TN (
  TL [(4,[]),(5,[]),(6,[]),(7,[]),(8,[(1,1,2),(1,1,3),(1,2,3)]),(9,[]),(10,[]),(0,[(1,0,3),(1,0,1)])]) (
  TL [(14,[(1,0,2)])])) (
  TL [(8,[(1,2,3)]),(0,[(1,1,3),(1,2,3)]),(12,[(1,0,3),(1,1,3)]),(0,[(1,0,1),(1,0,2)]),(0,[(1,0,1),(1,4,2)]),(12,[(1,0,1),(1,4,2)]),(14,[(1,0,1),(1,4,2)]),(8,[(1,0,1),(1,4,3)])])) (TN (
  TL [(0,[(1,0,3),(1,1,3)]),(1,[(1,0,1),(1,1,3)]),(0,[(1,0,3),(1,2,3)]),(1,[(1,0,2),(1,2,3)]),(0,[(1,0,1),(1,4,3)]),(1,[(1,0,3),(1,1,3)]),(8,[(1,0,3),(1,1,3)]),(8,[(1,2,0),(1,4,1),(3,3,5)])]) (
  TL [(0,[(1,0,2),(2,4,1)]),(8,[(1,0,1),(1,4,2)]),(1,[(1,0,1),(2,4,3)]),(0,[(1,0,2),(1,4,3)]),(12,[(1,0,1),(2,4,3)]),(14,[(1,0,1)]),(12,[(1,0,1)]),(0,[(1,1,2)])])))
noncomputable def s15_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s15_cT.get (0,[]) i
noncomputable def s15_cutAt (i : Nat) : CutV := mkCutF true s15_zAt (s15_cAt i)
noncomputable def s15_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s15_permAt : Nat → List Nat
  | 0 => []
  | 1 => [3]
  | 2 => [2]
  | 3 => [3,2]
  | 4 => [2,3]
  | 5 => [2,3,2]
  | 6 => [1]
  | 7 => [1,3]
  | 8 => [2,1]
  | 9 => [3,2,1]
  | 10 => [2,3,1]
  | 11 => [2,3,2,1]
  | 12 => [1,2]
  | 13 => [1,3,2]
  | 14 => [1,2,1]
  | 15 => [1,3,2,1]
  | 16 => [2,3,1,2]
  | 17 => [2,3,1,2,1]
  | 18 => [1,2,3]
  | 19 => [1,2,3,2]
  | 20 => [1,2,3,1]
  | 21 => [1,2,3,2,1]
  | 22 => [1,2,3,1,2]
  | 23 => [1,2,3,1,2,1]
  | 24 => [0]
  | 25 => [0,3]
  | 26 => [0,2]
  | 27 => [0,3,2]
  | 28 => [0,2,3]
  | 29 => [0,2,3,2]
  | 30 => [1,0]
  | 31 => [1,3,0]
  | 32 => [2,1,0]
  | 33 => [3,2,1,0]
  | 34 => [2,3,1,0]
  | 35 => [2,3,2,1,0]
  | 36 => [1,2,0]
  | 37 => [1,3,0,2]
  | 38 => [1,2,1,0]
  | 39 => [1,3,2,1,0]
  | 40 => [2,3,1,2,0]
  | 41 => [2,3,1,2,1,0]
  | 42 => [1,2,3,0]
  | 43 => [1,2,3,0,2]
  | 44 => [1,2,3,1,0]
  | 45 => [1,2,3,2,1,0]
  | 46 => [1,2,3,1,2,0]
  | 47 => [0,1]
  | 48 => [0,1,3]
  | 49 => [0,2,1]
  | 50 => [0,3,2,1]
  | 51 => [0,2,3,1]
  | 52 => [0,2,3,2,1]
  | 53 => [0,1,0]
  | 54 => [0,1,3,0]
  | 55 => [0,2,1,0]
  | 56 => [0,3,2,1,0]
  | 57 => [0,2,3,1,0]
  | 58 => [0,2,3,2,1,0]
  | 59 => [1,2,0,1]
  | 60 => [1,3,0,2,1]
  | _ => []
noncomputable def s15_t : FTabs := ⟨73, s15_cutAt, [(3,8),(5,32),(9,512),(6,64),(17,131072),(12,4096),(10,1024),(18,262144),(20,1048576),(24,16777216),(19,524288),(7,128),(21,2097152),(13,8192),(11,2048),(22,4194304),(14,16384),(25,33554432)], 0, s15_kwAt, 61, s15_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s15_W : FTabsP true s15_R s15_T s15_t :=
  ⟨cutsGoodF s15_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s15_T (s15_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s15_T (s15_permAt j)) 61 0 = true) i (Nat.zero_le i) hi⟩
def s15_st2 (_ : Nat) : List Nat := []
theorem s15_I2 : LevelNF true s15_T 2 0 s15_st2 := by intro j hj; omega
noncomputable def s15_stT3 : BTree (Nat × Nat) := 
  TL [(0xe00d00600c,0),(0x1101000f00c,0),(0x5014013012,0)]
noncomputable def s15_st3 (i : Nat) : List Nat := getW swAt (s15_stT3.get (0,0) i)
noncomputable def s15_hT3 : BTree (List Nat) := 
  TL [[8],[12],[]]
noncomputable def s15_h3 (i : Nat) : List Nat := s15_hT3.get [] i
noncomputable def s15_chk3 (j : Nat) : Bool := stOKF true s15_T s15_t 2 0 s15_st2 (s15_st3 j) (s15_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s15_C3 : sp s15_chk3 3 0 := span_ok (by decide +kernel)
theorem s15_I3 : LevelNF true s15_T 3 3 s15_st3 := levelStepF s15_B s15_W s15_I2 s15_C3
noncomputable def s15_stT4 : BTree (Nat × Nat) := TN (TN (
  TL [(0xe01500600c001,0),(0x16015006002001,0),(0xe00d006002001,0),(0x19018008002017,0),(0x1900600500101a,0),(0x1900600501b001,0),(0x19018008003012,0),(0x1900a00401c012,0)]) (
  TL [(0x19006005014012,0),(0x5003001013012,0),(0x2300300200101a,0),(0x2401f005003001,0),(0x1900a002001025,0),(0xa003027001026,0),(0xa029002001028,0),(0xa00300200102a,0)])) (TN (
  TL [(0x1d015005004001,0),(0x1101f00800301e,0),(0x1101f00300c020,0),(0x1101500501400c,0),(0x1100d005004001,0),(0x1101000600c001,0),(0x11021006002001,0),(0x11015022002001,0)]) (
  TL [(0x1101502b002001,0)]))
noncomputable def s15_st4 (i : Nat) : List Nat := getW swAt (s15_stT4.get (0,0) i)
noncomputable def s15_hT4 : BTree (List Nat) := TN (TN (
  TL [[0,0x271280809c5201],[8],[8,10242560],[],[],[],[],[]]) (
  TL [[3,10492681],[0,10492423],[],[2],[],[],[],[]])) (TN (
  TL [[24,10467840],[3,10501126],[12,10513415],[],[15,10463745],[0,0x271680c09c6a01],[9],[10]]) (
  TL [[8]]))
noncomputable def s15_h4 (i : Nat) : List Nat := s15_hT4.get [] i
noncomputable def s15_chk4 (j : Nat) : Bool := stOKF true s15_T s15_t 3 3 s15_st3 (s15_st4 j) (s15_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s15_C4 : sp s15_chk4 25 0 := span_ok (by decide +kernel)
theorem s15_I4 : LevelNF true s15_T 4 25 s15_st4 := levelStepF s15_B s15_W s15_I3 s15_C4
noncomputable def s15_stT5 : BTree (Nat × Nat) := TN (TN (TN (
  TL [(0x1500600c002001,17),(0x1500f006002001,17),(0x1d015006002001,0),(0x1f02c00a00301e,0),(0x1900500300c020,0),(0x19005008003012,0),(0x19006008002017,0),(0x11015005004001,0)]) (
  TL [(0xa00300200101a,48),(0x300c00200102a,10),(0x1d01f005003001,0),(0xa00900200102e,25),(0xa00300200101a,33),(0x900300200102a,10),(0x3200a00200102e,25),(0x1900a014002001,49)])) (TN (
  TL [(0x600a00c002017,25),(0xd015006002001,17),(0xa01400200101a,21),(0x1500a014002001,14),(0x602f00200102e,25),(0x3000a003002001,45),(0x1800a003001012,25),(0x2c00a003002001,49)]) (
  TL [(0x600a00200101a,25),(0x19006014002001,14),(0xa003002001037,25),(0x600a038002001,25),(0xa003039002001,25),(0xa00300200103a,25),(0x3b00a003002001,21),(0x3002001013012,10)]))) (TN (TN (
  TL [(0x15005014002001,17),(0x1500f008002001,17),(0x1100d006002001,0),(0xd006014002001,17),(0x10008003002001,17),(0x6005003001012,25),(0x1f008003002001,45),(0x500a014003012,25)]) (
  TL [(0x1900a003002033,49),(0x1900a003002001,52),(0xa00300200102a,50),(0xa00300200102a,25),(0xa00300200102a,0),(0xa00900200101a,21),(0xa003002035001,25),(0xa003002001036,25)])) (TN (
  TL [(0x6003002001028,25),(0x600a00201b001,25),(0xa00300201c012,25),(0x1f006014002001,17),(0x1f00a014002001,45),(0x1102c003002020,0),(0x1f02f005003001,17),(0x3002f003002001,17)]) (
  TL [(0xa00300200103c,25)])))
noncomputable def s15_st5 (i : Nat) : List Nat := getW swAt (s15_stT5.get (0,0) i)
noncomputable def s15_hT5 : BTree (List Nat) := TN (TN (TN (
  TL [[0x100b00a009007008,12,0x274680c09d2202,0x271881809d0a04,0x271282009c5a07,0x279082809e4a09,10367499],[0xc00a007009008],[0xc00e00b008007,0x280c61009d09c0,0x280a6140a35384,0x278c6180a35b85,10787718],[0x1000a003,0x2a2661c0a6e1c1,0x29f66200a9cb87,11176840],[0xf01200300c,0x2a3e7180a719c3,0x2a0e7240a9b2c6,11186889],[0x1300b003,0x2a1e6100a6c1c0,0x29ee6140a9b384,11170693],[0x1400900b008,0x2a2a6100a691c0,0x29fa6140aa0384,11191173],[0xa00f00b018,0x2bbae000ac0980,0x2bbee040abf181,0x2bd4e080ab9982,0x2c48e0c0ab8983]]) (
  TL [[1],[52],[0xc00e00b002006,0x282061009d39c0,0x281e6140a95384,0x27986180a95b85,10775430],[1],[225281],[],[1,12499214],[1,0x27f08080c1c200,10467843]])) (TN (
  TL [[0,0x2a0681c0bafa06,11053577],[0xe00900700a008],[32792],[8,0x2b128080acba00,0x282e8140b88204,10494473],[0x800c00f],[3,0x28648080a1a201,0x28128180a05a05],[0,0x29ee8180a7ca05],[1,0x27ee8040a00a00,10463746]]) (
  TL [[225289,0x28fa8240a4aa06],[8,0x2b1480c0acc200,0x28308140b88a04,10492426],[32],[12297,0x2e568180cb9a02],[32],[],[12296,0x2e588140cba201],[32,0x2f5c82c0bd820a,0x2f2c8340bcc20c]]))) (TN (TN (
  TL [[0,0x2d2a8080b14200,0x2b028140b69a04,0x279282409caa07],[0x800b00c009],[0x800e00a009007,0x281061009d19c0,0x27906140a36384,0x28066180a48385,10711942],[0x900a008],[12,0x2b168040acaa00,0x282a8180b87203,10500617],[3,0x2eb28140b95a01,0x2f2cc380a87a07],[0,0x27768040ac7a00,0x27228140a19203,10506758],[0,0x29f281c0baca06,11041289]]) (
  TL [[52,0x31690200c3e404,0x31ef0340c7d40b],[32,0x322d0200c3e404,0x320b0340c8440b],[10],[],[],[0xa008018],[32],[55]])) (TN (
  TL [[131080,0x28fe8240a4ba06],[9,0x29748240ba7202],[0,11117065],[0,0x2d2880c0b14a00,0x2b048140b6a204,0x279082809cb206],[0,0x27768080ac8a00,0x281a8140a1a203,10254854],[0x2800a00c,0x2a326140a6b1c0,0x2a026180aa2385,11199366],[0xb00f00600c003],[0xc006003]]) (
  TL [[70]])))
noncomputable def s15_h5 (i : Nat) : List Nat := s15_hT5.get [] i
noncomputable def s15_chk5 (j : Nat) : Bool := stOKF true s15_T s15_t 4 25 s15_st4 (s15_st5 j) (s15_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s15_C5_0 : sp s15_chk5 32 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s15_C5_1 : sp s15_chk5 25 32 := span_ok (by decide +kernel)
private theorem s15_C5 : sp s15_chk5 57 0 := (range_split s15_C5_0 s15_C5_1)
theorem s15_I5 : LevelNF true s15_T 5 57 s15_st5 := levelStepF s15_B s15_W s15_I4 s15_C5
noncomputable def s15_stT6 : BTree (Nat × Nat) := TN (TN (
  TL [(0x1101f005003001,0),(0x1f00a014002001,21),(0x1f008003002001,17),(0x2c00a003002001,53279),(0x2c00a003002001,16),(0xa004003001012,25),(0xa014003002001,69663),(0x11015006002001,0)]) (
  TL [(0x3200a003002001,25),(0x900300200101a,102410),(0xa00300200101a,25),(0xa014003002001,57369),(0xa00300201b001,25),(0xa003002001012,102406),(0xa00900c002001,102406),(0x600a00c002001,86041)])) (TN (
  TL [(0xa00300c002001,69653),(0xa004014002001,102415),(0xa009003002001,102447),(0xa00300c002001,86064),(0xa00300c002001,102450),(0x300c00200101a,102410),(0x1800a014002001,25),(0xa009003002001,102450)]) (
  TL [(0x2f00300c002001,102406),(0x600300c002001,69657),(0xa00300200103d,69657),(0xa00300200103e,127001),(0xa00300c002001,184345)]))
noncomputable def s15_st6 (i : Nat) : List Nat := getW swAt (s15_stT6.get (0,0) i)
noncomputable def s15_hT6 : BTree (List Nat) := TN (TN (
  TL [[0x101100f00b00d006,0x15002016,0x279850409c7940,0x28e2e040a08181,0x281e60809e6942,0x27b050c0a39382,0x296ce0c0a04983,0x285061009f2144,0x27ca5140a76b84,0x29dce140a13985,0x284261809f8146,11074438],[0x1100801a01900a,0x2b547080aaa200,0x2c3880c0af09c3,0x28268140b1e1c5,0x2d027240abf9c6,0x2cce6300b54ac9,0x2dc26340b6a38c,12239757],[0x1100c01c01b00b,0x2b4e7040aa9200,0x2c3480c0aef1c3,0x2c747180abe9c5,0x2cfc6240a08206,0x2cca6280b56389,0x2dbe62c0b6b38a,12323723],[0xa00300e008,0x2c708180be8a00,12530698],[0x100100a01f01e01d,98321,0x28688040a1f200,0x30faf100c239c2,0x2dd27240b799c6,0x31a0e300c4918c,0x32e2e340c8218d],[0x100a008002021003,139280,0x29788140ccf1c3,0x2d487280b8f1c7,0x33a6b300c639cc],[0x101100f01b00b003,9,0x2b4e80c0d19a00,0x34d48140d38204,0x2d2281c0ac2a06,0x2ae483009c7a08,0x2dc28380b73a0d,0x32488400b3f20f,13165073],[0x100b00a009027007,0x17015029,0x278c50409c4940,0x28f6e040a03181,0x280a60809e3942,0x279450c0a3e382,0x3556e0c0a01983,0x283c61009ef144,0x27be5140a90b84,0x2a44e140a0e985,0x283661809f1146,11086726]]) (
  TL [[0x103903803302e02d,41018,0x3a187100e633c3,0x32627200e17bc7,0x324e72c0e10bca,0x324a7340e0f3cc,0x3a9c7380e9908e,0x3b90b380ec5a8e,15739662],[0x2f00a018008003,0x3c908380f38a0a,0x383a84c0f21211],[0x100102103b035008,0x101d009003002018,225327,0x3d78b0c0f4f9c3,0x3e5071c0e0e984,0x3df27300f7f9ca],[0xf00103c00b008,0x308c80c0fb8a00,0x3a128140c22a04,0x313881c0b3da06,0x2cce8340b3420c,0x312283c0c8420e,0x3a9c8440c48210,16593937],[0x100202f035008018,0x2101d001009003,0x3fea71c0fef9c3,0x33087281015ac7,13365708],[0xe021008009003,0x40d080c1035a02,0x2d7881c1014204,0x31be8240b5d208,0x2d448300b5220b,0x4148c500c63a0d],[0x102e018036003008,12,0x2c668200b2e203,14121484],[0xe01400c00a009,0x34d280c0ad1a02,0x34d08140ad1204,0x2de08200abd207,0x2dde8280abca09,0x324e8300b4320b,0x324c8380b42a0d,10242576]])) (TN (
  TL [[0x100b00a02a008009,12,0x2b4280c0ad2202,0x34c88140d33204,0x2af08200abda07,0x2dd68280b76a09,0x2d088300b43a0b,0x32448380c9220d,10242575],[0xc009003008,0x2c6e8200d6ea00,12532745],[0x902d00c02c008,0x365b0340d77a0c,14242575],[0x103000e011019003,32778,0x2c6081c0b2ca02,14119435],[0xe00903303202d,14365460],[0x1003002018001008,192565,0x2fb28380c0120a,14240273],[0x100102300903602d,98319,0x286a8080de5a00,0x30947100c3f3c3,0x312a72c0b7b1c8,0x2dd07340c66acb,0x32e4b380c841ce],[0x2f00902e,0x36770240e07c04,0x383cc3c0d96c0d,14865172]]) (
  TL [[0x103a00c00f012003,32777,0x2c6281c0b2d202,14121483],[0x100b00a028008009,14,0x34ce80c0ad2a02,0x34ca8140ad0204,0x2ddc8200abe207,0x2dd88280abba09,0x324a8300b4420b,0x32468380b41a0d,10242576],[0x3d03c043042],[0x3b01d04402f],[0x100a002001045009,3,0x308080c0c21a02,0x3a068140c1fa04,0x2ce48200b3aa07,0x322c8280b38a09,0x31168300c4720b,0x3a9c8380c4520d,17325070]]))
noncomputable def s15_h6 (i : Nat) : List Nat := s15_hT6.get [] i
noncomputable def s15_chk6 (j : Nat) : Bool := stOKF true s15_T s15_t 5 57 s15_st5 (s15_st6 j) (s15_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s15_C6 : sp s15_chk6 29 0 := span_ok (by decide +kernel)
theorem s15_I6 : LevelNF true s15_T 6 29 s15_st6 := levelStepF s15_B s15_W s15_I5 s15_C6
noncomputable def s15_stT7 : BTree (Nat × Nat) := 
  TL [(0xa004014002001,25),(0x2c00a003002001,31),(0x900300c002001,102410),(0xa009003002001,25),(0xa003002001012,25),(0xa00300c002001,102406)]
noncomputable def s15_st7 (i : Nat) : List Nat := getW swAt (s15_stT7.get (0,0) i)
noncomputable def s15_hT7 : BTree (List Nat) := 
  TL [[0x1018008005004003,0x17024023,0x27fe70c09d8a00,0x283271c0a001c4,0x28885280a0d1c8,0x2982b280a4c9ca,0x293472c0a2294b,0x28b85300a602cb,0x29d4b300a409cc,0x29047340a2e94d,0x2a3e5380a74acd],[0x102601100e025003,0x100202b01f,0x27f67040ab7a00,0x282a71409fe9c2,0x2b585240a0b9c6,0x292a6280a2014a,0x28b052c0a62b8a,0x29dce2c0a3e98b,0x292e6300a2114c,0x28b45340a61b8c,0x29d8e340a3f98d],[0x1005031004008003,0xe00c02f02e018,0x2bc07140aef9c4,0x28aa7280a2a1c9,0x2bd87380af59cd,0x2c5a7440b161d0,0x2d46b480b329d2,0x2d44b4c0b331d3],[0x1031008005004003,0x1802f02e,0x2e2e7100b8b1c3,0x29547200a549c7,0x294072c0a4f9ca,0x2eb27300b8e14c,0x2fa8b300bcba4c,0x2eb47340b8e94d,0x2fa6b340bcb24d,12697934],[0x100900803e00e003,0x3d021025,0x30da70c0c359c2,0x29a871c0a691c6,0x29787280a5d1c9,12865868],[0x104103f031040008,0x100200100c00900f,0xe00a003,0x27ec80c09fca02,0x2e1c8100c811c4,0x282681c0c9f9c5,0x32f87240a08208,0x33727280a47a09,0x293e82c0b1618b,0x29388300b1498c,0x2d407340b3298d,0x337cb340baca0d,0x34e07380d1138d,0x2aea7440c452ce,0x346a7500ab91d3,12987092]]
noncomputable def s15_h7 (i : Nat) : List Nat := s15_hT7.get [] i
noncomputable def s15_chk7 (j : Nat) : Bool := stOKF true s15_T s15_t 6 29 s15_st6 (s15_st7 j) (s15_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s15_C7 : sp s15_chk7 6 0 := span_ok (by decide +kernel)
theorem s15_I7 : LevelNF true s15_T 7 6 s15_st7 := levelStepF s15_B s15_W s15_I6 s15_C7
noncomputable def s15_stT8 : BTree (Nat × Nat) := 
  TL [(0xa00300c002001,25),(0xa014003002001,25)]
noncomputable def s15_st8 (i : Nat) : List Nat := getW swAt (s15_stT8.get (0,0) i)
noncomputable def s15_hT8 : BTree (List Nat) := 
  TL [[0x103f031003002001,0x1501703e,0x277470c09dc1c2,0x27b071809dd9c4,0x27b672009ed1c7,0x28807240a01949,0x280a5280a40ac9,0x28fcb280a211ca,0x288672c0a0314b,0x29745300a3eacb,0x297c5380a5d94d],[0x1048005008017001,0x3e015049,0x278870c09dc1c0,0x279461409e29c4,0x28806180a04946,0x298051c0a47b86,0x27a07280a60948,0x281e53009e89cb,0x2908b300a261cc,0x289a7340a0814d,0x29985380a41acd]]
noncomputable def s15_h8 (i : Nat) : List Nat := s15_hT8.get [] i
noncomputable def s15_chk8 (j : Nat) : Bool := stOKF true s15_T s15_t 7 6 s15_st7 (s15_st8 j) (s15_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s15_C8 : sp s15_chk8 2 0 := span_ok (by decide +kernel)
theorem s15_I8 : LevelNF true s15_T 8 2 s15_st8 := levelStepF s15_B s15_W s15_I7 s15_C8
noncomputable def s15_stT9 : BTree (Nat × Nat) := 
  TL [(0x1900a003002001,0)]
noncomputable def s15_st9 (i : Nat) : List Nat := getW swAt (s15_stT9.get (0,0) i)
noncomputable def s15_hT9 : BTree (List Nat) := 
  TL [[0x47015017002001,0x271e50409c4940,0x272450c09c8942,0x277451409dc144,0x278851c09dd946,0x27dc52409e2948]]
noncomputable def s15_h9 (i : Nat) : List Nat := s15_hT9.get [] i
noncomputable def s15_chk9 (j : Nat) : Bool := stOKF true s15_T s15_t 8 2 s15_st8 (s15_st9 j) (s15_h9 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s15_C9 : sp s15_chk9 1 0 := span_ok (by decide +kernel)
theorem s15_I9 : LevelNF true s15_T 9 1 s15_st9 := levelStepF s15_B s15_W s15_I8 s15_C9
theorem s15_L : LowN true s15_R s15_T 10 := lowSearchF s15_B s15_I9 (by omega) (by decide +kernel)

def s23_T : Nat := 0xeee8eee8eee8eee8
def s23_R : List Nat := [0, 1, 2, 3]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
theorem s23_S0 : SliceN true s23_R s23_T (0xf0f0f0f0f0f0f0f,4,[0, 1, 3]) := mkSlice (w:=0) s23_B s11_B s11_L (by decide +kernel)
def s23_zAt : Nat → SliceD
  | 0 => (0xf0f0f0f0f0f0f0f,4,[0,1,3])
  | _ => (0,0,[])
theorem s23_Y : ∀ i < 1, SliceN true s23_R s23_T (s23_zAt i) := by
  intro i hi; interval_cases i
  · exact s23_S0
noncomputable def s23_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s23_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s23_cT.get (0,[]) i
noncomputable def s23_cutAt (i : Nat) : CutV := mkCutF true s23_zAt (s23_cAt i)
noncomputable def s23_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s23_permAt (_ : Nat) : List Nat := []
noncomputable def s23_t : FTabs := ⟨1, s23_cutAt, [(3,8),(5,32),(9,512),(6,64),(10,1024)], 0, s23_kwAt, 0, s23_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s23_W : FTabsP true s23_R s23_T s23_t :=
  ⟨cutsGoodF s23_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s23_T (s23_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s23_T (s23_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s23_st3 (_ : Nat) : List Nat := []
theorem s23_I3 : LevelNF true s23_T 3 0 s23_st3 := by intro j hj; omega
noncomputable def s23_stT4 : BTree (Nat × Nat) := 
  TL [(0xa003002001,0)]
noncomputable def s23_st4 (i : Nat) : List Nat := getW swAt (s23_stT4.get (0,0) i)
noncomputable def s23_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s23_h4 (i : Nat) : List Nat := s23_hT4.get [] i
noncomputable def s23_chk4 (j : Nat) : Bool := stOKF true s23_T s23_t 3 0 s23_st3 (s23_st4 j) (s23_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s23_C4 : sp s23_chk4 1 0 := span_ok (by decide +kernel)
theorem s23_I4 : LevelNF true s23_T 4 1 s23_st4 := levelStepF s23_B s23_W s23_I3 s23_C4
theorem s23_L : LowN true s23_R s23_T 5 := lowSearchF s23_B s23_I4 (by omega) (by decide +kernel)

def s19_T : Nat := 0xa880a880a880a880
def s19_R : List Nat := [0, 1, 2, 3]
def s19_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
theorem s19_S0 : SliceN true s19_R s19_T (0xaaaaaaaaaaaaaaaa,4,[1, 2, 3]) := mkSlice (w:=1) s19_B s11_B s11_L (by decide +kernel)
def s19_zAt : Nat → SliceD
  | 0 => (0xaaaaaaaaaaaaaaaa,4,[1,2,3])
  | _ => (0,0,[])
theorem s19_Y : ∀ i < 1, SliceN true s19_R s19_T (s19_zAt i) := by
  intro i hi; interval_cases i
  · exact s19_S0
noncomputable def s19_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s19_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s19_cT.get (0,[]) i
noncomputable def s19_cutAt (i : Nat) : CutV := mkCutF true s19_zAt (s19_cAt i)
noncomputable def s19_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s19_permAt (_ : Nat) : List Nat := []
noncomputable def s19_t : FTabs := ⟨1, s19_cutAt, [(7,128),(11,2048),(13,8192)], 0, s19_kwAt, 0, s19_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s19_W : FTabsP true s19_R s19_T s19_t :=
  ⟨cutsGoodF s19_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s19_T (s19_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s19_T (s19_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s19_st3 (_ : Nat) : List Nat := []
theorem s19_I3 : LevelNF true s19_T 3 0 s19_st3 := by intro j hj; omega
noncomputable def s19_stT4 : BTree (Nat × Nat) := 
  TL [(0xa003002001,0)]
noncomputable def s19_st4 (i : Nat) : List Nat := getW swAt (s19_stT4.get (0,0) i)
noncomputable def s19_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s19_h4 (i : Nat) : List Nat := s19_hT4.get [] i
noncomputable def s19_chk4 (j : Nat) : Bool := stOKF true s19_T s19_t 3 0 s19_st3 (s19_st4 j) (s19_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s19_C4 : sp s19_chk4 1 0 := span_ok (by decide +kernel)
theorem s19_I4 : LevelNF true s19_T 4 1 s19_st4 := levelStepF s19_B s19_W s19_I3 s19_C4
theorem s19_L : LowN true s19_R s19_T 5 := lowSearchF s19_B s19_I4 (by omega) (by decide +kernel)

def s10_T : Nat := 0xeae8eae8eae8eae8
def s10_R : List Nat := [0, 1, 2, 3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
theorem s10_S0 : SliceN true s10_R s10_T (0xff00ff00ff00ff,4,[0, 1, 2]) := mkSlice (w:=0) s10_B s11_B s11_L (by decide +kernel)
def s10_zAt : Nat → SliceD
  | 0 => (0xff00ff00ff00ff,4,[0,1,2])
  | _ => (0,0,[])
theorem s10_Y : ∀ i < 1, SliceN true s10_R s10_T (s10_zAt i) := by
  intro i hi; interval_cases i
  · exact s10_S0
noncomputable def s10_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s10_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s10_cT.get (0,[]) i
noncomputable def s10_cutAt (i : Nat) : CutV := mkCutF true s10_zAt (s10_cAt i)
noncomputable def s10_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s10_permAt (_ : Nat) : List Nat := []
noncomputable def s10_t : FTabs := ⟨1, s10_cutAt, [(3,8),(5,32),(6,64),(9,512),(14,16384)], 0, s10_kwAt, 0, s10_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s10_W : FTabsP true s10_R s10_T s10_t :=
  ⟨cutsGoodF s10_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s10_T (s10_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s10_T (s10_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s10_st3 (_ : Nat) : List Nat := []
theorem s10_I3 : LevelNF true s10_T 3 0 s10_st3 := by intro j hj; omega
noncomputable def s10_stT4 : BTree (Nat × Nat) := 
  TL [(0xa003002001,0)]
noncomputable def s10_st4 (i : Nat) : List Nat := getW swAt (s10_stT4.get (0,0) i)
noncomputable def s10_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s10_h4 (i : Nat) : List Nat := s10_hT4.get [] i
noncomputable def s10_chk4 (j : Nat) : Bool := stOKF true s10_T s10_t 3 0 s10_st3 (s10_st4 j) (s10_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s10_C4 : sp s10_chk4 1 0 := span_ok (by decide +kernel)
theorem s10_I4 : LevelNF true s10_T 4 1 s10_st4 := levelStepF s10_B s10_W s10_I3 s10_C4
theorem s10_L : LowN true s10_R s10_T 5 := lowSearchF s10_B s10_I4 (by omega) (by decide +kernel)

def s20_T : Nat := 0xe880e880e880e880
def s20_R : List Nat := [0, 1, 2, 3]
def s20_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
theorem s20_S0 : SliceN true s20_R s20_T (0xcccccccccccccccc,4,[0, 2, 3]) := mkSlice (w:=2) s20_B s11_B s11_L (by decide +kernel)
theorem s20_S1 : SliceN true s20_R s20_T (0xaaaaaaaaaaaaaaaa,4,[1, 2, 3]) := mkSlice (w:=1) s20_B s11_B s11_L (by decide +kernel)
theorem s20_S2 : SliceN true s20_R s20_T (0xff00ff00ff00ff00,4,[0, 1, 2]) := mkSlice (w:=8) s20_B s11_B s11_L (by decide +kernel)
theorem s20_S3 : SliceN true s20_R s20_T (0xf0f0f0f0f0f0f0f0,4,[0, 1, 3]) := mkSlice (w:=4) s20_B s11_B s11_L (by decide +kernel)
def s20_zAt : Nat → SliceD
  | 0 => (0xcccccccccccccccc,4,[0,2,3])
  | 1 => (0xaaaaaaaaaaaaaaaa,4,[1,2,3])
  | 2 => (0xff00ff00ff00ff00,4,[0,1,2])
  | 3 => (0xf0f0f0f0f0f0f0f0,4,[0,1,3])
  | _ => (0,0,[])
theorem s20_Y : ∀ i < 4, SliceN true s20_R s20_T (s20_zAt i) := by
  intro i hi; interval_cases i
  · exact s20_S0
  · exact s20_S1
  · exact s20_S2
  · exact s20_S3
noncomputable def s20_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[]),(1,[]),(2,[]),(3,[])]
noncomputable def s20_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s20_cT.get (0,[]) i
noncomputable def s20_cutAt (i : Nat) : CutV := mkCutF true s20_zAt (s20_cAt i)
noncomputable def s20_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s20_permAt : Nat → List Nat
  | 0 => []
  | 1 => [2]
  | 2 => [1]
  | 3 => [2,1]
  | 4 => [0]
  | 5 => [0,2]
  | 6 => [2,1,0]
  | 7 => [0,1]
  | 8 => [0,2,1]
  | 9 => [1,2,0,1]
  | 10 => [1,2,0,1,0]
  | _ => []
noncomputable def s20_t : FTabs := ⟨4, s20_cutAt, [(7,128),(11,2048),(13,8192),(14,16384)], 0, s20_kwAt, 11, s20_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s20_W : FTabsP true s20_R s20_T s20_t :=
  ⟨cutsGoodF s20_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s20_T (s20_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s20_T (s20_permAt j)) 11 0 = true) i (Nat.zero_le i) hi⟩
def s20_st2 (_ : Nat) : List Nat := []
theorem s20_I2 : LevelNF true s20_T 2 0 s20_st2 := by intro j hj; omega
noncomputable def s20_stT3 : BTree (Nat × Nat) := 
  TL [(0xa00300203f,0),(0xa042041040,0)]
noncomputable def s20_st3 (i : Nat) : List Nat := getW swAt (s20_stT3.get (0,0) i)
noncomputable def s20_hT3 : BTree (List Nat) := 
  TL [[],[8193]]
noncomputable def s20_h3 (i : Nat) : List Nat := s20_hT3.get [] i
noncomputable def s20_chk3 (j : Nat) : Bool := stOKF true s20_T s20_t 2 0 s20_st2 (s20_st3 j) (s20_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s20_C3 : sp s20_chk3 2 0 := span_ok (by decide +kernel)
theorem s20_I3 : LevelNF true s20_T 3 2 s20_st3 := levelStepF s20_B s20_W s20_I2 s20_C3
noncomputable def s20_stT4 : BTree (Nat × Nat) := 
  TL [(0xa003002001043,0),(0xa003002001044,0),(0xa003002041040,0)]
noncomputable def s20_st4 (i : Nat) : List Nat := getW swAt (s20_stT4.get (0,0) i)
noncomputable def s20_hT4 : BTree (List Nat) := 
  TL [[3,10255363],[],[16385,10264839]]
noncomputable def s20_h4 (i : Nat) : List Nat := s20_hT4.get [] i
noncomputable def s20_chk4 (j : Nat) : Bool := stOKF true s20_T s20_t 3 2 s20_st3 (s20_st4 j) (s20_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s20_C4 : sp s20_chk4 3 0 := span_ok (by decide +kernel)
theorem s20_I4 : LevelNF true s20_T 4 3 s20_st4 := levelStepF s20_B s20_W s20_I3 s20_C4
noncomputable def s20_stT5 : BTree (Nat × Nat) := 
  TL [(0xa003002001040,0)]
noncomputable def s20_st5 (i : Nat) : List Nat := getW swAt (s20_stT5.get (0,0) i)
noncomputable def s20_hT5 : BTree (List Nat) := 
  TL [[0x3004002001,0x273af0809c48c2,0x273cf0c09c50c3,0x274031809cf8c5,0x274832009d18c7]]
noncomputable def s20_h5 (i : Nat) : List Nat := s20_hT5.get [] i
noncomputable def s20_chk5 (j : Nat) : Bool := stOKF true s20_T s20_t 4 3 s20_st4 (s20_st5 j) (s20_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s20_C5 : sp s20_chk5 1 0 := span_ok (by decide +kernel)
theorem s20_I5 : LevelNF true s20_T 5 1 s20_st5 := levelStepF s20_B s20_W s20_I4 s20_C5
noncomputable def s20_stT6 : BTree (Nat × Nat) := 
  TL [(0xa003002001,0)]
noncomputable def s20_st6 (i : Nat) : List Nat := getW swAt (s20_stT6.get (0,0) i)
noncomputable def s20_hT6 : BTree (List Nat) := 
  TL [[0x3004002001,0x271610409c4840,0x272010c09c6042,0x272411409c8844]]
noncomputable def s20_h6 (i : Nat) : List Nat := s20_hT6.get [] i
noncomputable def s20_chk6 (j : Nat) : Bool := stOKF true s20_T s20_t 5 1 s20_st5 (s20_st6 j) (s20_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s20_C6 : sp s20_chk6 1 0 := span_ok (by decide +kernel)
theorem s20_I6 : LevelNF true s20_T 6 1 s20_st6 := levelStepF s20_B s20_W s20_I5 s20_C6
theorem s20_L : LowN true s20_R s20_T 7 := lowSearchF s20_B s20_I6 (by omega) (by decide +kernel)

def s25_T : Nat := 0xeae8e880eae8e880
def s25_R : List Nat := [0, 1, 2, 3, 4]
def s25_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
theorem s25_S0 : SliceN true s25_R s25_T (0xaaaaaaaaaaaaaaaa,7,[1, 2, 3, 4]) := mkSlice (w:=1) s25_B s16_B s16_L (by decide +kernel)
theorem s25_S1 : SliceN true s25_R s25_T (0xf0f0f0f0f0f0f0f0,5,[0, 1, 3, 4]) := mkSlice (w:=4) s25_B s23_B s23_L (by decide +kernel)
theorem s25_S2 : SliceN true s25_R s25_T (0xf0f0f0f0f0f0f0f,5,[0, 1, 3, 4]) := mkSlice (w:=0) s25_B s19_B s19_L (by decide +kernel)
theorem s25_S3 : SliceN true s25_R s25_T (0xf000f000f000f0,4,[0, 1, 4]) := mkSlice (w:=4) s25_B s11_B s11_L (by decide +kernel)
theorem s25_S4 : SliceN true s25_R s25_T (0xf0f00000f0f0,4,[0, 1, 3]) := mkSlice (w:=4) s25_B s11_B s11_L (by decide +kernel)
theorem s25_S5 : SliceN true s25_R s25_T (0x3333333333333333,5,[0, 2, 3, 4]) := mkSlice (w:=0) s25_B s19_B s19_L (by decide +kernel)
theorem s25_S6 : SliceN true s25_R s25_T (0x2222222222222222,4,[2, 3, 4]) := mkSlice (w:=1) s25_B s11_B s11_L (by decide +kernel)
theorem s25_S7 : SliceN true s25_R s25_T (0xff00ff00ff00ff00,5,[0, 1, 2, 4]) := mkSlice (w:=8) s25_B s10_B s10_L (by decide +kernel)
theorem s25_S8 : SliceN true s25_R s25_T (0xffff0000ffff0000,5,[0, 1, 2, 3]) := mkSlice (w:=16) s25_B s10_B s10_L (by decide +kernel)
theorem s25_S9 : SliceN true s25_R s25_T (0xff00ff00ff00ff,7,[0, 1, 2, 4]) := mkSlice (w:=0) s25_B s20_B s20_L (by decide +kernel)
theorem s25_S10 : SliceN true s25_R s25_T (0xffff0000ffff,7,[0, 1, 2, 3]) := mkSlice (w:=0) s25_B s20_B s20_L (by decide +kernel)
theorem s25_S11 : SliceN true s25_R s25_T (0xa0a0a0a0a0a0a0a,4,[1, 3, 4]) := mkSlice (w:=1) s25_B s11_B s11_L (by decide +kernel)
theorem s25_S12 : SliceN true s25_R s25_T (0xcccccccccccccccc,5,[0, 2, 3, 4]) := mkSlice (w:=2) s25_B s23_B s23_L (by decide +kernel)
theorem s25_S13 : SliceN true s25_R s25_T (0xcccc0000cccc,4,[0, 2, 3]) := mkSlice (w:=2) s25_B s11_B s11_L (by decide +kernel)
theorem s25_S14 : SliceN true s25_R s25_T (0xcc00cc00cc00cc,4,[0, 2, 4]) := mkSlice (w:=2) s25_B s11_B s11_L (by decide +kernel)
theorem s25_S15 : SliceN true s25_R s25_T (0xaa00aa00aa00aa,4,[1, 2, 4]) := mkSlice (w:=1) s25_B s11_B s11_L (by decide +kernel)
theorem s25_S16 : SliceN true s25_R s25_T (0xff000000ff00,4,[0, 1, 2]) := mkSlice (w:=8) s25_B s11_B s11_L (by decide +kernel)
theorem s25_S17 : SliceN true s25_R s25_T (0xff000000ff0000,4,[0, 1, 2]) := mkSlice (w:=16) s25_B s11_B s11_L (by decide +kernel)
theorem s25_S18 : SliceN true s25_R s25_T (0xaaaa0000aaaa,4,[1, 2, 3]) := mkSlice (w:=1) s25_B s11_B s11_L (by decide +kernel)
def s25_zAt : Nat → SliceD
  | 0 => (0xaaaaaaaaaaaaaaaa,7,[1,2,3,4])
  | 1 => (0xf0f0f0f0f0f0f0f0,5,[0,1,3,4])
  | 2 => (0xf0f0f0f0f0f0f0f,5,[0,1,3,4])
  | 3 => (0xf000f000f000f0,4,[0,1,4])
  | 4 => (0xf0f00000f0f0,4,[0,1,3])
  | 5 => (0x3333333333333333,5,[0,2,3,4])
  | 6 => (0x2222222222222222,4,[2,3,4])
  | 7 => (0xff00ff00ff00ff00,5,[0,1,2,4])
  | 8 => (0xffff0000ffff0000,5,[0,1,2,3])
  | 9 => (0xff00ff00ff00ff,7,[0,1,2,4])
  | 10 => (0xffff0000ffff,7,[0,1,2,3])
  | 11 => (0xa0a0a0a0a0a0a0a,4,[1,3,4])
  | 12 => (0xcccccccccccccccc,5,[0,2,3,4])
  | 13 => (0xcccc0000cccc,4,[0,2,3])
  | 14 => (0xcc00cc00cc00cc,4,[0,2,4])
  | 15 => (0xaa00aa00aa00aa,4,[1,2,4])
  | 16 => (0xff000000ff00,4,[0,1,2])
  | 17 => (0xff000000ff0000,4,[0,1,2])
  | 18 => (0xaaaa0000aaaa,4,[1,2,3])
  | _ => (0,0,[])
theorem s25_Y : ∀ i < 19, SliceN true s25_R s25_T (s25_zAt i) := by
  intro i hi; interval_cases i
  · exact s25_S0
  · exact s25_S1
  · exact s25_S2
  · exact s25_S3
  · exact s25_S4
  · exact s25_S5
  · exact s25_S6
  · exact s25_S7
  · exact s25_S8
  · exact s25_S9
  · exact s25_S10
  · exact s25_S11
  · exact s25_S12
  · exact s25_S13
  · exact s25_S14
  · exact s25_S15
  · exact s25_S16
  · exact s25_S17
  · exact s25_S18
noncomputable def s25_cT : BTree (Nat × List (Nat × Nat × Nat)) := TN (TN (TN (TN (
  TL [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[])]) (
  TL [(0,[(1,0,2),(2,4,3)]),(9,[(0,0,3),(3,4,1)]),(9,[(0,0,3),(0,1,3)]),(9,[(0,0,3)]),(9,[(0,2,3),(3,4,0)]),(9,[(0,2,3),(3,4,1)]),(9,[(0,1,3),(0,2,3)]),(9,[(0,1,3)])])) (
  TL [(10,[(0,0,1),(0,1,2)]),(0,[(1,1,2)]),(9,[(0,0,2),(0,0,1)]),(0,[(1,0,2),(2,4,1)]),(0,[(1,0,1),(1,4,2)]),(0,[(1,0,3)]),(9,[(0,0,2),(0,4,3),(3,5,1)]),(9,[(0,0,1),(0,4,3)])])) (TN (
  TL [(0,[(1,1,2),(2,4,0)]),(13,[]),(0,[(1,0,1)]),(14,[]),(9,[(0,0,1),(3,4,2)]),(9,[(0,0,2),(3,4,1)]),(10,[(0,0,2),(3,4,1)]),(15,[])]) (
  TL [(0,[(1,1,2),(1,4,3)]),(0,[(1,1,3)]),(18,[]),(10,[(0,1,2),(3,4,0)]),(10,[(0,1,2)]),(0,[(1,2,3),(1,0,2)]),(9,[(0,1,2),(3,4,0)]),(9,[(0,1,2)])]))) (TN (TN (
  TL [(8,[]),(9,[]),(10,[]),(9,[(0,0,1),(0,4,2)]),(9,[(0,0,1),(0,4,2),(3,5,3)]),(10,[(0,0,1),(0,4,2)]),(11,[]),(12,[])]) (
  TL [(9,[(0,0,2),(3,4,3)]),(0,[(1,2,3),(2,4,1)]),(10,[(0,0,2),(3,4,3)]),(0,[(1,2,3)]),(9,[(0,0,1),(0,0,3),(0,1,3)]),(9,[(0,0,1),(0,0,3)]),(10,[(0,0,3),(0,0,1)]),(9,[(0,0,1),(0,1,3)])])) (TN (
  TL [(16,[]),(0,[(1,1,2),(1,0,1)]),(9,[(0,0,1)]),(17,[]),(0,[(1,2,3),(2,4,0)]),(0,[(1,0,2)]),(10,[(0,0,1)]),(9,[(0,0,1),(0,1,2)])]) (
  TL [(9,[(0,1,2),(3,4,3)]),(9,[(0,1,2),(0,4,3),(2,0,5)]),(9,[(0,1,2),(0,4,3)]),(9,[(0,1,2),(0,1,3),(0,2,3)]),(9,[(0,1,2),(0,1,3)]),(0,[(1,1,3),(2,4,0)]),(0,[(1,0,3),(1,2,3)]),(0,[(1,0,2),(1,4,3)])])))
noncomputable def s25_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s25_cT.get (0,[]) i
noncomputable def s25_cutAt (i : Nat) : CutV := mkCutF true s25_zAt (s25_cAt i)
noncomputable def s25_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s25_permAt : Nat → List Nat
  | 0 => []
  | 1 => [3]
  | 2 => [1]
  | 3 => [1,3]
  | _ => []
noncomputable def s25_t : FTabs := ⟨72, s25_cutAt, [(7,128),(11,2048),(13,8192),(14,16384),(19,524288),(21,2097152),(25,33554432),(22,4194304),(30,0x40000000)], 0, s25_kwAt, 4, s25_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_W : FTabsP true s25_R s25_T s25_t :=
  ⟨cutsGoodF s25_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s25_T (s25_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s25_T (s25_permAt j)) 4 0 = true) i (Nat.zero_le i) hi⟩
def s25_st2 (_ : Nat) : List Nat := []
theorem s25_I2 : LevelNF true s25_T 2 0 s25_st2 := by intro j hj; omega
noncomputable def s25_stT3 : BTree (Nat × Nat) := 
  TL [(0x1900a045001,0)]
noncomputable def s25_st3 (i : Nat) : List Nat := getW swAt (s25_stT3.get (0,0) i)
noncomputable def s25_hT3 : BTree (List Nat) := 
  TL [[]]
noncomputable def s25_h3 (i : Nat) : List Nat := s25_hT3.get [] i
noncomputable def s25_chk3 (j : Nat) : Bool := stOKF true s25_T s25_t 2 0 s25_st2 (s25_st3 j) (s25_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C3 : sp s25_chk3 1 0 := span_ok (by decide +kernel)
theorem s25_I3 : LevelNF true s25_T 3 1 s25_st3 := levelStepF s25_B s25_W s25_I2 s25_C3
noncomputable def s25_stT4 : BTree (Nat × Nat) := TN (TN (
  TL [(0x1900a002001046,0),(0x1900a003048047,0),(0x4b04a003002049,0),(0x1900a00304c040,0),(0x1900300204e04d,0),(0x1900a04f049040,0),(0x1900a050042001,0),(0xa052042001051,0)]) (
  TL [(0x1900a00404c001,0),(0x1900a04200105b,0),(0x5d00a05c002001,0),(0x1900a00200105e,0),(0x1100300200105f,0),(0x1100300206004e,0),(0x11003002001061,0),(0x1900a063062001,0)])) (TN (
  TL [(0x5300a052042001,0),(0x1900a004042054,0),(0x1900a055042001,0),(0x1900a042001056,0),(0x1900a042001057,0),(0x1900a042049058,0),(0x1900a042001059,0),(0x1900a05a042001,0)]) (
  TL [(0x1900a002001064,0),(0x1900a04f001065,0)]))
noncomputable def s25_st4 (i : Nat) : List Nat := getW swAt (s25_stT4.get (0,0) i)
noncomputable def s25_hT4 : BTree (List Nat) := TN (TN (
  TL [[],[],[],[],[],[],[],[4]]) (
  TL [[0,10242308],[],[],[],[4],[73732],[],[0,10242308]])) (TN (
  TL [[4],[],[],[0,10242561],[],[],[],[]]) (
  TL [[],[0,10242561]]))
noncomputable def s25_h4 (i : Nat) : List Nat := s25_hT4.get [] i
noncomputable def s25_chk4 (j : Nat) : Bool := stOKF true s25_T s25_t 3 1 s25_st3 (s25_st4 j) (s25_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C4 : sp s25_chk4 26 0 := span_ok (by decide +kernel)
theorem s25_I4 : LevelNF true s25_T 4 26 s25_st4 := levelStepF s25_B s25_W s25_I3 s25_C4
noncomputable def s25_stT5 : BTree (Nat × Nat) := TN (TN (TN (TN (
  TL [(0xa003002001066,25),(0xa003002049043,25),(0xa002001043067,25),(0x4b00a068002001,21),(0xa068002069040,25),(0x300200104106a,10),(0x6b00a003001047,31),(0xa00200106d06c,25)]) (
  TL [(0xa00404200108d,25),(0xa003002042054,25),(0x8e00a042001058,25),(0xa04200105808f,25),(0x1900a042001058,17),(0x9100a042001090,25),(0xa042001090092,25),(0x1900a042001090,17)])) (TN (
  TL [(0x19003002069040,17),(0xa00300200104d,31),(0xa003002001079,25),(0xa00300207a040,25),(0x1900a00300107b,17),(0xa00307c049040,25),(0xa002049041067,25),(0xa00307d049040,25)]) (
  TL [(0xa0030020a10a0,25),(0xa0030020600a2,25),(0xa00300200104e,93),(0xa0030770010a3,25),(0x30020010690a4,10),(0xa00200109f0a5,25),(0x300200104e0a6,17),(0xa00300200105f,25)]))) (TN (TN (
  TL [(0x4b04a003002001,17),(0x4a003002069040,25),(0xa003002049040,75),(0xa002001040071,25),(0xa00204200104d,25),(0xa003042049040,25),(0xa003001040072,25),(0xa042001040067,25)]) (
  TL [(0xa003002001096,25),(0xa09707c042001,25),(0xa07c042001067,25),(0xa042001083067,25),(0xa003042001098,25),(0xa099002042001,25),(0xa003002001056,25),(0xa003002001057,25)])) (TN (
  TL [(0x8600a003002085,25),(0x8600a004042001,25),(0xa003002087001,25),(0xa003002085088,25),(0xa004042001088,25),(0xa050003002001,25),(0xa003002001089,25),(0xa003002085051,17)]) (
  TL [(0xa0030020480ac,25),(0xa00300207a0ad,25),(0xa0020010ae067,25),(0xa0030020490af,25),(0xa003002049098,25),(0xa0b0002001049,25),(0xa00300104907b,25),(0xa00307d001065,25)])))) (TN (TN (TN (
  TL [(0xa00304e041047,25),(0x1f00a003001047,17),(0x1900a003001047,14),(0xa00300104706e,25),(0xa00200106d06f,25),(0xa003002001070,25),(0xa003002049047,25),(0xa002001047067,25)]) (
  TL [(0xa004001090093,25),(0xa004001094090,25),(0xa004042001049,25),(0xa004042001072,25),(0x1900a052042001,17),(0x1900a052042001,0),(0xa00304c002001,25),(0x1900a003002095,17)])) (TN (
  TL [(0xa00304904007e,25),(0xa00300200107f,25),(0xa003002001080,25),(0xa081002001067,25),(0xa002001072082,25),(0xa042001083082,25),(0xa003002048082,25),(0xa003002001084,25)]) (
  TL [(0xa0030020010a7,25),(0xa00300206004e,25),(0x1500300200104e,17),(0xa0030020a10a8,25),(0x110a9003002001,0),(0xa003002001061,25),(0xa00300207a0aa,25),(0xa0ab003002048,25)]))) (TN (TN (
  TL [(0xa003073001040,25),(0xa00200104d074,25),(0xa002049041074,25),(0x19003002001075,17),(0xa003076069040,25),(0xa00204e04106f,25),(0xa003077069040,25),(0xa003060040078,25)]) (
  TL [(0xa003002049058,25),(0xa00300200109a,25),(0xa00300200105b,25),(0xa00300200109b,25),(0xa00300204909c,25),(0xa00300200109d,25),(0xa00300209e001,25),(0xa00200109f06f,25)])) (TN (
  TL [(0xa004042001051,17),(0x52003002001051,10),(0x3073002001051,10),(0xa00300200108a,25),(0xa002001085067,25),(0x5308b003002001,17),(0x5300a004042001,17),(0x1900a004042001,140)]) (
  TL [(0xa0030b1001049,25),(0xa0020010490b2,25),(0xa0020010ae0b3,25),(0xa0030010830b4,25),(0xa0020b5001067,25)]))))
noncomputable def s25_st5 (i : Nat) : List Nat := getW swAt (s25_stT5.get (0,0) i)
noncomputable def s25_hT5 : BTree (List Nat) := TN (TN (TN (TN (
  TL [[53251],[36872],[36872,10242560],[6],[4],[],[3],[]]) (
  TL [[],[0,10316297],[8196],[5],[0x7005004,0x277301009da904,10348808],[4],[5],[4,0x278b01009e0904]])) (TN (
  TL [[61444,10279940],[6,10277128],[8193],[0x5009004008002,10255362],[39],[184328],[0x9008002],[0,10283273]]) (
  TL [[1],[8193],[3,10390018],[0,0x27a681009ec401],[],[0,10400256],[73733],[0x3006002004,10406414]]))) (TN (TN (
  TL [[49158,10258692],[],[28,10258947],[],[16],[0,10267141],[1],[2]]) (
  TL [[3],[0x3c008004],[0x9008002],[2],[2],[2],[0x4005002003,10332425],[0,10340617]])) (TN (
  TL [[],[],[],[3],[2,10292226],[0,10291461],[],[61447]]) (
  TL [[],[],[],[1],[0x9008001],[6,10435073],[],[0,0x27ce80809f5c01,10447113]])))) (TN (TN (TN (
  TL [[16],[6],[3,0x271a42009c5c04],[],[],[3],[],[]]) (
  TL [[7],[7],[8195,0x276a40809e4a01,10348806],[2,10356994],[83894276],[20484,0x279aa0409da881,0x274aa0c09d3282,0x2782e1009d8984,0x275261809d5185],[0x3002008001,0x272e40809ca900,10373638],[58]])) (TN (
  TL [[],[2],[],[],[],[2],[3],[]]) (
  TL [[],[65538,10414606],[4,0x27ba41c09ec903],[3],[83988484,0x27c4a0809ec882],[0,10422798],[0x5009004008002,10255362],[0x1012008014010040,9]]))) (TN (TN (
  TL [[],[],[],[5],[2],[65538],[15],[]]) (
  TL [[0x9008002,10348809],[],[0,10381577],[3],[3],[],[2],[]])) (TN (
  TL [[4,10299661],[20484,10299657],[],[],[],[67133443],[16387,10307851],[8199,0x276242c09d6904]]) (
  TL [[2,0x273e41809f7902],[],[0,10439168],[],[]]))))
noncomputable def s25_h5 (i : Nat) : List Nat := s25_hT5.get [] i
noncomputable def s25_chk5 (j : Nat) : Bool := stOKF true s25_T s25_t 4 26 s25_st4 (s25_st5 j) (s25_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C5_0 : sp s25_chk5 32 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C5_1 : sp s25_chk5 32 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C5_2 : sp s25_chk5 32 64 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C5_3 : sp s25_chk5 29 96 := span_ok (by decide +kernel)
private theorem s25_C5 : sp s25_chk5 125 0 := (range_split s25_C5_0 (range_split s25_C5_1 (range_split s25_C5_2 s25_C5_3)))
theorem s25_I5 : LevelNF true s25_T 5 125 s25_st5 := levelStepF s25_B s25_W s25_I4 s25_C5
noncomputable def s25_stT6 : BTree (Nat × Nat) := TN (TN (TN (TN (TN (
  TL [(0xb600a003002001,0),(0xa003002001043,69657),(0xa0030b7002001,102584),(0xa068002001040,102406),(0x30b70010410b9,102410),(0xa003002001040,102586),(0x30020010410bb,102410),(0x1900a0b7042001,0)]) (
  TL [(0x15005003002001,17),(0xa900a003002001,25),(0xa0030020010a8,127001),(0x1f00a00307c001,0),(0xa003002001048,25),(0x1900a003002048,0),(0x1900a0030ce001,0),(0x1900a0020010cf,0)])) (
  TL [(0xa003002001074,102534),(0x3002042001088,102410),(0x4003002001088,102410),(0x3002001074088,102410),(0xa003002085051,25),(0xa004042001051,25),(0x3002042001051,69642),(0x4003002001051,69642)])) (TN (
  TL [(0xa00200104106f,25),(0xa003002001040,69653),(0xa003002001040,184345),(0x300200104106e,102410),(0x30020010bf040,102410),(0xa003002001040,102592),(0xa003002001065,69657),(0x300200104104d,102410)]) (
  TL [(0xa002042001067,69657),(0xa002042001067,25),(0xa003002001058,102542),(0x300200105808f,102410),(0xa003002001058,69657),(0xa0030020010cb,25),(0x1900a0030020cb,0),(0xa0030020010cc,0)]))) (TN (TN (TN (
  TL [(0xa003002001040,86091),(0x300200104006c,102410),(0xa003002001040,69707),(0xa003002001040,774169),(0x30020010400be,102410),(0xa003042001040,69657),(0xa002001041074,69657),(0x300200104006f,102410)]) (
  TL [(0x300200104907e,102410),(0xa0030020010af,69657),(0xa0030020010b4,69657),(0x309700207c001,102410),(0x300207c001067,102410),(0xa003002001098,69657),(0xa0030020d1001,69657),(0x3002001083067,102410)])) (
  TL [(0x300204200108d,102410),(0xa0030020010c9,25),(0xa003002001090,25),(0x1900a002001090,0),(0xa004042001058,25),(0x1900a042001058,0),(0xa004042001090,25),(0x1900a042001090,0)])) (TN (
  TL [(0x1900a0420010c1,0),(0xa0030020c2001,69657),(0xa002042001082,69657),(0xa0030c3002001,102406),(0xa0c4002001082,102405),(0xa003002001082,69663),(0xa003002001082,57369),(0x300200108206e,102410)]) (
  TL [(0xa097002001074,25),(0xa003002001078,86041),(0x30c400200104e,102410),(0x300200104e06f,102410),(0x30020010690a3,102410),(0x5c00300200104e,102410),(0x300200104e0a5,102410),(0x3002001060078,102410)])))) (TN (TN (TN (TN (
  TL [(0xa003002001040,102588),(0xa003002001047,102584),(0xa003001041047,102405),(0x500a003001047,25),(0xa003002001047,102406),(0xa003002001047,69657),(0x4a00a003002001,307225),(0xa002001041074,102584)]) (
  TL [(0x30020010a80b9,102410),(0xa0030020010d0,25),(0xa00300200107e,69657),(0x300207c001049,102410),(0x3002001049067,102410),(0x3002001049065,102410),(0x307d002001049,102410),(0x30020010490b3,102410)])) (
  TL [(0x3002001074051,69642),(0x5003002001051,17),(0xa003002001085,69657),(0x1900a004042001,0),(0x8b00a003002001,339993),(0x8b00a004042001,25),(0xa003002042001,69715),(0xa003002042001,573465)])) (TN (
  TL [(0xa00300200104d,69657),(0xa00300200104d,25),(0xa003002049040,69657),(0xa003002049040,25),(0xa00307c001040,69657),(0xa002001041067,69657),(0xa002001041067,25),(0x3002001040067,102410)]) (
  TL [(0x4003002001049,102410),(0xa052003002001,69657),(0xa052003002001,25),(0xa00300200109c,69657),(0xa003073002001,69657),(0xa003073002001,25),(0x3002001049074,102410),(0xa097002001074,69657)]))) (TN (TN (TN (
  TL [(0xa0030020010a3,102406),(0x3002001041075,102410),(0xa003002001075,102405),(0xa003002001075,25),(0xa003002069040,102406),(0xa003002069040,25),(0xa003076001040,102406),(0xa00200104106f,102405)]) (
  TL [(0xa003002001098,25)])) (
  TL [(0x1900a004001090,0),(0x1900a004042001,17),(0x3002042001049,102410),(0xa0030020ca001,69657),(0x3002042001072,102410),(0xa003002001072,69657),(0xa003002001072,25),(0xa00307c042001,69657)])) (TN (
  TL [(0xa003002001082,102597),(0xa0030c6002001,69657),(0x3002001083082,102410),(0xa097002001082,69657),(0xa0030020c7001,86041),(0x30c80020010b9,102410),(0xa003002042001,102534),(0xa004003002001,102534)]) (
  TL [(0xa00300200104e,839705),(0x300200104e0a6,102410),(0xa00300200104e,86041),(0x30020010690b9,102410),(0x1900300200104e,17),(0xa0030020010a0,127001),(0xa0030020010a2,86041),(0xa0030020010a2,25)]))))
noncomputable def s25_st6 (i : Nat) : List Nat := getW swAt (s25_stT6.get (0,0) i)
noncomputable def s25_hT6 : BTree (List Nat) := TN (TN (TN (TN (TN (
  TL [[0x9007006003],[0x1005009004003008,0xc006007,0x271a42809c4c05,0x272304409c9c0e],[0x10007008004003,10273288],[67121158,0x273242409cb203],[24579],[0xe011001010,10287892],[0x12009007003],[0x12010007003]]) (
  TL [[0xa005019012004,0x2a6820c0a98882,11127052],[0x1001003002012004,5,0x2a7ca0c0a92883,11127309],[0x800900f004,11118858],[0x14009007006],[0x1003009010001008,262146,0x2882b180a0b8c6],[0x10009008,0x2a8a5040aa1841,0x2a9ed040aa4a41],[0x6005004002],[0x10005004002]])) (
  TL [[0x1900901c008002],[0x1002006010008003,24,0x28aac180a28a01,10668559],[8200,0x28b242c0a2ec03],[0x1009018003008002,25,10684928],[0x100f006003005007,52,0x28aab0c0a249c3,10693006],[0x4003007005,0x28b2b0c0a269c3,10701198],[0x1009033007018004,61465,0x28d283c0a32b06],[0x9005004,0x28da44c0a3490b]])) (TN (
  TL [[0x1003001025005002,16400],[0x101400901900c004,15,0x27f101009d7c02,0x28144240a07c05],[0x1009004008006002,0x10001005,0x282701409d9c02,10529034],[0x1008010003009012,20,10333191],[3],[0x1005006008003004,28],[0x2801d005004,10542082],[0x8001002]]) (
  TL [[0x9003008004,0x29ab0440a68911],[0x5004010002,0x29ba7040a6dbc0,0x28f2a1409c8885,0x287ea1809f2886],[33587204,10782987],[36869,10791183],[0x7009005008004,0x29cb0140a70905,0x293242c0a7490a],[0x4010005001002],[0x10005004002],[0x10005004002]]))) (TN (TN (TN (
  TL [[20486,0x274700809caa02,10383626],[0x600c002,10300424],[0xc00501c006,0x27a242809e4a03],[0xf01d001010,10398737],[0x1900900c006],[0x100f007018006004,32,0x27ba42809edc05,0x27cb04409f0c0e],[0x4007003002,0x27db02809f5c05,10455310],[0x600c003018002,10341384]]) (
  TL [[0x6018008010,0x285242c0ab9b07],[0x1001002009008004,282639,11184394],[0x1006002009008004,70,11250702],[0x1005003009008004,0x47006012,10905868],[0x1005006003012002,0x9008004,0x29a243c0abbc0c],[0x100500900401d008,0x12001006,11192586],[0x1003005009004008,24633,11262990],[0x10003039002,0x2af30200abdc02,10922255]])) (
  TL [[0x19009004003,10766863],[0x100400600c007008,0x1009005001002003,25],[0x1005004007003002,6],[0x1012006005007004,0x14003002],[0x3005004002007],[0x2005004007,0x292c9080a48942,0x292a90c0a49143,10799433],[0x3005004007],[0x2003005004007,0x29449080a4e942,0x294290c0a4f143,10824009]])) (TN (
  TL [[0x5004007002],[0x1005009006004008,8207,0x286f0380a19c0a],[0x700300f002004,0x287b0440a1cc0e],[16],[8200],[0x7005004],[0x300100f008002,10619146],[0x1200900f002]]) (
  TL [[0x1000500f004003],[0x600f002001,11027470],[0x7004003,0x27f64200a85307],[50360322,0x2a0b0200a88401,10479884],[0x100400800f002010,24581,0x2a268140a86401,11053575],[0x1010003002008007,18,0x280641c0a8b902,11066131],[8195,0x2a3b0200a88401],[0x600f002010,0x280a42c0a90307]])))) (TN (TN (TN (TN (
  TL [[0x1011004015008006,0x10001014],[0x6004008,0x274f03409d120c],[0x16010003,0x275243409d1208],[0x100300700c004006,22,0x276273809d71cd,10332878],[0x18002006,10345485],[0x1005009004006008,0x16003007,0x278242809dfc05,0x275a83409d720c,0x278b04409d8a0e],[0x900e00800c,10373648],[12314]]) (
  TL [[61444],[0x1004002001003005,0x1000f008],[0x1001005009004008,0x42006018,11181070],[0x1007012006009008,274456,0x283a41c0aabb06],[50429954,0x2aa30200aadc01,10553612],[0x1019009018008010,6,0x2aba80c0aabc01,0x2aca81c0ab1c03],[0x9006010008018,0x284a4180ab2901,0x2adac3c0ab590f],[8195,0x2ae30200aadc01]])) (
  TL [[0x1018019033004009,15,10722314],[0x101c007019004012,0xb00503600a033],[0x1009005004007008,0x34003006,0x28ccc200a3a905,0x28aac280a32b09,0x28f30440a3dc0e],[0x5007004002003],[0x9005008004,10742288],[0x5003007004,0x290a7380a411cd,10767054],[0x400600501c003,0x290282c0a3ea08],[0x3010039007002,0x290a82c0a46905]])) (TN (
  TL [[0x29003005004],[0x102a029003001002,0x2b004005010006,0x27daa2409ec889,0x281a62c0a0718a],[0x2e001009008,0x28470380a0e90e],[0x100902e018008010,47,0x2786f0809c68c2,0x27a261009e9183,0x2852e140a12985,0x27e6f2409ee8c9],[0x30010007009008,10545418],[0x402a009003008,10553614],[0x1004007001031002,5,0x278af1809c88c6],[0x1004008010006002,20489,0x27224200a16a00,10430735]]) (
  TL [[0x18003006010002,0x29db00c0a70903,0x296242c0a74908],[33574916,10864902],[0x1003002012005004,24577,0x29e2a080a70882,0x28daa100a37283,10873093],[0x1009005004007008,0x1201000f,0x29f24280a7a905],[0x12003005004],[0x1014001002003012,67129350,0x29ea20409f4880,0x28e4a0c0a7fa81,10717828],[0x1019009008018002,50356240,0x29ef0000a80a00,0x27e24300a7dc01],[0x4002009008]]))) (TN (TN (TN (
  TL [[0x101c011004002003,5],[0x8001002],[50348038],[0x1006004003001002,0x16009005,10463694],[0xf001008002,0x27ff03409fc90d],[0x100802300201000f,5,0x2756e0809cc982,0x280261409e6983,0x28127380a03385],[0x10007008002,10471689],[0x24010003008,10479885]]) (
  TL [[0x1002003001008010,0x9005004,10930377]])) (
  TL [[0x3007005004002,0x295ad000a54840],[0x3007005004,0x28d4a080a4c881,0x29622100a34a83,0x294ae140a2ca84,0x290261c0a41186,0x296ae200a42988,0x297a42c0a5c8cb],[0x18002010006003,0x28eac040a60a01,0x27ba41c09c6906,0x296283c09ef908],[0x3b039018004005,10889984],[0x3010008002,10856975],[0x39003005004],[0x1005008001002003,4,0x2992f000a3a8c0,0x2876a1409f0885,0x2872a1809f1886],[0x3d010009008004,0x29a30440a66911]])) (TN (
  TL [[0xf008002],[0x12010004005],[0x301000f002,0x287a43c0a1bc02],[0x2008005004],[0x8002014006,10634250],[0x5009006012003],[0x1c003008018,0x289a82c0a24b00],[0x201c018008,10643718]]) (
  TL [[0x7008005009012],[0x9005012,11078164],[0x7005009003002,0x2a590140a92905,0x2a628480a9690a],[0x101000f012005006,9,11125761],[0x100400a036008012,49159,0x28163180a90a83,11110796],[0xf005007001002,11028746],[0x100500900303e002,4102,11036938],[0x1004003001002010,0x14009005008]]))))
noncomputable def s25_h6 (i : Nat) : List Nat := s25_hT6.get [] i
noncomputable def s25_chk6 (j : Nat) : Bool := stOKF true s25_T s25_t 5 125 s25_st5 (s25_st6 j) (s25_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C6_0 : sp s25_chk6 32 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C6_1 : sp s25_chk6 32 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C6_2 : sp s25_chk6 32 64 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C6_3 : sp s25_chk6 32 96 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C6_4 : sp s25_chk6 25 128 := span_ok (by decide +kernel)
private theorem s25_C6 : sp s25_chk6 153 0 := (range_split s25_C6_0 (range_split s25_C6_1 (range_split s25_C6_2 (range_split s25_C6_3 s25_C6_4))))
theorem s25_I6 : LevelNF true s25_T 6 153 s25_st6 := levelStepF s25_B s25_W s25_I5 s25_C6
noncomputable def s25_stT7 : BTree (Nat × Nat) := TN (TN (TN (TN (
  TL [(0xa003002041082,25),(0xa003002001043,25),(0x68003002001040,102410),(0xa0030b7002001,25),(0xa0030020010d2,25),(0x3002001041047,102410),(0xa003002001047,25),(0xa003002001040,102474)]) (
  TL [(0xa003002001074,69657),(0xa00300200104e,102405),(0xa00300200104e,25),(0xa0030020010b9,31),(0xa003002076001,102406),(0xa003002076001,25),(0xa00300200106f,102405),(0xa00300200106f,25)])) (
  TL [(0x3002042001051,102410),(0x4003002001051,102410),(0x3002001074051,102410),(0xa003002001051,102405),(0x30020010d8051,102410),(0x30020010b9051,10),(0xa003002001051,17),(0xa003002001085,25)])) (TN (TN (
  TL [(0x30020010410b9,102410),(0xa003002001040,69657),(0xa0030d4002001,25),(0xa0030020010c1,25),(0xa0030020c2001,25),(0xd500a003002001,25),(0xa0030020010d6,25),(0xa002042001082,25)]) (
  TL [(0xc500a003002001,25),(0xa0030020010e0,25),(0x30020010e10b9,102410),(0xa003002001049,69657),(0xa003002001049,25),(0xa00300207c001,69657),(0xa00300207c001,25),(0xa003002001067,69657)])) (
  TL [(0xa003002042001,102405),(0xa003002042001,69657),(0x4003002001058,102410),(0xa003002001058,25),(0xa004002001074,25),(0x1800a003002001,25),(0xa0030020010da,25),(0xa004003002001,69657)]))) (TN (TN (TN (
  TL [(0x4a00a003002001,25),(0xa0030020010d3,25),(0xa003042001040,25),(0x4003002001040,102410),(0x3002001041074,102410),(0xa002001041074,25),(0xa003002001040,102405),(0xa003002001040,102406)]) (
  TL [(0x500a003002001,86041),(0xa0030020010b9,102406),(0x1f00a003002001,17),(0x1900a003002001,14),(0xa00300200106e,25),(0xa0030020010a8,25),(0xa0030de002001,25),(0xa0030020df001,25)])) (
  TL [(0xa003042001074,25),(0xa003002001074,25),(0xa003002042001,102539),(0x8b00a003002001,25),(0xa0030020010d9,25),(0x4003002042001,102410),(0xa004002042001,25),(0x1900a004042001,0)])) (TN (TN (
  TL [(0xa002001074082,25),(0xa003002001082,102405),(0x30020010820b9,102410),(0xa003002001082,69657),(0xa0030d7002001,25),(0xa0030020c7001,25),(0x8600a003002001,25),(0xa003002001088,25)]) (
  TL [(0xa003002001067,25)])) (
  TL [(0xa00300200109c,25),(0xa003002042001,25),(0xa004003002001,25),(0xdb00a003002001,25),(0xa0030020010dc,25),(0x30020010dd074,102410),(0xa0020010dd074,25),(0xa003002001074,102405)])))
noncomputable def s25_st7 (i : Nat) : List Nat := getW swAt (s25_stT7.get (0,0) i)
noncomputable def s25_hT7 : BTree (List Nat) := TN (TN (TN (TN (
  TL [[0x5004001003002],[0x1004008007006003,0x100c00b00500900a,14,0x271281009c5203,10250574],[0x100500400f007006,0xe00c001,0x272871409c99c4,0x2738b4009ca9d0,0x2736b4409cb1d1,0x2748b4809ce9d2,0x2746b4c09cf1d3],[0x1013012007003010,0x100400200100f014,0x9005008,10299654],[0x7006005004002],[0x1001002010003007,0x17016005004,0x275871409d59c4,0x275c72809d69c9,0x276474409d89d0],[0x1017016007003006,0x1009004008002001,5,0x276c72c09da9ca,0x277453409dc94c,10348878],[0x101901b00c007006,0xe00f001,0x275ef0809c99c2,0x278ef2c09e09c5,0x273a64009e518f,0x27a474c09e6b90,0x27b2b5009ea9d4]]) (
  TL [[0x1012002008005004,0x100b00900a035018,0x3010006014007,0x2a76f140a9bbc0,0x27c221c0a9fc05,0x2952a240a55288,0x292aa280aa088a,0x2a924440aa28d1],[0x1006004012007008,0xc01e01000a,0x2aa0f0809f58c2,0x2aa224009fd8c7,11185040],[0x101201000c008007,0x1b00900200301e,0x2aba5080aad842,0x2ad0d080ab0a42,0x2ada9100ab4944,0x2ae253409ff8c6,0x2af27380abba4d],[0x1001012007009006,20],[0x100f014005004002,7,0x2b00a0009f4880,0x28b6a040a00881,11180164],[0x1002005004007006,0x9003001008],[0x100a007012008004,0x5010024003006,0x280a21c0ac23c0,11184265],[0x1001010005004002,0x2400300a,0x27ca1140ac43c0,10504326]])) (
  TL [[0x103300f009005007,0x1001004002003006,0x35018019,0x291ab100a409c4,0x293a83c0a4cb06,10815892],[0x1010006009007005,0x1013004033002003,0xb01901800f,0x2922b100a429c4,0x294a6500a4e90b],[0x1006033009007005,0x1019001004002003,45080,0x292ab100a449c4,10832276],[0x100900401c007012,0x101e033008010006,0xb01900500f018,0x295a84c0a3e3c2],[0x100500401201c007,0x100f008006014019,98313,10744771],[0xf00101c009007],[0x100b01c01802c009,0x100a014019001004,61447,0x294a5240a50849,0x2956d240a54a49,0x295e6300a5698a],[0x100100f006003007,0x1034009005008004,55,0x2932b200a4d2c7,10848590]])) (TN (TN (
  TL [[0x1012003006005007,0x1019014026004002,9,0x283e7100a0d9c0,10275207],[0x101802c01f01201b,0x100e00c006008004,0xf010014009005,0x277ef0809c68c2,0x27a261009e9183,0x27aa6140a108c5,0x2856f140a13b85,0x28623280a17c05,0x27ba32c0a1a90a,0x287233809f1bcb,0x28870380a1fbce,0x281a6400a0718f,0x288ae440a08991],[0x100200500400700f,0x12009008001010],[0x1013007005004002,15,10635529],[0x1001005004007006,0x9008003002,10643790],[0x100100500f008004,33656835],[0x1010032005004002,6],[0x1005004002003007,15,0x28a25380a24b02]]) (
  TL [[0x1007009012006008,0x200300401c,0x28d29040a0f841],[0x1001009008007006,12290],[0x100601901c014005,0x100200f012004003,0x9010007008,0x2b52f180ad63c1],[0x101801901c009008,0x4400401202c,0x2b62f040a108c1,0x2b66f080a118c2,0x286631c0a188c6,0x2b76e380ada88e,0x2b72e440adb891],[0x102c009019018008,0x2003010006,0x2b825040ade841,0x2b92d040ae3a41,0x2b865080adf842,0x2b96d080ae2a42,0x286e3180a1a8c5,0x2a525240a78849,0x2a86d240aa0a49],[0x101901c012009008,0x1005007018014004,72,0x2b9ea000a10880,0x28eea040a1c881,0x29ea31c0ada885,0x2a0a32c0ae9bc7,0x2baa2440aa3bcb,11455377],[0x1012009008007006,0x100400b003002001,0x1400500a,0x2b2c8280aa5bc9,11315723],[0x1018009008005004,0x2a003012,0x2bc2f040aefbc0,0x2b722280a1e887,0x2bb22380a8488b,11479950]])) (
  TL [[0x1012010007004006,0x5002003008],[0x1038012035005004,0x1009007018003008,0x2010006014,0x2962a0009c6880,0x28a6a0409ee881,0x28a2a0809ef882,0x2942a100a51283,0x291aa140a78885,0x29826240a61188,0x298a6280a7a8ca,0x29faf280a7cb8a,0x29da82c0a80c0a,0x2a16f380a828ce,0x2a0e3440a87c0e,0x2a1b0440a84bd1],[0x1010005004007002,61446,10930443],[0x1010002005004007,0x900801300f,0x2a2c90c0a88943,0x2a2a9100a89144,0x2a325380a6e909],[0x1001005004006002,7,10857473],[0x1001010005004002,11,0x2a4240c0a8e883,11086606],[0x1006012009004005,0x1001c002008003],[0x1007018012005004,0x8002003010006,0x294ca0c0a8c882,0x2a522140a52a84,0x29da4180a48a85,0x2a624440a968d1]]))) (TN (TN (TN (
  TL [[0x101401901b006008,0x100200300401e007,36869],[0x1003002009007006,0x1c004008],[0x100200100f007006,135200,0x27ba53809d3a02],[0x101401000f007006,0x1005004002003012,57356],[0x1005004007003002,4115],[0x1003002005004007,19,0x278c52009e2947,10422606],[0x1004012007010006,0xe00f01800800c,0x27cae4009ddbc2],[0x100601b00201400f,0x100500800400300c,0xe01002201c,0x2766e0809ca982,0x279460c09dbc02,0x273a61009f48c4,0x27e6f1009f7b84,0x27f232409fbc04,0x280233409fe909,0x28170340a03bcd,0x28227500a071d3,10533588]]) (
  TL [[0x100600700f012004,0x9005002003010,0x2ae82140ab8883,0x2b1a44c0ac4a10],[0x100f00601c014005,0x1012008004002003,0x900b019010007,0x2aea2240aca3c0],[0x100a00400b014009,24639,0x28ba9040a07841,0x2af420c0a57282,0x2b146240aca908],[0x1001040010009008,8195,0x28c29040a09841,0x2b3a4100acc884,0x2b4b02c0ad190b],[0x1001014008012009,0x100400300200500a,65601,0x28ca9180a0a846],[0x100500900f003004,25,0x2b5292c0ac894b],[0x1014001010003005,32772,11364481],[0x1001006007003004,20489]])) (
  TL [[0x1001007004003002,5,10856962],[0x1006007005004002,12289],[0x1019004006007003,20536,0x297a82c0a5c9ca,0x298a7500a611d3,10898132],[0x1007006008003004,0x9005014001019,10905731],[0x1009006007005003,67141633],[0x1005004007002003,6,10914824],[0x1005004007003006,0x12002010,10923014],[0x2003005004007,0x29ba2040a6c841,0x293c9080a24a81,0x29c2d100a4ea43,0x29d2f100a72b84,0x297c5180a5e945,10971465]])) (TN (TN (
  TL [[0x5001004007002],[0x100f00201e007004,0x101201c008006010,20483,0x28b23400a2bbc4,0x28c27500a2f1d3,10693332],[0x100200300f007005,0x14019004,10701252],[0x100f00202c005004,0x3007018008012,0x28def140a26bc1,0x28bc6300a2888b,0x28c26380a2e98d,0x28ea3440a38b8e],[0x1009012014007010,0x100200300b001033,32772],[0x1014001008007006,0x1005009004003002,25,0x28fe9340a3c94d],[0x101c001033019008,0x100200301000600b,16393,0x290a5140a40845,0x2916d140a44a45],[0x100601002c009008,12290,0x29225240a46849,0x292ed240a4aa49]]) (
  TL [[0x1010001005004002,172038,0x288a1140af5bc0,0x28822180a39a45,11036809]])) (
  TL [[0x100201000300700f,0x1012009005008004,20,11118926],[0x1005004006007003,0x35009008001002,10856969],[0x1007006005004002,12307,10856709],[0x1005007006008004,0x2014019001],[0x1001006005004002,7],[0x1005004007003002,6,10914304],[0x1010004003002006,0x12007005,10922496],[0x1010012006007004,0x5002003038]])))
noncomputable def s25_h7 (i : Nat) : List Nat := s25_hT7.get [] i
noncomputable def s25_chk7 (j : Nat) : Bool := stOKF true s25_T s25_t 6 153 s25_st6 (s25_st7 j) (s25_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C7_0 : sp s25_chk7 32 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C7_1 : sp s25_chk7 32 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C7_2 : sp s25_chk7 25 64 := span_ok (by decide +kernel)
private theorem s25_C7 : sp s25_chk7 89 0 := (range_split s25_C7_0 (range_split s25_C7_1 s25_C7_2))
theorem s25_I7 : LevelNF true s25_T 7 89 s25_st7 := levelStepF s25_B s25_W s25_I6 s25_C7
noncomputable def s25_stT8 : BTree (Nat × Nat) := TN (
  TL [(0xa003002001040,25),(0xa003002001082,25),(0xa003002001051,25),(0xa003002042001,25),(0xa004003002001,25),(0xa003002001074,25),(0x500a003002001,25),(0xa0030020010b9,25)]) (
  TL [(0x1900a003002001,17)])
noncomputable def s25_st8 (i : Nat) : List Nat := getW swAt (s25_stT8.get (0,0) i)
noncomputable def s25_hT8 : BTree (List Nat) := TN (
  TL [[0x100a01f01b006001,11,0x271a30809c5b80,0x272e70809c8942,0x273ed0809ccac2,0x274a50c09d1bc2,0x275cb0c09d49c3,0x275471009d3144,0x2716b1409d6ac4,0x276a52409d88c9,0x277ef2409ddb49,0x278452c09e094a,0x279893009e294c,0x279693409e314d,10381646],[0x100f005004002001,45066,0x273230409c4b80,0x27aab0409e89c1,0x27ba70c09ecbc1,0x27bc71009f12c3,0x271231809f0ac4,0x27d2a2409f2889,0x27e492809f694a,0x27e292c09f714b,10463566],[0x103301c00900b001,10,0x27f270409d68c1,0x27fcf0409f1ac1,0x27f670809d78c2,0x2800f0809f0ac2,0x280ab0c0a009c3,0x281a5240a04849,0x2826d240a08a49,0x28329280a0a94a,0x282e5300a0ea8b,0x283ea340a0da4c,10553742],[0x1035038006007003,0xb00a00f001,0x284aa0009c6880,0x27cea0409d8881,0x27caa0809d9882,0x28129100a05243,0x285af140a14b85,0x285ef180a15b86,0x286a71c0a18947,0x28645200a1d2c7,0x2872b200a1b1c8,0x28826240a1e949,0x288a8240a219c9,0x2856e240a14ac9,0x289452c0a2494a,0x28985340a2594c,10643790],[0x1002005004013010,0xb00a012014001,0x276e10409da840,0x28aa2080a28842,0x281c90c09eaa82,0x287a1140a06a44,0x28863140a20885,0x28b2a140a22905,0x285ee180a2dbc5,0x285ae240a2dbc6,0x28ba7300a2cbc9,0x28bc7340a312cc,0x28ca5380a30acd],[0x1005004006007002,0xb00a001,0x28d6f0009cc8c0,0x28daf040a14b81,0x28e27080a2c982,0x28f4b0c0a3a9c3,0x28f2b100a3b1c4,0x277a21809dc846,0x282491c09f4a86,0x28523240a08a48,0x28fad240a2c989,0x2906f240a40b89,0x290c52c0a4294a,10766670],[0x101000801201e00a,45057,0x278e10409e0840,0x291a10c09f6a41,0x27c8a0c0a48883,0x28921140a0aa44,0x292ca180a42a45,0x293e2280a4d84a,0x28f8a280a2e98a,0x294ae280a50b4a,0x295e92c0a5494b,0x29647340a4b3cc,0x2972b380a5a9ce],[0x101c01200700b006,0x900a001,0x2980f0009d68c0,0x29867080a1c8c2,0x2990f080a3cac2,0x299ab0c0a649c3,0x27921180a4a984,0x283491c09f8a46,0x292a62c0a0ea88,0x29a29300a5694c]]) (
  TL [[0x100102c00800b00a,9,0x27ee90009e6840,0x27ea90409e7841,0x2842a0c0a11282,0x29b22100a6a844,0x289a1140a02a84,0x29129140a32945,0x29646180a45b45,0x29ba1200a58987,0x296a6200a70888,0x29ced200a66a88,0x29686240a75b88,0x29be12c0a5998a,0x296e62c0a7188b,0x29cad2c0a67a8b,10963851]])
noncomputable def s25_h8 (i : Nat) : List Nat := s25_hT8.get [] i
noncomputable def s25_chk8 (j : Nat) : Bool := stOKF true s25_T s25_t 7 89 s25_st7 (s25_st8 j) (s25_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8 : sp s25_chk8 9 0 := span_ok (by decide +kernel)
theorem s25_I8 : LevelNF true s25_T 8 9 s25_st8 := levelStepF s25_B s25_W s25_I7 s25_C8
noncomputable def s25_stT9 : BTree (Nat × Nat) := 
  TL [(0x1900a003002001,0)]
noncomputable def s25_st9 (i : Nat) : List Nat := getW swAt (s25_stT9.get (0,0) i)
noncomputable def s25_hT9 : BTree (List Nat) := 
  TL [[0xb00a001,0x271e90009c4840,0x271a90409c5841,0x272290c09c9242,0x273251009ca844,0x273ed1009cea44,0x274c91409d0945,0x274a91809d1146,0x275091c09d1947,0x274e92009d2148,10307913]]
noncomputable def s25_h9 (i : Nat) : List Nat := s25_hT9.get [] i
noncomputable def s25_chk9 (j : Nat) : Bool := stOKF true s25_T s25_t 8 9 s25_st8 (s25_st9 j) (s25_h9 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9 : sp s25_chk9 1 0 := span_ok (by decide +kernel)
theorem s25_I9 : LevelNF true s25_T 9 1 s25_st9 := levelStepF s25_B s25_W s25_I8 s25_C9
theorem s25_L : LowN true s25_R s25_T 10 := lowSearchF s25_B s25_I9 (by omega) (by decide +kernel)

def s21_T : Nat := 0xeaa8eaa8eaa8eaa8
def s21_R : List Nat := [0, 1, 2, 3]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
def s21_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s21_Y : ∀ i < 0, SliceN true s21_R s21_T (s21_zAt i) := by omega
noncomputable def s21_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s21_cutAt (i : Nat) : CutV := mkCutF true s21_zAt (s21_cAt i)
noncomputable def s21_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s21_permAt : Nat → List Nat
  | 0 => []
  | 1 => [2]
  | 2 => [1]
  | 3 => [2,1]
  | 4 => [1,2]
  | 5 => [1,2,1]
  | _ => []
noncomputable def s21_t : FTabs := ⟨0, s21_cutAt, [(3,8),(5,32),(14,16384),(9,512),(7,128),(11,2048),(13,8192)], 0, s21_kwAt, 6, s21_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s21_W : FTabsP true s21_R s21_T s21_t :=
  ⟨cutsGoodF s21_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s21_T (s21_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s21_T (s21_permAt j)) 6 0 = true) i (Nat.zero_le i) hi⟩
def s21_st2 (_ : Nat) : List Nat := []
theorem s21_I2 : LevelNF true s21_T 2 0 s21_st2 := by intro j hj; omega
noncomputable def s21_stT3 : BTree (Nat × Nat) := 
  TL [(0x4a003002001,0),(0xa0030010e2,0),(0xa0030e3001,0),(0x300200100b,0),(0xa004042001,0),(0xdb003002001,0),(0xa0030e4001,0)]
noncomputable def s21_st3 (i : Nat) : List Nat := getW swAt (s21_stT3.get (0,0) i)
noncomputable def s21_hT3 : BTree (List Nat) := 
  TL [[],[],[],[],[],[],[]]
noncomputable def s21_h3 (i : Nat) : List Nat := s21_hT3.get [] i
noncomputable def s21_chk3 (j : Nat) : Bool := stOKF true s21_T s21_t 2 0 s21_st2 (s21_st3 j) (s21_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s21_C3 : sp s21_chk3 7 0 := span_ok (by decide +kernel)
theorem s21_I3 : LevelNF true s21_T 3 7 s21_st3 := levelStepF s21_B s21_W s21_I2 s21_C3
noncomputable def s21_stT4 : BTree (Nat × Nat) := 
  TL [(0xa003002001040,0),(0xa00300c002001,0),(0xa0030020010e5,0),(0xa0030020010e6,0),(0xa003002042001,0),(0xa004003002001,0),(0xa0030020010d8,0)]
noncomputable def s21_st4 (i : Nat) : List Nat := getW swAt (s21_stT4.get (0,0) i)
noncomputable def s21_hT4 : BTree (List Nat) := 
  TL [[0,0x272700809c5202,0x272900c09c4a03],[0,0x2738c1c09cb907,0x2736c2009cc108],[],[],[0,10291719],[0,10291460],[0,0x276300809d4202]]
noncomputable def s21_h4 (i : Nat) : List Nat := s21_hT4.get [] i
noncomputable def s21_chk4 (j : Nat) : Bool := stOKF true s21_T s21_t 3 7 s21_st3 (s21_st4 j) (s21_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s21_C4 : sp s21_chk4 7 0 := span_ok (by decide +kernel)
theorem s21_I4 : LevelNF true s21_T 4 7 s21_st4 := levelStepF s21_B s21_W s21_I3 s21_C4
noncomputable def s21_stT5 : BTree (Nat × Nat) := 
  TL [(0xa003002001,0)]
noncomputable def s21_st5 (i : Nat) : List Nat := getW swAt (s21_stT5.get (0,0) i)
noncomputable def s21_hT5 : BTree (List Nat) := 
  TL [[0,0x271e50009c4840,0x2736d0009cca40,0x272250409c5841,0x273ad0409cb241,0x272450809c6042,0x273cd0809caa42,0x274e50c09d0843,0x2762d0c09d7243,0x275051009d1044,0x2764d1009d6a44,0x275651409d2845,0x2760d1409d7a45]]
noncomputable def s21_h5 (i : Nat) : List Nat := s21_hT5.get [] i
noncomputable def s21_chk5 (j : Nat) : Bool := stOKF true s21_T s21_t 4 7 s21_st4 (s21_st5 j) (s21_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s21_C5 : sp s21_chk5 1 0 := span_ok (by decide +kernel)
theorem s21_I5 : LevelNF true s21_T 5 1 s21_st5 := levelStepF s21_B s21_W s21_I4 s21_C5
theorem s21_L : LowN true s21_R s21_T 6 := lowSearchF s21_B s21_I5 (by omega) (by decide +kernel)

def s18_T : Nat := 0xeaa8e880eaa8e880
def s18_R : List Nat := [0, 1, 2, 3, 4]
def s18_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
theorem s18_S0 : SliceN true s18_R s18_T (0xaaaaaaaaaaaaaaaa,7,[1, 2, 3, 4]) := mkSlice (w:=1) s18_B s16_B s16_L (by decide +kernel)
theorem s18_S1 : SliceN true s18_R s18_T (0x3333333333333333,5,[0, 2, 3, 4]) := mkSlice (w:=0) s18_B s19_B s19_L (by decide +kernel)
theorem s18_S2 : SliceN true s18_R s18_T (0x2222222222222222,4,[2, 3, 4]) := mkSlice (w:=1) s18_B s11_B s11_L (by decide +kernel)
theorem s18_S3 : SliceN true s18_R s18_T (0xcccccccccccccccc,5,[0, 2, 3, 4]) := mkSlice (w:=2) s18_B s10_B s10_L (by decide +kernel)
theorem s18_S4 : SliceN true s18_R s18_T (0xff00ff00ff00ff00,5,[0, 1, 2, 4]) := mkSlice (w:=8) s18_B s10_B s10_L (by decide +kernel)
theorem s18_S5 : SliceN true s18_R s18_T (0xff00ff00ff00ff,5,[0, 1, 2, 4]) := mkSlice (w:=0) s18_B s19_B s19_L (by decide +kernel)
theorem s18_S6 : SliceN true s18_R s18_T (0xffff0000ffff0000,6,[0, 1, 2, 3]) := mkSlice (w:=16) s18_B s21_B s21_L (by decide +kernel)
theorem s18_S7 : SliceN true s18_R s18_T (0xffff0000ffff,7,[0, 1, 2, 3]) := mkSlice (w:=0) s18_B s20_B s20_L (by decide +kernel)
theorem s18_S8 : SliceN true s18_R s18_T (0xf0f0f0f0f0f0f0f,5,[0, 1, 3, 4]) := mkSlice (w:=0) s18_B s19_B s19_L (by decide +kernel)
theorem s18_S9 : SliceN true s18_R s18_T (0xcccc0000cccc,4,[0, 2, 3]) := mkSlice (w:=2) s18_B s11_B s11_L (by decide +kernel)
theorem s18_S10 : SliceN true s18_R s18_T (0xf0f0f0f0f0f0f0f0,5,[0, 1, 3, 4]) := mkSlice (w:=4) s18_B s10_B s10_L (by decide +kernel)
theorem s18_S11 : SliceN true s18_R s18_T (0xff000000ff00,4,[0, 1, 2]) := mkSlice (w:=8) s18_B s11_B s11_L (by decide +kernel)
def s18_zAt : Nat → SliceD
  | 0 => (0xaaaaaaaaaaaaaaaa,7,[1,2,3,4])
  | 1 => (0x3333333333333333,5,[0,2,3,4])
  | 2 => (0x2222222222222222,4,[2,3,4])
  | 3 => (0xcccccccccccccccc,5,[0,2,3,4])
  | 4 => (0xff00ff00ff00ff00,5,[0,1,2,4])
  | 5 => (0xff00ff00ff00ff,5,[0,1,2,4])
  | 6 => (0xffff0000ffff0000,6,[0,1,2,3])
  | 7 => (0xffff0000ffff,7,[0,1,2,3])
  | 8 => (0xf0f0f0f0f0f0f0f,5,[0,1,3,4])
  | 9 => (0xcccc0000cccc,4,[0,2,3])
  | 10 => (0xf0f0f0f0f0f0f0f0,5,[0,1,3,4])
  | 11 => (0xff000000ff00,4,[0,1,2])
  | _ => (0,0,[])
theorem s18_Y : ∀ i < 12, SliceN true s18_R s18_T (s18_zAt i) := by
  intro i hi; interval_cases i
  · exact s18_S0
  · exact s18_S1
  · exact s18_S2
  · exact s18_S3
  · exact s18_S4
  · exact s18_S5
  · exact s18_S6
  · exact s18_S7
  · exact s18_S8
  · exact s18_S9
  · exact s18_S10
  · exact s18_S11
noncomputable def s18_cT : BTree (Nat × List (Nat × Nat × Nat)) := TN (
  TL [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[])]) (
  TL [(8,[]),(9,[]),(7,[(0,1,2)]),(10,[]),(0,[(1,0,1)]),(11,[])])
noncomputable def s18_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s18_cT.get (0,[]) i
noncomputable def s18_cutAt (i : Nat) : CutV := mkCutF true s18_zAt (s18_cAt i)
noncomputable def s18_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s18_permAt : Nat → List Nat
  | 0 => []
  | 1 => [2]
  | 2 => [1]
  | 3 => [2,1]
  | 4 => [1,2]
  | 5 => [1,2,1]
  | _ => []
noncomputable def s18_t : FTabs := ⟨14, s18_cutAt, [(7,128),(11,2048),(19,524288),(13,8192),(14,16384),(25,33554432),(21,2097152),(30,0x40000000)], 0, s18_kwAt, 6, s18_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s18_W : FTabsP true s18_R s18_T s18_t :=
  ⟨cutsGoodF s18_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s18_T (s18_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s18_T (s18_permAt j)) 6 0 = true) i (Nat.zero_le i) hi⟩
def s18_st5 (_ : Nat) : List Nat := []
theorem s18_I5 : LevelNF true s18_T 5 0 s18_st5 := by intro j hj; omega
noncomputable def s18_stT6 : BTree (Nat × Nat) := 
  TL [(0x1900a004042001,0)]
noncomputable def s18_st6 (i : Nat) : List Nat := getW swAt (s18_stT6.get (0,0) i)
noncomputable def s18_hT6 : BTree (List Nat) := 
  TL [[0xa004003002]]
noncomputable def s18_h6 (i : Nat) : List Nat := s18_hT6.get [] i
noncomputable def s18_chk6 (j : Nat) : Bool := stOKF true s18_T s18_t 5 0 s18_st5 (s18_st6 j) (s18_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s18_C6 : sp s18_chk6 1 0 := span_ok (by decide +kernel)
theorem s18_I6 : LevelNF true s18_T 6 1 s18_st6 := levelStepF s18_B s18_W s18_I5 s18_C6
noncomputable def s18_stT7 : BTree (Nat × Nat) := 
  TL [(0xa003002042001,25),(0xa004003002001,25),(0xa0030020010d8,25)]
noncomputable def s18_st7 (i : Nat) : List Nat := getW swAt (s18_stT7.get (0,0) i)
noncomputable def s18_hT7 : BTree (List Nat) := 
  TL [[0x1004001009003002,0x100a008007006005,11,10242569],[0x100a00d009002004,0x100800500600c003,7,10242309],[0x100c001005003002,0x100a008007004009,14]]
noncomputable def s18_h7 (i : Nat) : List Nat := s18_hT7.get [] i
noncomputable def s18_chk7 (j : Nat) : Bool := stOKF true s18_T s18_t 6 1 s18_st6 (s18_st7 j) (s18_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s18_C7 : sp s18_chk7 3 0 := span_ok (by decide +kernel)
theorem s18_I7 : LevelNF true s18_T 7 3 s18_st7 := levelStepF s18_B s18_W s18_I6 s18_C7
noncomputable def s18_stT8 : BTree (Nat × Nat) := 
  TL [(0x1900a003002001,0)]
noncomputable def s18_st8 (i : Nat) : List Nat := getW swAt (s18_stT8.get (0,0) i)
noncomputable def s18_hT8 : BTree (List Nat) := 
  TL [[32769,0x271e51009c4844,0x2732d1009cb244,0x272051409c5045,0x2734d1409caa45,0x272651c09c6847,0x2730d1c09cba47]]
noncomputable def s18_h8 (i : Nat) : List Nat := s18_hT8.get [] i
noncomputable def s18_chk8 (j : Nat) : Bool := stOKF true s18_T s18_t 7 3 s18_st7 (s18_st8 j) (s18_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s18_C8 : sp s18_chk8 1 0 := span_ok (by decide +kernel)
theorem s18_I8 : LevelNF true s18_T 8 1 s18_st8 := levelStepF s18_B s18_W s18_I7 s18_C8
theorem s18_L : LowN true s18_R s18_T 9 := lowSearchF s18_B s18_I8 (by omega) (by decide +kernel)

def s28_T : Nat := 0xeae8e8c0eae8e8c0
def s28_R : List Nat := [0, 1, 2, 3, 4]
def s28_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,3,11),(4,3,19)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
theorem s28_S0 : SliceN true s28_R s28_T (0xaaaaaaaaaaaaaaaa,7,[1, 2, 3, 4]) := mkSlice (w:=1) s28_B s16_B s16_L (by decide +kernel)
def s28_zAt : Nat → SliceD
  | 0 => (0xaaaaaaaaaaaaaaaa,7,[1,2,3,4])
  | _ => (0,0,[])
theorem s28_Y : ∀ i < 1, SliceN true s28_R s28_T (s28_zAt i) := by
  intro i hi; interval_cases i
  · exact s28_S0
noncomputable def s28_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s28_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s28_cT.get (0,[]) i
noncomputable def s28_cutAt (i : Nat) : CutV := mkCutF true s28_zAt (s28_cAt i)
noncomputable def s28_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s28_permAt (_ : Nat) : List Nat := []
noncomputable def s28_t : FTabs := ⟨1, s28_cutAt, [(6,64),(11,2048),(19,524288),(13,8192),(7,128),(21,2097152),(25,33554432)], 0, s28_kwAt, 0, s28_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_W : FTabsP true s28_R s28_T s28_t :=
  ⟨cutsGoodF s28_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s28_T (s28_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s28_T (s28_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s28_st6 (_ : Nat) : List Nat := []
theorem s28_I6 : LevelNF true s28_T 6 0 s28_st6 := by intro j hj; omega
noncomputable def s28_stT7 : BTree (Nat × Nat) := 
  TL [(0x1900a003002001,0)]
noncomputable def s28_st7 (i : Nat) : List Nat := getW swAt (s28_stT7.get (0,0) i)
noncomputable def s28_hT7 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s28_h7 (i : Nat) : List Nat := s28_hT7.get [] i
noncomputable def s28_chk7 (j : Nat) : Bool := stOKF true s28_T s28_t 6 0 s28_st6 (s28_st7 j) (s28_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s28_C7 : sp s28_chk7 1 0 := span_ok (by decide +kernel)
theorem s28_I7 : LevelNF true s28_T 7 1 s28_st7 := levelStepF s28_B s28_W s28_I6 s28_C7
theorem s28_L : LowN true s28_R s28_T 8 := lowSearchF s28_B s28_I7 (by omega) (by decide +kernel)

def s29_T : Nat := 0xfeeefee8feeefee8
def s29_R : List Nat := [0, 1, 2, 3, 4]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
theorem s29_S0 : SliceN true s29_R s29_T (0xffff0000ffff,7,[0, 1, 2, 3]) := mkSlice (w:=0) s29_B s16_B s16_L (by decide +kernel)
def s29_zAt : Nat → SliceD
  | 0 => (0xffff0000ffff,7,[0,1,2,3])
  | _ => (0,0,[])
theorem s29_Y : ∀ i < 1, SliceN true s29_R s29_T (s29_zAt i) := by
  intro i hi; interval_cases i
  · exact s29_S0
noncomputable def s29_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s29_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s29_cT.get (0,[]) i
noncomputable def s29_cutAt (i : Nat) : CutV := mkCutF true s29_zAt (s29_cAt i)
noncomputable def s29_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s29_permAt (_ : Nat) : List Nat := []
noncomputable def s29_t : FTabs := ⟨1, s29_cutAt, [(3,8),(5,32),(9,512),(17,131072),(6,64),(10,1024),(12,4096),(18,262144),(28,0x10000000)], 0, s29_kwAt, 0, s29_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_W : FTabsP true s29_R s29_T s29_t :=
  ⟨cutsGoodF s29_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s29_T (s29_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s29_T (s29_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s29_st6 (_ : Nat) : List Nat := []
theorem s29_I6 : LevelNF true s29_T 6 0 s29_st6 := by intro j hj; omega
noncomputable def s29_stT7 : BTree (Nat × Nat) := 
  TL [(0x1900a003002001,0)]
noncomputable def s29_st7 (i : Nat) : List Nat := getW swAt (s29_stT7.get (0,0) i)
noncomputable def s29_hT7 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s29_h7 (i : Nat) : List Nat := s29_hT7.get [] i
noncomputable def s29_chk7 (j : Nat) : Bool := stOKF true s29_T s29_t 6 0 s29_st6 (s29_st7 j) (s29_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s29_C7 : sp s29_chk7 1 0 := span_ok (by decide +kernel)
theorem s29_I7 : LevelNF true s29_T 7 1 s29_st7 := levelStepF s29_B s29_W s29_I6 s29_C7
theorem s29_L : LowN true s29_R s29_T 8 := lowSearchF s29_B s29_I7 (by omega) (by decide +kernel)

def s30_T : Nat := 0xeee8e8a0eee8e8a0
def s30_R : List Nat := [0, 1, 2, 3, 4]
def s30_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11),(4,3,19)]
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
theorem s30_S0 : SliceN true s30_R s30_T (0xcccccccccccccccc,7,[0, 2, 3, 4]) := mkSlice (w:=2) s30_B s16_B s16_L (by decide +kernel)
def s30_zAt : Nat → SliceD
  | 0 => (0xcccccccccccccccc,7,[0,2,3,4])
  | _ => (0,0,[])
theorem s30_Y : ∀ i < 1, SliceN true s30_R s30_T (s30_zAt i) := by
  intro i hi; interval_cases i
  · exact s30_S0
noncomputable def s30_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s30_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s30_cT.get (0,[]) i
noncomputable def s30_cutAt (i : Nat) : CutV := mkCutF true s30_zAt (s30_cAt i)
noncomputable def s30_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s30_permAt (_ : Nat) : List Nat := []
noncomputable def s30_t : FTabs := ⟨1, s30_cutAt, [(5,32),(11,2048),(19,524288),(14,16384),(25,33554432),(7,128),(22,4194304),(13,8192),(21,2097152)], 0, s30_kwAt, 0, s30_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s30_W : FTabsP true s30_R s30_T s30_t :=
  ⟨cutsGoodF s30_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s30_T (s30_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s30_T (s30_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s30_st6 (_ : Nat) : List Nat := []
theorem s30_I6 : LevelNF true s30_T 6 0 s30_st6 := by intro j hj; omega
noncomputable def s30_stT7 : BTree (Nat × Nat) := 
  TL [(0x1900a003002001,0)]
noncomputable def s30_st7 (i : Nat) : List Nat := getW swAt (s30_stT7.get (0,0) i)
noncomputable def s30_hT7 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s30_h7 (i : Nat) : List Nat := s30_hT7.get [] i
noncomputable def s30_chk7 (j : Nat) : Bool := stOKF true s30_T s30_t 6 0 s30_st6 (s30_st7 j) (s30_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s30_C7 : sp s30_chk7 1 0 := span_ok (by decide +kernel)
theorem s30_I7 : LevelNF true s30_T 7 1 s30_st7 := levelStepF s30_B s30_W s30_I6 s30_C7
theorem s30_L : LowN true s30_R s30_T 8 := lowSearchF s30_B s30_I7 (by omega) (by decide +kernel)

def s31_T : Nat := 0xfeeafee8feeafee8
def s31_R : List Nat := [0, 1, 2, 3, 4]
def s31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
theorem s31_S0 : SliceN true s31_R s31_T (0xffff0000ffff,7,[0, 1, 2, 3]) := mkSlice (w:=0) s31_B s16_B s16_L (by decide +kernel)
def s31_zAt : Nat → SliceD
  | 0 => (0xffff0000ffff,7,[0,1,2,3])
  | _ => (0,0,[])
theorem s31_Y : ∀ i < 1, SliceN true s31_R s31_T (s31_zAt i) := by
  intro i hi; interval_cases i
  · exact s31_S0
noncomputable def s31_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s31_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s31_cT.get (0,[]) i
noncomputable def s31_cutAt (i : Nat) : CutV := mkCutF true s31_zAt (s31_cAt i)
noncomputable def s31_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s31_permAt (_ : Nat) : List Nat := []
noncomputable def s31_t : FTabs := ⟨1, s31_cutAt, [(3,8),(5,32),(9,512),(17,131072),(6,64),(10,1024),(12,4096),(22,4194304),(26,67108864)], 0, s31_kwAt, 0, s31_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s31_W : FTabsP true s31_R s31_T s31_t :=
  ⟨cutsGoodF s31_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s31_T (s31_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s31_T (s31_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s31_st6 (_ : Nat) : List Nat := []
theorem s31_I6 : LevelNF true s31_T 6 0 s31_st6 := by intro j hj; omega
noncomputable def s31_stT7 : BTree (Nat × Nat) := 
  TL [(0x1900a003002001,0)]
noncomputable def s31_st7 (i : Nat) : List Nat := getW swAt (s31_stT7.get (0,0) i)
noncomputable def s31_hT7 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s31_h7 (i : Nat) : List Nat := s31_hT7.get [] i
noncomputable def s31_chk7 (j : Nat) : Bool := stOKF true s31_T s31_t 6 0 s31_st6 (s31_st7 j) (s31_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s31_C7 : sp s31_chk7 1 0 := span_ok (by decide +kernel)
theorem s31_I7 : LevelNF true s31_T 7 1 s31_st7 := levelStepF s31_B s31_W s31_I6 s31_C7
theorem s31_L : LowN true s31_R s31_T 8 := lowSearchF s31_B s31_I7 (by omega) (by decide +kernel)

def s24_T : Nat := 0xfeeafeeafeeafeea
def s24_R : List Nat := [0, 1, 2, 3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
theorem s24_S0 : SliceN true s24_R s24_T (0x5555555555555555,4,[1, 2, 3]) := mkSlice (w:=0) s24_B s11_B s11_L (by decide +kernel)
def s24_zAt : Nat → SliceD
  | 0 => (0x5555555555555555,4,[1,2,3])
  | _ => (0,0,[])
theorem s24_Y : ∀ i < 1, SliceN true s24_R s24_T (s24_zAt i) := by
  intro i hi; interval_cases i
  · exact s24_S0
noncomputable def s24_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s24_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s24_cT.get (0,[]) i
noncomputable def s24_cutAt (i : Nat) : CutV := mkCutF true s24_zAt (s24_cAt i)
noncomputable def s24_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s24_permAt (_ : Nat) : List Nat := []
noncomputable def s24_t : FTabs := ⟨1, s24_cutAt, [(6,64),(1,2),(10,1024),(12,4096),(3,8),(5,32),(9,512)], 0, s24_kwAt, 0, s24_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s24_W : FTabsP true s24_R s24_T s24_t :=
  ⟨cutsGoodF s24_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s24_T (s24_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s24_T (s24_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s24_st3 (_ : Nat) : List Nat := []
theorem s24_I3 : LevelNF true s24_T 3 0 s24_st3 := by intro j hj; omega
noncomputable def s24_stT4 : BTree (Nat × Nat) := 
  TL [(0xa003002001,0)]
noncomputable def s24_st4 (i : Nat) : List Nat := getW swAt (s24_stT4.get (0,0) i)
noncomputable def s24_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s24_h4 (i : Nat) : List Nat := s24_hT4.get [] i
noncomputable def s24_chk4 (j : Nat) : Bool := stOKF true s24_T s24_t 3 0 s24_st3 (s24_st4 j) (s24_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s24_C4 : sp s24_chk4 1 0 := span_ok (by decide +kernel)
theorem s24_I4 : LevelNF true s24_T 4 1 s24_st4 := levelStepF s24_B s24_W s24_I3 s24_C4
theorem s24_L : LowN true s24_R s24_T 5 := lowSearchF s24_B s24_I4 (by omega) (by decide +kernel)

def s13_T : Nat := 0xe888e888e888e888
def s13_R : List Nat := [0, 1, 2, 3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
theorem s13_S0 : SliceN true s13_R s13_T (0xf0f0f0f0f0f0f0f0,4,[0, 1, 3]) := mkSlice (w:=4) s13_B s11_B s11_L (by decide +kernel)
def s13_zAt : Nat → SliceD
  | 0 => (0xf0f0f0f0f0f0f0f0,4,[0,1,3])
  | _ => (0,0,[])
theorem s13_Y : ∀ i < 1, SliceN true s13_R s13_T (s13_zAt i) := by
  intro i hi; interval_cases i
  · exact s13_S0
noncomputable def s13_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s13_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s13_cT.get (0,[]) i
noncomputable def s13_cutAt (i : Nat) : CutV := mkCutF true s13_zAt (s13_cAt i)
noncomputable def s13_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s13_permAt (_ : Nat) : List Nat := []
noncomputable def s13_t : FTabs := ⟨1, s13_cutAt, [(3,8),(13,8192),(14,16384),(7,128),(11,2048)], 0, s13_kwAt, 0, s13_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s13_W : FTabsP true s13_R s13_T s13_t :=
  ⟨cutsGoodF s13_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s13_T (s13_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s13_T (s13_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s13_st3 (_ : Nat) : List Nat := []
theorem s13_I3 : LevelNF true s13_T 3 0 s13_st3 := by intro j hj; omega
noncomputable def s13_stT4 : BTree (Nat × Nat) := 
  TL [(0xa003002001,0)]
noncomputable def s13_st4 (i : Nat) : List Nat := getW swAt (s13_stT4.get (0,0) i)
noncomputable def s13_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s13_h4 (i : Nat) : List Nat := s13_hT4.get [] i
noncomputable def s13_chk4 (j : Nat) : Bool := stOKF true s13_T s13_t 3 0 s13_st3 (s13_st4 j) (s13_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s13_C4 : sp s13_chk4 1 0 := span_ok (by decide +kernel)
theorem s13_I4 : LevelNF true s13_T 4 1 s13_st4 := levelStepF s13_B s13_W s13_I3 s13_C4
theorem s13_L : LowN true s13_R s13_T 5 := lowSearchF s13_B s13_I4 (by omega) (by decide +kernel)

def s32_T : Nat := 0xfee8e888fee8e888
def s32_R : List Nat := [0, 1, 2, 3, 4]
def s32_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13),(4,5,21)]
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
theorem s32_S0 : SliceN true s32_R s32_T (0x5555555555555555,7,[1, 2, 3, 4]) := mkSlice (w:=0) s32_B s20_B s20_L (by decide +kernel)
theorem s32_S1 : SliceN true s32_R s32_T (0x3333333333333333,7,[0, 2, 3, 4]) := mkSlice (w:=0) s32_B s20_B s20_L (by decide +kernel)
theorem s32_S2 : SliceN true s32_R s32_T (0xaaaaaaaaaaaaaaaa,5,[1, 2, 3, 4]) := mkSlice (w:=1) s32_B s24_B s24_L (by decide +kernel)
theorem s32_S3 : SliceN true s32_R s32_T (0xcccccccccccccccc,5,[0, 2, 3, 4]) := mkSlice (w:=2) s32_B s24_B s24_L (by decide +kernel)
theorem s32_S4 : SliceN true s32_R s32_T (0x5050505050505050,4,[1, 3, 4]) := mkSlice (w:=4) s32_B s11_B s11_L (by decide +kernel)
theorem s32_S5 : SliceN true s32_R s32_T (0x5555000055550000,4,[1, 2, 3]) := mkSlice (w:=16) s32_B s11_B s11_L (by decide +kernel)
theorem s32_S6 : SliceN true s32_R s32_T (0x5500550055005500,4,[1, 2, 4]) := mkSlice (w:=8) s32_B s11_B s11_L (by decide +kernel)
theorem s32_S7 : SliceN true s32_R s32_T (0xf0f0f0f0f0f0f0f,5,[0, 1, 3, 4]) := mkSlice (w:=0) s32_B s13_B s13_L (by decide +kernel)
theorem s32_S8 : SliceN true s32_R s32_T (0xf0f00000f0f0,4,[0, 1, 3]) := mkSlice (w:=4) s32_B s11_B s11_L (by decide +kernel)
theorem s32_S9 : SliceN true s32_R s32_T (0xff00ff00ff00ff,5,[0, 1, 2, 4]) := mkSlice (w:=0) s32_B s13_B s13_L (by decide +kernel)
theorem s32_S10 : SliceN true s32_R s32_T (0xf000f000f000f00,4,[0, 1, 4]) := mkSlice (w:=8) s32_B s11_B s11_L (by decide +kernel)
theorem s32_S11 : SliceN true s32_R s32_T (0xf0f00000f0f0000,4,[0, 1, 3]) := mkSlice (w:=16) s32_B s11_B s11_L (by decide +kernel)
theorem s32_S12 : SliceN true s32_R s32_T (0xf0f0f0f0f0f0f0f0,7,[0, 1, 3, 4]) := mkSlice (w:=4) s32_B s16_B s16_L (by decide +kernel)
theorem s32_S13 : SliceN true s32_R s32_T (0xff00ff00ff00ff00,7,[0, 1, 2, 4]) := mkSlice (w:=8) s32_B s16_B s16_L (by decide +kernel)
theorem s32_S14 : SliceN true s32_R s32_T (0xffff0000ffff0000,7,[0, 1, 2, 3]) := mkSlice (w:=16) s32_B s16_B s16_L (by decide +kernel)
theorem s32_S15 : SliceN true s32_R s32_T (0x3030303030303030,4,[0, 3, 4]) := mkSlice (w:=4) s32_B s11_B s11_L (by decide +kernel)
theorem s32_S16 : SliceN true s32_R s32_T (0x4444444444444444,4,[2, 3, 4]) := mkSlice (w:=2) s32_B s11_B s11_L (by decide +kernel)
theorem s32_S17 : SliceN true s32_R s32_T (0xf000f000f000f0,4,[0, 1, 4]) := mkSlice (w:=4) s32_B s11_B s11_L (by decide +kernel)
theorem s32_S18 : SliceN true s32_R s32_T (0xff000000ff00,4,[0, 1, 2]) := mkSlice (w:=8) s32_B s11_B s11_L (by decide +kernel)
theorem s32_S19 : SliceN true s32_R s32_T (0x2222222222222222,4,[2, 3, 4]) := mkSlice (w:=1) s32_B s11_B s11_L (by decide +kernel)
def s32_zAt : Nat → SliceD
  | 0 => (0x5555555555555555,7,[1,2,3,4])
  | 1 => (0x3333333333333333,7,[0,2,3,4])
  | 2 => (0xaaaaaaaaaaaaaaaa,5,[1,2,3,4])
  | 3 => (0xcccccccccccccccc,5,[0,2,3,4])
  | 4 => (0x5050505050505050,4,[1,3,4])
  | 5 => (0x5555000055550000,4,[1,2,3])
  | 6 => (0x5500550055005500,4,[1,2,4])
  | 7 => (0xf0f0f0f0f0f0f0f,5,[0,1,3,4])
  | 8 => (0xf0f00000f0f0,4,[0,1,3])
  | 9 => (0xff00ff00ff00ff,5,[0,1,2,4])
  | 10 => (0xf000f000f000f00,4,[0,1,4])
  | 11 => (0xf0f00000f0f0000,4,[0,1,3])
  | 12 => (0xf0f0f0f0f0f0f0f0,7,[0,1,3,4])
  | 13 => (0xff00ff00ff00ff00,7,[0,1,2,4])
  | 14 => (0xffff0000ffff0000,7,[0,1,2,3])
  | 15 => (0x3030303030303030,4,[0,3,4])
  | 16 => (0x4444444444444444,4,[2,3,4])
  | 17 => (0xf000f000f000f0,4,[0,1,4])
  | 18 => (0xff000000ff00,4,[0,1,2])
  | 19 => (0x2222222222222222,4,[2,3,4])
  | _ => (0,0,[])
theorem s32_Y : ∀ i < 20, SliceN true s32_R s32_T (s32_zAt i) := by
  intro i hi; interval_cases i
  · exact s32_S0
  · exact s32_S1
  · exact s32_S2
  · exact s32_S3
  · exact s32_S4
  · exact s32_S5
  · exact s32_S6
  · exact s32_S7
  · exact s32_S8
  · exact s32_S9
  · exact s32_S10
  · exact s32_S11
  · exact s32_S12
  · exact s32_S13
  · exact s32_S14
  · exact s32_S15
  · exact s32_S16
  · exact s32_S17
  · exact s32_S18
  · exact s32_S19
noncomputable def s32_cT : BTree (Nat × List (Nat × Nat × Nat)) := TN (TN (TN (
  TL [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(0,0,1)]),(4,[]),(0,[(0,0,1),(0,4,2)]),(0,[(0,1,2),(3,4,0)])]) (
  TL [(0,[(0,2,3),(3,4,0)]),(13,[(1,0,1),(2,4,3)]),(14,[(1,0,1),(2,4,3)]),(0,[(0,1,2),(0,4,3)]),(0,[(0,1,2),(0,4,3),(2,0,5)]),(0,[(0,2,3),(3,4,1)]),(0,[(0,1,2),(0,1,3)]),(17,[])])) (TN (
  TL [(0,[(0,0,1),(0,0,2),(0,1,2)]),(10,[]),(11,[]),(0,[(0,0,1),(0,1,2)]),(12,[(1,0,1)]),(13,[]),(13,[(1,0,1)]),(14,[])]) (
  TL [(1,[(0,2,3),(3,4,1)]),(1,[(0,1,2),(0,1,3)]),(1,[(0,1,2),(0,1,3),(0,2,3)])]))) (TN (TN (
  TL [(5,[]),(0,[(0,0,2),(0,4,3),(3,5,1)]),(6,[]),(0,[(0,0,3),(3,4,1)]),(7,[]),(8,[]),(0,[(0,0,1),(0,0,2)]),(9,[])]) (
  TL [(0,[(0,1,2),(0,1,3),(0,2,3)]),(12,[]),(18,[]),(19,[]),(12,[(1,0,2),(1,1,2)]),(12,[(1,0,2),(2,4,1)]),(12,[(1,0,2)]),(1,[(0,1,2),(0,4,3)])])) (
  TL [(14,[(1,0,1)]),(15,[]),(0,[(0,1,2)]),(12,[(1,0,1),(1,0,2),(1,1,2)]),(16,[]),(12,[(1,0,1),(1,1,2)]),(1,[(0,1,2)]),(12,[(1,0,1),(1,4,2)])]))
noncomputable def s32_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s32_cT.get (0,[]) i
noncomputable def s32_cutAt (i : Nat) : CutV := mkCutF true s32_zAt (s32_cAt i)
noncomputable def s32_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s32_permAt : Nat → List Nat
  | 0 => []
  | 1 => [3]
  | 2 => [2]
  | 3 => [3,2]
  | 4 => [2,3]
  | 5 => [2,3,2]
  | 6 => [0]
  | 7 => [0,2]
  | 8 => [0,3,2]
  | 9 => [0,2,3]
  | 10 => [0,2,3,2]
  | _ => []
noncomputable def s32_t : FTabs := ⟨51, s32_cutAt, [(3,8),(13,8192),(21,2097152),(25,33554432),(14,16384),(22,4194304),(7,128),(28,0x10000000),(11,2048),(19,524288),(26,67108864)], 0, s32_kwAt, 11, s32_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s32_W : FTabsP true s32_R s32_T s32_t :=
  ⟨cutsGoodF s32_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s32_T (s32_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s32_T (s32_permAt j)) 11 0 = true) i (Nat.zero_le i) hi⟩
def s32_st3 (_ : Nat) : List Nat := []
theorem s32_I3 : LevelNF true s32_T 3 0 s32_st3 := by intro j hj; omega
noncomputable def s32_stT4 : BTree (Nat × Nat) := 
  TL [(0xe90e80020010e7,0)]
noncomputable def s32_st4 (i : Nat) : List Nat := getW swAt (s32_stT4.get (0,0) i)
noncomputable def s32_hT4 : BTree (List Nat) := 
  TL [[]]
noncomputable def s32_h4 (i : Nat) : List Nat := s32_hT4.get [] i
noncomputable def s32_chk4 (j : Nat) : Bool := stOKF true s32_T s32_t 3 0 s32_st3 (s32_st4 j) (s32_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s32_C4 : sp s32_chk4 1 0 := span_ok (by decide +kernel)
theorem s32_I4 : LevelNF true s32_T 4 1 s32_st4 := levelStepF s32_B s32_W s32_I3 s32_C4
noncomputable def s32_stT5 : BTree (Nat × Nat) := 
  TL [(0xa00c0020010ea,25),(0xe80ec0eb002001,25),(0xa0ee0ed00300c,25),(0x30e80020010e7,25),(0xa0030020010ef,25),(0xe90e800c002001,240)]
noncomputable def s32_st5 (i : Nat) : List Nat := getW swAt (s32_stT5.get (0,0) i)
noncomputable def s32_hT5 : BTree (List Nat) := 
  TL [[10],[0x6011003],[0x1c00d006],[6,10242318],[0x25002001],[0x901202900600e,0x2716c2809c6309,10242827]]
noncomputable def s32_h5 (i : Nat) : List Nat := s32_hT5.get [] i
noncomputable def s32_chk5 (j : Nat) : Bool := stOKF true s32_T s32_t 4 1 s32_st4 (s32_st5 j) (s32_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s32_C5 : sp s32_chk5 6 0 := span_ok (by decide +kernel)
theorem s32_I5 : LevelNF true s32_T 5 6 s32_st5 := levelStepF s32_B s32_W s32_I4 s32_C5
noncomputable def s32_stT6 : BTree (Nat × Nat) := TN (TN (
  TL [(0x300c0f1002001,102410),(0x300c0020010f2,102410),(0x30ec0eb002001,102410),(0xe800c0eb002001,102410),(0xee0030e800c001,102410),(0xf30030e8002001,102410),(0x300c0020010e7,102410),(0xf00030020010e7,102410)]) (
  TL [(0xf00e90e8002001,0)])) (
  TL [(0xa0030020010e7,25),(0x30f400c002001,102410),(0x300c0020010f5,102410),(0xe90e800c002001,102410),(0xf00030020f6001,102410),(0xee0ed003002001,102410),(0x30e80020010f7,102410),(0x1900a0f8003001,0)])
noncomputable def s32_st6 (i : Nat) : List Nat := getW swAt (s32_stT6.get (0,0) i)
noncomputable def s32_hT6 : BTree (List Nat) := TN (TN (
  TL [[0x9008007001002,10249230],[0xe00d00c003009],[0x101000700f00b006,13,10264850],[0x100b006004014003,18,10264848],[0x100201001d00d006,30,10287617],[0x100e02000800600b,19],[0x2100e002001],[0x2200300b009]]) (
  TL [[0x103302901501200e,22,10355008]])) (
  TL [[0x100600d003002001,0x2302200b009,0x275623409d508c],[0x100102400e00d003,0x13012010002004,10332939],[0x101002600300d00e,77842],[0x101202802700900d,0xb01300e,0x2758c3009d6b0b,10354964],[0x100d01d00e006003,18],[0x2d00401a003006,10287616],[0x2e02c002006004],[0x1000e00d004]])
noncomputable def s32_h6 (i : Nat) : List Nat := s32_hT6.get [] i
noncomputable def s32_chk6 (j : Nat) : Bool := stOKF true s32_T s32_t 5 6 s32_st5 (s32_st6 j) (s32_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s32_C6 : sp s32_chk6 17 0 := span_ok (by decide +kernel)
theorem s32_I6 : LevelNF true s32_T 6 17 s32_st6 := levelStepF s32_B s32_W s32_I5 s32_C6
noncomputable def s32_stT7 : BTree (Nat × Nat) := TN (
  TL [(0x300c0eb002001,102410),(0xa0030eb002001,25),(0xa0030020010f9,25),(0x30e800c002001,102410),(0xa0030020f6001,25),(0xa0030020010fa,25),(0xa0030020010fb,25),(0xa0020010fc0dd,25)]) (
  TL [(0x30020010fd0dd,102410),(0xf00030020010dd,102410),(0xed0030e8002001,102410),(0xa0ed003002001,25),(0xa0030f4002001,25),(0xa0030020010f5,25),(0xa0e90e8002001,25)])
noncomputable def s32_st7 (i : Nat) : List Nat := getW swAt (s32_stT7.get (0,0) i)
noncomputable def s32_hT7 : BTree (List Nat) := TN (
  TL [[0x1006002001004003,0x101200900b005015,19,0x2730f3409c48cd,0x2732f3809c50ce,0x274034409cf8d0,0x275634c09d50d2],[0x101300601200d005,0x100901000b003004,14],[0x100b00500d004003,0x1200e009010],[0x101b01a00b015006,0x100200101700d003,0x1300e01001f004,0x276a71c09dd9c2,0x278072c09c488b,0x27b2b2c09e728b,0x275423009f230b,0x27d834409d608d,0x27f4f440004811,0x28083500a010d3],[0x100100600400d003,0x100e00b01000201a,0x13012009,10512462],[0x100100301000d004,0x1300e009],[0x100400d009003006,0x1200e00b002],[0x100101301200600d,0x1d002015]]) (
  TL [[0x100300401d006012,0x102b00901000100b,0x1300e00d002],[0x100900600401200e,0x100202c00b01001a,86029,10512832],[0x100b01001300600d,0x100e02f01a02c01b,18,0x283061809dd9c0,0x2846e2009e0188],[0x100b00601000d003,0x100400201301b001,0x900e02c],[0x103002401000e00d,0x2004001003,0x286880409f6140,10580485],[0x101201000600e00d,0x1026002004001003,49,10467653],[0x101601301200e00d,0xb018009032027,0x28724380a01140]])
noncomputable def s32_h7 (i : Nat) : List Nat := s32_hT7.get [] i
noncomputable def s32_chk7 (j : Nat) : Bool := stOKF true s32_T s32_t 6 17 s32_st6 (s32_st7 j) (s32_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s32_C7 : sp s32_chk7 15 0 := span_ok (by decide +kernel)
theorem s32_I7 : LevelNF true s32_T 7 15 s32_st7 := levelStepF s32_B s32_W s32_I6 s32_C7
noncomputable def s32_stT8 : BTree (Nat × Nat) := 
  TL [(0xa00300c002001,25),(0xa0030020010dd,25),(0xa0030e8002001,25)]
noncomputable def s32_st8 (i : Nat) : List Nat := getW swAt (s32_stT8.get (0,0) i)
noncomputable def s32_hT8 : BTree (List Nat) := 
  TL [[0x1017015003002001,0x18016019,0x272832409c4849,0x271612809cfbc9,0x2742f2809cb0ca,0x272e32c09c604b,0x275413009d13cb,0x275c13809d584d],[0x1015004013012002,0x101601a00101d00d,172056,0x273eb0009da9c0,0x27a8f0c09e00c3,0x27aaf1009e08c4,0x27c2d1c09eb386,0x27d813809f1348],[0x101301201001500d,0x100200101601f01b,172056,0x27ee50409d5140,0x278ce040a01181,0x27fa51409fa344,0x2780e140a04185,0x281a32c09f7b48,0x28463340a0dbcb,10561742]]
noncomputable def s32_h8 (i : Nat) : List Nat := s32_hT8.get [] i
noncomputable def s32_chk8 (j : Nat) : Bool := stOKF true s32_T s32_t 7 15 s32_st7 (s32_st8 j) (s32_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s32_C8 : sp s32_chk8 3 0 := span_ok (by decide +kernel)
theorem s32_I8 : LevelNF true s32_T 8 3 s32_st8 := levelStepF s32_B s32_W s32_I7 s32_C8
noncomputable def s32_stT9 : BTree (Nat × Nat) := 
  TL [(0x1900a003002001,0)]
noncomputable def s32_st9 (i : Nat) : List Nat := getW swAt (s32_stT9.get (0,0) i)
noncomputable def s32_hT9 : BTree (List Nat) := 
  TL [[0x1801602a002001,0x2734d0409c4940,0x2738d0c09cdb42,0x272cd1409ca344,0x273e11c09cbb46,0x274612409d0048]]
noncomputable def s32_h9 (i : Nat) : List Nat := s32_hT9.get [] i
noncomputable def s32_chk9 (j : Nat) : Bool := stOKF true s32_T s32_t 8 3 s32_st8 (s32_st9 j) (s32_h9 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s32_C9 : sp s32_chk9 1 0 := span_ok (by decide +kernel)
theorem s32_I9 : LevelNF true s32_T 9 1 s32_st9 := levelStepF s32_B s32_W s32_I8 s32_C9
theorem s32_L : LowN true s32_R s32_T 10 := lowSearchF s32_B s32_I9 (by omega) (by decide +kernel)

def s14_T : Nat := 0xe8a8e8a8e8a8e8a8
def s14_R : List Nat := [0, 1, 2, 3]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
theorem s14_S0 : SliceN true s14_R s14_T (0xff00ff00ff00ff00,4,[0, 1, 2]) := mkSlice (w:=8) s14_B s11_B s11_L (by decide +kernel)
def s14_zAt : Nat → SliceD
  | 0 => (0xff00ff00ff00ff00,4,[0,1,2])
  | _ => (0,0,[])
theorem s14_Y : ∀ i < 1, SliceN true s14_R s14_T (s14_zAt i) := by
  intro i hi; interval_cases i
  · exact s14_S0
noncomputable def s14_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s14_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s14_cT.get (0,[]) i
noncomputable def s14_cutAt (i : Nat) : CutV := mkCutF true s14_zAt (s14_cAt i)
noncomputable def s14_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s14_permAt (_ : Nat) : List Nat := []
noncomputable def s14_t : FTabs := ⟨1, s14_cutAt, [(3,8),(5,32),(14,16384),(11,2048),(13,8192)], 0, s14_kwAt, 0, s14_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s14_W : FTabsP true s14_R s14_T s14_t :=
  ⟨cutsGoodF s14_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s14_T (s14_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s14_T (s14_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s14_st3 (_ : Nat) : List Nat := []
theorem s14_I3 : LevelNF true s14_T 3 0 s14_st3 := by intro j hj; omega
noncomputable def s14_stT4 : BTree (Nat × Nat) := 
  TL [(0xa003002001,0)]
noncomputable def s14_st4 (i : Nat) : List Nat := getW swAt (s14_stT4.get (0,0) i)
noncomputable def s14_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s14_h4 (i : Nat) : List Nat := s14_hT4.get [] i
noncomputable def s14_chk4 (j : Nat) : Bool := stOKF true s14_T s14_t 3 0 s14_st3 (s14_st4 j) (s14_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s14_C4 : sp s14_chk4 1 0 := span_ok (by decide +kernel)
theorem s14_I4 : LevelNF true s14_T 4 1 s14_st4 := levelStepF s14_B s14_W s14_I3 s14_C4
theorem s14_L : LowN true s14_R s14_T 5 := lowSearchF s14_B s14_I4 (by omega) (by decide +kernel)

def s33_T : Nat := 0xfeeaeee8feeaeee8
def s33_R : List Nat := [0, 1, 2, 3, 4]
def s33_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
theorem s33_S0 : SliceN true s33_R s33_T (0x3333333333333333,6,[0, 2, 3, 4]) := mkSlice (w:=0) s33_B s21_B s21_L (by decide +kernel)
theorem s33_S1 : SliceN true s33_R s33_T (0x5555555555555555,5,[1, 2, 3, 4]) := mkSlice (w:=0) s33_B s14_B s14_L (by decide +kernel)
theorem s33_S2 : SliceN true s33_R s33_T (0xf0f0f0f0f0f0f0f,5,[0, 1, 3, 4]) := mkSlice (w:=0) s33_B s10_B s10_L (by decide +kernel)
theorem s33_S3 : SliceN true s33_R s33_T (0xf0f00000f0f,4,[0, 1, 3]) := mkSlice (w:=0) s33_B s11_B s11_L (by decide +kernel)
theorem s33_S4 : SliceN true s33_R s33_T (0xff00ff00ff00ff,5,[0, 1, 2, 4]) := mkSlice (w:=0) s33_B s10_B s10_L (by decide +kernel)
theorem s33_S5 : SliceN true s33_R s33_T (0xffff0000ffff0000,5,[0, 1, 2, 3]) := mkSlice (w:=16) s33_B s24_B s24_L (by decide +kernel)
theorem s33_S6 : SliceN true s33_R s33_T (0x5555000055550000,4,[1, 2, 3]) := mkSlice (w:=16) s33_B s11_B s11_L (by decide +kernel)
def s33_zAt : Nat → SliceD
  | 0 => (0x3333333333333333,6,[0,2,3,4])
  | 1 => (0x5555555555555555,5,[1,2,3,4])
  | 2 => (0xf0f0f0f0f0f0f0f,5,[0,1,3,4])
  | 3 => (0xf0f00000f0f,4,[0,1,3])
  | 4 => (0xff00ff00ff00ff,5,[0,1,2,4])
  | 5 => (0xffff0000ffff0000,5,[0,1,2,3])
  | 6 => (0x5555000055550000,4,[1,2,3])
  | _ => (0,0,[])
theorem s33_Y : ∀ i < 7, SliceN true s33_R s33_T (s33_zAt i) := by
  intro i hi; interval_cases i
  · exact s33_S0
  · exact s33_S1
  · exact s33_S2
  · exact s33_S3
  · exact s33_S4
  · exact s33_S5
  · exact s33_S6
noncomputable def s33_cT : BTree (Nat × List (Nat × Nat × Nat)) := TN (
  TL [(0,[]),(1,[]),(0,[(1,0,1)]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]) (
  TL [(0,[(1,1,2)])])
noncomputable def s33_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s33_cT.get (0,[]) i
noncomputable def s33_cutAt (i : Nat) : CutV := mkCutF true s33_zAt (s33_cAt i)
noncomputable def s33_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s33_permAt : Nat → List Nat
  | 0 => []
  | 1 => [2]
  | _ => []
noncomputable def s33_t : FTabs := ⟨9, s33_cutAt, [(3,8),(5,32),(17,131072),(28,0x10000000),(9,512),(6,64),(10,1024),(22,4194304),(21,2097152),(26,67108864),(13,8192),(19,524288)], 0, s33_kwAt, 2, s33_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s33_W : FTabsP true s33_R s33_T s33_t :=
  ⟨cutsGoodF s33_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s33_T (s33_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s33_T (s33_permAt j)) 2 0 = true) i (Nat.zero_le i) hi⟩
def s33_st3 (_ : Nat) : List Nat := []
theorem s33_I3 : LevelNF true s33_T 3 0 s33_st3 := by intro j hj; omega
noncomputable def s33_stT4 : BTree (Nat × Nat) := 
  TL [(0x1900a0030010fe,0)]
noncomputable def s33_st4 (i : Nat) : List Nat := getW swAt (s33_stT4.get (0,0) i)
noncomputable def s33_hT4 : BTree (List Nat) := 
  TL [[]]
noncomputable def s33_h4 (i : Nat) : List Nat := s33_hT4.get [] i
noncomputable def s33_chk4 (j : Nat) : Bool := stOKF true s33_T s33_t 3 0 s33_st3 (s33_st4 j) (s33_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s33_C4 : sp s33_chk4 1 0 := span_ok (by decide +kernel)
theorem s33_I4 : LevelNF true s33_T 4 1 s33_st4 := levelStepF s33_B s33_W s33_I3 s33_C4
noncomputable def s33_stT5 : BTree (Nat × Nat) := 
  TL [(0x6008003002001,25),(0xf00a003002001,25),(0xa00300200101c,25),(0xa0030020010ff,25)]
noncomputable def s33_st5 (i : Nat) : List Nat := getW swAt (s33_stT5.get (0,0) i)
noncomputable def s33_hT5 : BTree (List Nat) := 
  TL [[83894276],[0x7005001,10243079],[],[]]
noncomputable def s33_h5 (i : Nat) : List Nat := s33_hT5.get [] i
noncomputable def s33_chk5 (j : Nat) : Bool := stOKF true s33_T s33_t 4 1 s33_st4 (s33_st5 j) (s33_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s33_C5 : sp s33_chk5 4 0 := span_ok (by decide +kernel)
theorem s33_I5 : LevelNF true s33_T 5 4 s33_st5 := levelStepF s33_B s33_W s33_I4 s33_C5
noncomputable def s33_stT6 : BTree (Nat × Nat) := 
  TL [(0xa014003002001,25),(0x600a003002001,25)]
noncomputable def s33_st6 (i : Nat) : List Nat := getW swAt (s33_stT6.get (0,0) i)
noncomputable def s33_hT6 : BTree (List Nat) := 
  TL [[0x1001005004002003,32774,0x271673009c51ca,10250956],[0x1002005006009004,1,0x271260809c5181,0x271ee0c09c5983]]
noncomputable def s33_h6 (i : Nat) : List Nat := s33_hT6.get [] i
noncomputable def s33_chk6 (j : Nat) : Bool := stOKF true s33_T s33_t 5 4 s33_st5 (s33_st6 j) (s33_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s33_C6 : sp s33_chk6 2 0 := span_ok (by decide +kernel)
theorem s33_I6 : LevelNF true s33_T 6 2 s33_st6 := levelStepF s33_B s33_W s33_I5 s33_C6
noncomputable def s33_stT7 : BTree (Nat × Nat) := 
  TL [(0x1900a003002001,0)]
noncomputable def s33_st7 (i : Nat) : List Nat := getW swAt (s33_stT7.get (0,0) i)
noncomputable def s33_hT7 : BTree (List Nat) := 
  TL [[0x1006005004002001,7,0x271450809c4941,10246471]]
noncomputable def s33_h7 (i : Nat) : List Nat := s33_hT7.get [] i
noncomputable def s33_chk7 (j : Nat) : Bool := stOKF true s33_T s33_t 6 2 s33_st6 (s33_st7 j) (s33_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s33_C7 : sp s33_chk7 1 0 := span_ok (by decide +kernel)
theorem s33_I7 : LevelNF true s33_T 7 1 s33_st7 := levelStepF s33_B s33_W s33_I6 s33_C7
theorem s33_L : LowN true s33_R s33_T 8 := lowSearchF s33_B s33_I7 (by omega) (by decide +kernel)

def s22_T : Nat := 0xfefefeeafefefeea
def s22_R : List Nat := [0, 1, 2, 3, 4]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10),(4,2,18)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
theorem s22_S0 : SliceN true s22_R s22_T (0x5555555555555555,5,[1, 2, 3, 4]) := mkSlice (w:=0) s22_B s23_B s23_L (by decide +kernel)
def s22_zAt : Nat → SliceD
  | 0 => (0x5555555555555555,5,[1,2,3,4])
  | _ => (0,0,[])
theorem s22_Y : ∀ i < 1, SliceN true s22_R s22_T (s22_zAt i) := by
  intro i hi; interval_cases i
  · exact s22_S0
noncomputable def s22_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s22_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s22_cT.get (0,[]) i
noncomputable def s22_cutAt (i : Nat) : CutV := mkCutF true s22_zAt (s22_cAt i)
noncomputable def s22_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s22_permAt (_ : Nat) : List Nat := []
noncomputable def s22_t : FTabs := ⟨1, s22_cutAt, [(6,64),(1,2),(10,1024),(18,262144),(12,4096),(20,1048576),(3,8),(5,32),(9,512),(17,131072)], 0, s22_kwAt, 0, s22_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s22_W : FTabsP true s22_R s22_T s22_t :=
  ⟨cutsGoodF s22_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s22_T (s22_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s22_T (s22_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s22_st4 (_ : Nat) : List Nat := []
theorem s22_I4 : LevelNF true s22_T 4 0 s22_st4 := by intro j hj; omega
noncomputable def s22_stT5 : BTree (Nat × Nat) := 
  TL [(0x1900a003002001,0)]
noncomputable def s22_st5 (i : Nat) : List Nat := getW swAt (s22_stT5.get (0,0) i)
noncomputable def s22_hT5 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s22_h5 (i : Nat) : List Nat := s22_hT5.get [] i
noncomputable def s22_chk5 (j : Nat) : Bool := stOKF true s22_T s22_t 4 0 s22_st4 (s22_st5 j) (s22_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s22_C5 : sp s22_chk5 1 0 := span_ok (by decide +kernel)
theorem s22_I5 : LevelNF true s22_T 5 1 s22_st5 := levelStepF s22_B s22_W s22_I4 s22_C5
theorem s22_L : LowN true s22_R s22_T 6 := lowSearchF s22_B s22_I5 (by omega) (by decide +kernel)

def s1_T : Nat := 0xe8a8e888e8a8e888
def s1_R : List Nat := [0, 1, 2, 3, 4]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13),(4,5,21)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
theorem s1_S0 : SliceN true s1_R s1_T (0xf0f0f0f0f0f0f0f0,5,[0, 1, 3, 4]) := mkSlice (w:=4) s1_B s10_B s10_L (by decide +kernel)
theorem s1_S1 : SliceN true s1_R s1_T (0xff000000ff00,4,[0, 1, 2]) := mkSlice (w:=8) s1_B s11_B s11_L (by decide +kernel)
theorem s1_S2 : SliceN true s1_R s1_T (0xffff0000ffff0000,5,[0, 1, 2, 3]) := mkSlice (w:=16) s1_B s14_B s14_L (by decide +kernel)
def s1_zAt : Nat → SliceD
  | 0 => (0xf0f0f0f0f0f0f0f0,5,[0,1,3,4])
  | 1 => (0xff000000ff00,4,[0,1,2])
  | 2 => (0xffff0000ffff0000,5,[0,1,2,3])
  | _ => (0,0,[])
theorem s1_Y : ∀ i < 3, SliceN true s1_R s1_T (s1_zAt i) := by
  intro i hi; interval_cases i
  · exact s1_S0
  · exact s1_S1
  · exact s1_S2
noncomputable def s1_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[]),(1,[]),(2,[])]
noncomputable def s1_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s1_cT.get (0,[]) i
noncomputable def s1_cutAt (i : Nat) : CutV := mkCutF true s1_zAt (s1_cAt i)
noncomputable def s1_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s1_permAt : Nat → List Nat
  | 0 => []
  | _ => []
noncomputable def s1_t : FTabs := ⟨3, s1_cutAt, [(3,8),(13,8192),(21,2097152),(14,16384),(19,524288),(7,128),(11,2048),(30,0x40000000)], 0, s1_kwAt, 1, s1_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s1_W : FTabsP true s1_R s1_T s1_t :=
  ⟨cutsGoodF s1_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s1_T (s1_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s1_T (s1_permAt j)) 1 0 = true) i (Nat.zero_le i) hi⟩
def s1_st3 (_ : Nat) : List Nat := []
theorem s1_I3 : LevelNF true s1_T 3 0 s1_st3 := by intro j hj; omega
noncomputable def s1_stT4 : BTree (Nat × Nat) := 
  TL [(0x1900a00200106d,0),(0x19003002001100,0),(0x1900a0eb002001,0),(0x190030ec002001,0)]
noncomputable def s1_st4 (i : Nat) : List Nat := getW swAt (s1_stT4.get (0,0) i)
noncomputable def s1_hT4 : BTree (List Nat) := 
  TL [[],[],[],[]]
noncomputable def s1_h4 (i : Nat) : List Nat := s1_hT4.get [] i
noncomputable def s1_chk4 (j : Nat) : Bool := stOKF true s1_T s1_t 3 0 s1_st3 (s1_st4 j) (s1_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s1_C4 : sp s1_chk4 4 0 := span_ok (by decide +kernel)
theorem s1_I4 : LevelNF true s1_T 4 4 s1_st4 := levelStepF s1_B s1_W s1_I3 s1_C4
noncomputable def s1_stT5 : BTree (Nat × Nat) := 
  TL [(0xa003002001040,25),(0xa00300c002001,25),(0xa003002001101,25),(0xa0030020010e6,25)]
noncomputable def s1_st5 (i : Nat) : List Nat := getW swAt (s1_stT5.get (0,0) i)
noncomputable def s1_hT5 : BTree (List Nat) := 
  TL [[50335746,0x271500c09c4c02],[50335746,0x271842809c5909],[12290],[8195]]
noncomputable def s1_h5 (i : Nat) : List Nat := s1_hT5.get [] i
noncomputable def s1_chk5 (j : Nat) : Bool := stOKF true s1_T s1_t 4 4 s1_st4 (s1_st5 j) (s1_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s1_C5 : sp s1_chk5 4 0 := span_ok (by decide +kernel)
theorem s1_I5 : LevelNF true s1_T 5 4 s1_st5 := levelStepF s1_B s1_W s1_I4 s1_C5
noncomputable def s1_stT6 : BTree (Nat × Nat) := 
  TL [(0x1900a003002001,0)]
noncomputable def s1_st6 (i : Nat) : List Nat := getW swAt (s1_stT6.get (0,0) i)
noncomputable def s1_hT6 : BTree (List Nat) := 
  TL [[50335746,0x271450009c4840,0x2718d0009c5a40]]
noncomputable def s1_h6 (i : Nat) : List Nat := s1_hT6.get [] i
noncomputable def s1_chk6 (j : Nat) : Bool := stOKF true s1_T s1_t 5 4 s1_st5 (s1_st6 j) (s1_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s1_C6 : sp s1_chk6 1 0 := span_ok (by decide +kernel)
theorem s1_I6 : LevelNF true s1_T 6 1 s1_st6 := levelStepF s1_B s1_W s1_I5 s1_C6
theorem s1_L : LowN true s1_R s1_T 7 := lowSearchF s1_B s1_I6 (by omega) (by decide +kernel)

def s0_T : Nat := 0xfeeaeee8fee8e8c0
def s0_R : List Nat := [0, 1, 2, 3, 4, 5]
def s0_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,3,11),(4,3,19),(5,3,35)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
theorem s0_S0 : SliceN true s0_R s0_T (0xaaaaaaaaaaaaaaaa,10,[1, 2, 3, 4, 5]) := mkSlice (w:=1) s0_B s15_B s15_L (by decide +kernel)
theorem s0_S1 : SliceN true s0_R s0_T (0xf0f0f0f0f0f0f0f,10,[0, 1, 3, 4, 5]) := mkSlice (w:=0) s0_B s25_B s25_L (by decide +kernel)
theorem s0_S2 : SliceN true s0_R s0_T (0x3333333333333333,9,[0, 2, 3, 4, 5]) := mkSlice (w:=0) s0_B s18_B s18_L (by decide +kernel)
theorem s0_S3 : SliceN true s0_R s0_T (0xff00ff00ff00ff,8,[0, 1, 2, 4, 5]) := mkSlice (w:=0) s0_B s28_B s28_L (by decide +kernel)
theorem s0_S4 : SliceN true s0_R s0_T (0xff00ff00ff00ff00,8,[0, 1, 2, 4, 5]) := mkSlice (w:=8) s0_B s29_B s29_L (by decide +kernel)
theorem s0_S5 : SliceN true s0_R s0_T (0xffff0000ffff,8,[1, 0, 2, 3, 5]) := mkSlice (w:=0) s0_B s30_B s30_L (by decide +kernel)
theorem s0_S6 : SliceN true s0_R s0_T (0xffff0000ffff0000,8,[0, 1, 2, 3, 5]) := mkSlice (w:=16) s0_B s31_B s31_L (by decide +kernel)
theorem s0_S7 : SliceN true s0_R s0_T (0xffffffff,10,[1, 2, 0, 3, 4]) := mkSlice (w:=0) s0_B s32_B s32_L (by decide +kernel)
theorem s0_S8 : SliceN true s0_R s0_T (0xffffffff00000000,8,[0, 1, 2, 3, 4]) := mkSlice (w:=32) s0_B s33_B s33_L (by decide +kernel)
theorem s0_S9 : SliceN true s0_R s0_T (0x33333333,7,[0, 2, 3, 4]) := mkSlice (w:=0) s0_B s20_B s20_L (by decide +kernel)
theorem s0_S10 : SliceN true s0_R s0_T (0xff00ff00,7,[0, 1, 2, 4]) := mkSlice (w:=8) s0_B s16_B s16_L (by decide +kernel)
theorem s0_S11 : SliceN true s0_R s0_T (0xaa00aa00aa00aa,7,[1, 2, 4, 5]) := mkSlice (w:=1) s0_B s16_B s16_L (by decide +kernel)
theorem s0_S12 : SliceN true s0_R s0_T (0xf0f00000f0f,7,[0, 1, 3, 5]) := mkSlice (w:=0) s0_B s20_B s20_L (by decide +kernel)
theorem s0_S13 : SliceN true s0_R s0_T (0x2222222222222222,7,[2, 3, 4, 5]) := mkSlice (w:=1) s0_B s16_B s16_L (by decide +kernel)
theorem s0_S14 : SliceN true s0_R s0_T (0xffff0000,7,[0, 1, 2, 3]) := mkSlice (w:=16) s0_B s16_B s16_L (by decide +kernel)
theorem s0_S15 : SliceN true s0_R s0_T (0xaaaa0000aaaa,7,[1, 2, 3, 5]) := mkSlice (w:=1) s0_B s16_B s16_L (by decide +kernel)
theorem s0_S16 : SliceN true s0_R s0_T (0x33003300330033,5,[0, 2, 4, 5]) := mkSlice (w:=0) s0_B s19_B s19_L (by decide +kernel)
theorem s0_S17 : SliceN true s0_R s0_T (0xcccccccccccccccc,6,[2, 0, 3, 4, 5]) := mkSlice (w:=2) s0_B s22_B s22_L (by decide +kernel)
theorem s0_S18 : SliceN true s0_R s0_T (0x5555555555555555,7,[1, 2, 3, 4, 5]) := mkSlice (w:=0) s0_B s1_B s1_L (by decide +kernel)
theorem s0_S19 : SliceN true s0_R s0_T (0x3300330033003300,5,[0, 2, 4, 5]) := mkSlice (w:=8) s0_B s10_B s10_L (by decide +kernel)
def s0_zAt : Nat → SliceD
  | 0 => (0xaaaaaaaaaaaaaaaa,10,[1,2,3,4,5])
  | 1 => (0xf0f0f0f0f0f0f0f,10,[0,1,3,4,5])
  | 2 => (0x3333333333333333,9,[0,2,3,4,5])
  | 3 => (0xff00ff00ff00ff,8,[0,1,2,4,5])
  | 4 => (0xff00ff00ff00ff00,8,[0,1,2,4,5])
  | 5 => (0xffff0000ffff,8,[1,0,2,3,5])
  | 6 => (0xffff0000ffff0000,8,[0,1,2,3,5])
  | 7 => (0xffffffff,10,[1,2,0,3,4])
  | 8 => (0xffffffff00000000,8,[0,1,2,3,4])
  | 9 => (0x33333333,7,[0,2,3,4])
  | 10 => (0xff00ff00,7,[0,1,2,4])
  | 11 => (0xaa00aa00aa00aa,7,[1,2,4,5])
  | 12 => (0xf0f00000f0f,7,[0,1,3,5])
  | 13 => (0x2222222222222222,7,[2,3,4,5])
  | 14 => (0xffff0000,7,[0,1,2,3])
  | 15 => (0xaaaa0000aaaa,7,[1,2,3,5])
  | 16 => (0x33003300330033,5,[0,2,4,5])
  | 17 => (0xcccccccccccccccc,6,[2,0,3,4,5])
  | 18 => (0x5555555555555555,7,[1,2,3,4,5])
  | 19 => (0x3300330033003300,5,[0,2,4,5])
  | _ => (0,0,[])
theorem s0_Y : ∀ i < 20, SliceN true s0_R s0_T (s0_zAt i) := by
  intro i hi; interval_cases i
  · exact s0_S0
  · exact s0_S1
  · exact s0_S2
  · exact s0_S3
  · exact s0_S4
  · exact s0_S5
  · exact s0_S6
  · exact s0_S7
  · exact s0_S8
  · exact s0_S9
  · exact s0_S10
  · exact s0_S11
  · exact s0_S12
  · exact s0_S13
  · exact s0_S14
  · exact s0_S15
  · exact s0_S16
  · exact s0_S17
  · exact s0_S18
  · exact s0_S19
noncomputable def s0_cT : BTree (Nat × List (Nat × Nat × Nat)) := TN (TN (TN (
  TL [(0,[]),(1,[]),(2,[]),(0,[(1,0,2)]),(3,[]),(4,[]),(1,[(1,1,2)]),(5,[])]) (
  TL [(1,[(2,2,3)])])) (
  TL [(12,[]),(13,[]),(0,[(1,0,3)]),(1,[(1,1,3)]),(14,[]),(15,[]),(7,[(3,0,4)]),(16,[])])) (TN (
  TL [(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(1,[(3,1,2)]),(7,[(3,0,3)])]) (
  TL [(17,[]),(7,[(0,3,4)]),(0,[(1,2,3)]),(1,[(1,2,3)]),(18,[]),(19,[]),(1,[(1,2,3),(2,5,1)]),(1,[(2,2,3),(1,5,1)])]))
noncomputable def s0_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s0_cT.get (0,[]) i
noncomputable def s0_cutAt (i : Nat) : CutV := mkCutF true s0_zAt (s0_cAt i)
noncomputable def s0_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s0_permAt : Nat → List Nat
  | 0 => []
  | _ => []
noncomputable def s0_t : FTabs := ⟨33, s0_cutAt, [(6,64),(11,2048),(19,524288),(35,0x800000000),(13,8192),(25,33554432),(21,2097152),(26,67108864),(37,0x2000000000),(7,128),(41,0x20000000000),(49,0x2000000000000),(42,0x40000000000),(28,0x10000000),(14,16384),(22,4194304),(60,0x1000000000000000),(58,0x400000000000000),(54,0x40000000000000)], 0, s0_kwAt, 1, s0_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_W : FTabsP true s0_R s0_T s0_t :=
  ⟨cutsGoodF s0_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s0_T (s0_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s0_T (s0_permAt j)) 1 0 = true) i (Nat.zero_le i) hi⟩
def s0_st8 (_ : Nat) : List Nat := []
theorem s0_I8 : LevelNF true s0_T 8 0 s0_st8 := by intro j hj; omega
noncomputable def s0_stT9 : BTree (Nat × Nat) := 
  TL [(0x10200a003002001,1060889),(0x1900a003002001,260),(0xa003002001083,1060889),(0xa003105002001,1060889),(0xa003106002001,1060889)]
noncomputable def s0_st9 (i : Nat) : List Nat := getW swAt (s0_stT9.get (0,0) i)
noncomputable def s0_hT9 : BTree (List Nat) := 
  TL [[0x101801100e008005,0xb00a019],[0x1100e00b008005],[0x100d01e019009006,0x200101d01f],[0x101801500e009005,0x20002019],[0x1601100d008006]]
noncomputable def s0_h9 (i : Nat) : List Nat := s0_hT9.get [] i
noncomputable def s0_chk9 (j : Nat) : Bool := stOKF true s0_T s0_t 8 0 s0_st8 (s0_st9 j) (s0_h9 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C9 : sp s0_chk9 5 0 := span_ok (by decide +kernel)
theorem s0_I9 : LevelNF true s0_T 9 5 s0_st9 := levelStepF s0_B s0_W s0_I8 s0_C9
noncomputable def s0_stT10 : BTree (Nat × Nat) := 
  TL [(0x500a003002001,1060889),(0xa003002001107,1060889),(0x1900a003002001,1060895),(0xa003002001108,1060889),(0xa0f0003002001,1060889),(0x1900a003002001,1060881),(0xa003002001109,1060889),(0xa00300200110a,1060889)]
noncomputable def s0_st10 (i : Nat) : List Nat := getW swAt (s0_stT10.get (0,0) i)
noncomputable def s0_hT10 : BTree (List Nat) := 
  TL [[0x1007005004006003,0x100b00a009008002,53260],[0x100c00f00e003005,0x100a00b008009001,16],[0x1014013008003009,0x100201501201100c,0xb00a006005],[0x100c016011003008,0x100b005006001017,73738],[0x101100d00800e005,0x100b00601a003001,10,0x271484409c4987],[0x101b009008005006,0x100300e01c01100d,0xb00a002,10247049],[0x100900d00800e005,0x1006003001015021,0x1100a00b,10248641],[0x100d011008005006,0xa00b003001016,10250689]]
noncomputable def s0_h10 (i : Nat) : List Nat := s0_hT10.get [] i
noncomputable def s0_chk10 (j : Nat) : Bool := stOKF true s0_T s0_t 9 5 s0_st9 (s0_st10 j) (s0_h10 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C10 : sp s0_chk10 8 0 := span_ok (by decide +kernel)
theorem s0_I10 : LevelNF true s0_T 10 8 s0_st10 := levelStepF s0_B s0_W s0_I9 s0_C10
noncomputable def s0_stT11 : BTree (Nat × Nat) := 
  TL [(0x1900a003002001,259)]
noncomputable def s0_st11 (i : Nat) : List Nat := getW swAt (s0_stT11.get (0,0) i)
noncomputable def s0_hT11 : BTree (List Nat) := 
  TL [[0xa003002001,0x2714d1809c4946,0x2718d1c09c5947,0x271c53009c684c,0x2720d3009c7a4c]]
noncomputable def s0_h11 (i : Nat) : List Nat := s0_hT11.get [] i
noncomputable def s0_chk11 (j : Nat) : Bool := stOKF true s0_T s0_t 10 8 s0_st10 (s0_st11 j) (s0_h11 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C11 : sp s0_chk11 1 0 := span_ok (by decide +kernel)
theorem s0_I11 : LevelNF true s0_T 11 1 s0_st11 := levelStepF s0_B s0_W s0_I10 s0_C11
theorem s0_L : LowN true s0_R s0_T 12 := lowSearchF s0_B s0_I11 (by omega) (by decide +kernel)

def stopT : Nat := s0_T
theorem stopB : baseOK stopT [0, 1, 2, 3, 4, 5] s0_E = true := s0_B
theorem stopL : LowN true [0, 1, 2, 3, 4, 5] stopT 12 := s0_L
def target : (Fin 6 → Bool) → Bool := fun x => Nat.testBit (4276809448 * 2 ^ 32 + 4276676800) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graph : Sig := W stopT
theorem graph_proper : proper graph := (baseOK_ok stopB).prop
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [←theList,List.map_ofFn]; rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem theTable : ∀ r : Row, bit r graph = target (sample r) := by unfold target; decide +kernel
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates theInputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sampled]; rfl
theorem physical (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u=false → ∀ g ∈ C.gates, isNot g=false)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x)=target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u graph k theInputs.toFinset := by
  have b := baseOK_ok stopB
  have goalEq : (execute C.gates theInputs).getD C.output zero = graph := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j,hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable r).symm)
  have out := get_rep (u:=u) (execute C.gates theInputs) C.output
  rw [goalEq] at out; unfold Repr at out
  have pg : bit 0 graph = false := by change bit 0 (W stopT) = false; have := b.plain; unfold plainWord at this; simpa using this
  rw [nrm_id pg] at out
  obtain ⟨k,S,hk,run,sub⟩ := extract (u:=u) C.gates theInputs legal mono graph_proper (out.resolve_right (fun h => h graph_proper))
  have ns : theInputs.all plainWord = true := b.plainR
  rw [nrm_map ns] at sub
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r,s,hd,iso⟩ := b.ess a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem excludes {u : Bool} {L : Nat} (low : LowN u [0,1,2,3,4,5] stopT L) : ∀ k, k < L → ¬Live u graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit; omega
theorem no_not_below (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (hs : C.gates.length ≤ 12) (hasNot : ¬(∀ g ∈ C.gates, isNot g = false))
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) : False := by
  push Not at hasNot
  obtain ⟨g, hg, hop⟩ := hasNot
  have lt : C.gates.countP (fun q => !isNot q) < C.gates.length := by
    rcases Nat.lt_or_ge (C.gates.countP (fun q => !isNot q)) C.gates.length with h | h
    · exact h
    · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length h) g hg; simp [hop] at eq
  obtain ⟨k, hk, run⟩ := physical true C legal (by simp) correct
  exact excludes (u:=true) (L:=12) stopL k (by omega) run

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [16, 17]⟩], 18⟩

theorem wit_mono : PEqualNP.MetaComplexity.Monotone2 wit := by
  simp [PEqualNP.MetaComplexity.Monotone2, wit]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem wit_eval : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = target x := by
  unfold target; decide +kernel

theorem t2_main (s : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target s) :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧
      ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x := by
  by_cases enough : 13 ≤ s
  · exact ⟨wit, wit_mono, enough, wit_eval⟩
  · obtain ⟨C, legal, size, computes⟩ := h
    by_cases hmono : ∀ g ∈ C.gates, isNot g = false
    · refine ⟨C, ?_, size, computes⟩
      intro g hg
      have hleg := legal g hg
      have hnm := hmono g hg
      refine ⟨?_, hleg.2⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hleg ⊢
      rcases hleg.1 with h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr h1
      · simp [isNot, h1] at hnm
    · exact False.elim (no_not_below C legal (by have : C.gates.length ≤ s := size; omega) hmono computes)

end PEqualNP.Outside.L_meta_92473_aux

theorem PEqualNP.Outside.L_meta_92473 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4276809448 * 2 ^ 32 + 4276676800) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4276809448 * 2 ^ 32 + 4276676800) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_92473_aux.t2_main
