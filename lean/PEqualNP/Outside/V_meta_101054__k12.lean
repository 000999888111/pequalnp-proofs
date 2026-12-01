import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_101054__k12
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 128
def zero : Sig := 0
def one : Sig := BitVec.allOnes 128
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

def bit (i : Fin 128) (a : Sig) : Bool := a.getLsbD i.val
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

abbrev Row := Fin 128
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

def W (a : Nat) : Sig := BitVec.ofNat 128 a
def full : Nat := 0xffffffffffffffffffffffffffffffff
def xN : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccccccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00ff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000ffff0000ffff0000
  | 5 => 0xffffffff00000000ffffffff00000000
  | _ => 0xffffffffffffffff0000000000000000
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
theorem W_inj {a b : Nat} (ha : a < 2^128) (hb : b < 2^128) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this

def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat
def SliceN (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice u (rootsW R) (W T) (W s.1) s.2.1 ∧ ∀ v ∈ s.2.2, v ∈ R

def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2^128) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 128) && decide (e.2.2 < 128) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))

abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2^128 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem BaseP.lt {T R} (h : BaseP T R) : T < 2^128 := h.1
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
  (List.range 128).all (fun r => let q := rowOf vs w r
    Nat.blt q 128 && d.testBit q && (T.testBit q == G.testBit r)) &&
  R.all (fun i => (List.range 128).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))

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
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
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
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [←rf_land dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,rf_zero]
    exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
    exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [←Nat.eq_of_beq_eq_true h]
    exact hP x hx
  · have e := hP x hx
    rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
    have e' := avail_inv hu e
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
def sepOK (T : Nat) (p : Nat × Nat) : Bool := Nat.blt p.1 128 && Nat.blt p.2 128 && T.testBit p.1 && !(T.testBit p.2)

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
  Nat.blt p 128 && Nat.blt n 128 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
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
    ∃ (hp : p < 128) (hn : n < 128), H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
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
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k+1) (lt : ∀ x ∈ l, x < 2^128) (q : KwD)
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
    have fw : ∀ p n, findW l p n < 2^128 := by
      intro p n
      unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 128
      | some x => exact lt x (List.mem_of_find?_eq_some hf)
    have := W_inj (fw _ _) (fw _ _) ee
    rw [this,Nat.beq_refl] at h6
    exact Bool.noConfusion h6
  · rw [hc,cond_true] at h3
    have v := (H.valid own).2
    rw [bit_W,bit_W] at v
    rw [v.1,v.2] at h3
    exact Bool.noConfusion h3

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
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0,0,[])
  (s.1,s.2.1,c.2.length,mkPool u (initPool s.1 s.2.2) c.2)
def cvr (u : Bool) (s v : Nat) : Nat :=
  bif u then Nat.xor v (Nat.shiftLeft v s) else Nat.xor v (Nat.land v (Nat.shiftLeft v s))
def covr (u : Bool) (s : Nat) : List Nat → Nat
  | [] => 0
  | v::l => Nat.lor (cvr u s v) (covr u s l)
def autoKill (u : Bool) (a b z : Nat) (ka kb : Bool) (q : Nat × Nat) : Bool :=
  !(Nat.beq (Nat.land q.2 (Nat.lor (cvr u q.1 z)
    (Nat.lor (bif ka then cvr u q.1 a else 0) (bif kb then cvr u q.1 b else 0)))) q.2)
def autoOK (T : Nat) (q : Nat × Nat) : Bool :=
  Nat.beq (Nat.land q.2 (Nat.xor T (Nat.land T (Nat.shiftLeft T q.1)))) q.2 && Nat.beq (Nat.mod q.2 (2^q.1)) 0
theorem cvr_bit (u : Bool) (s v x : Nat) (h : s ≤ x) : (cvr u s v).testBit x = !(same u (x,x-s) v) := by
  have e : (Nat.shiftLeft v s).testBit x = v.testBit (x-s) := by
    change (v <<< s).testBit x = _
    rw [Nat.testBit_shiftLeft]
    simp [h]
  cases u
  · change (Nat.xor v (Nat.land v (Nat.shiftLeft v s))).testBit x = _
    rw [tb_xor,tb_land,e]
    simp only [same,cond_false]
    cases v.testBit x <;> cases v.testBit (x-s) <;> rfl
  · change (Nat.xor v (Nat.shiftLeft v s)).testBit x = _
    rw [tb_xor,e]
    simp only [same,cond_true]
    cases v.testBit x <;> cases v.testBit (x-s) <;> rfl
theorem covr_bit (u : Bool) (s x : Nat) (h : s ≤ x) (l : List Nat) (hc : (covr u s l).testBit x = false) :
    l.all (same u (x,x-s)) = true := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    change (Nat.lor (cvr u s v) (covr u s l)).testBit x = false at hc
    rw [tb_lor,Bool.or_eq_false_iff,cvr_bit u s v x h] at hc
    simp only [List.all_cons,Bool.and_eq_true]
    exact ⟨by simpa using hc.1,ih hc.2⟩
def frc {α : Type} (z : Nat) (k : Nat → α) : α := Nat.rec (k Nat.zero) (fun m _ => k (Nat.succ m)) z
theorem frc_eq {α : Type} (z : Nat) (k : Nat → α) : frc z k = k z := by cases z <;> rfl
def fL {α : Type} : List Nat → (List Nat → α) → α
  | [],k => k []
  | x::l,k => frc x fun x => fL l fun l => k (x::l)
theorem fL_eq {α : Type} (l : List Nat) (k : List Nat → α) : fL l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih => simp only [fL,frc_eq,ih]
def fR (u : Bool) (rest : List Nat) : List (Nat × Nat) → (List (Nat × Nat) → Bool) → Bool
  | [],c => c []
  | q::l,c => frc (Nat.xor q.2 (Nat.land q.2 (covr u q.1 rest))) fun m =>
      bif Nat.beq m 0 then fR u rest l c else fR u rest l fun L => c ((q.1,m)::L)
def RP (u : Bool) (T : Nat) (rest : List Nat) (q : Nat × Nat) : Prop :=
  ∀ x, q.2.testBit x = true → q.1 ≤ x ∧ T.testBit x = true ∧ T.testBit (x-q.1) = false ∧ rest.all (same u (x,x-q.1)) = true
theorem auto_bits {T s m : Nat} (hT : autoOK T (s,m) = true) (x : Nat) (hx : m.testBit x = true) :
    s ≤ x ∧ T.testBit x = true ∧ T.testBit (x-s) = false := by
  simp only [autoOK,Bool.and_eq_true] at hT
  have hm := Nat.eq_of_beq_eq_true hT.1
  have hz := Nat.eq_of_beq_eq_true hT.2
  have sx : s ≤ x := by
    by_contra! hlt
    have e : (m % 2^s).testBit x = true := by
      rw [Nat.testBit_mod_two_pow]
      simp [hlt,hx]
    have hz' : m % 2^s = 0 := hz
    rw [hz',Nat.zero_testBit] at e
    exact Bool.noConfusion e
  have hb : (Nat.land m (Nat.xor T (Nat.land T (Nat.shiftLeft T s)))).testBit x = true := by rw [hm]; exact hx
  rw [tb_land,tb_xor,tb_land,hx] at hb
  have es : (Nat.shiftLeft T s).testBit x = T.testBit (x-s) := by
    change (T <<< s).testBit x = _
    rw [Nat.testBit_shiftLeft]
    simp [sx]
  rw [es] at hb
  have t1 : T.testBit x = true := by
    cases h1 : T.testBit x
    · rw [h1] at hb; simp at hb
    · rfl
  refine ⟨sx,t1,?_⟩
  cases h2 : T.testBit (x-s)
  · rfl
  · rw [t1,h2] at hb; simp at hb
theorem fR_ok {u : Bool} {T : Nat} {rest : List Nat} {l : List (Nat × Nat)} {c : List (Nat × Nat) → Bool}
    (hl : ∀ q ∈ l, autoOK T q = true) (h : fR u rest l c = true) : ∃ A, c A = true ∧ ∀ q ∈ A, RP u T rest q := by
  induction l generalizing c with
  | nil => exact ⟨[],h,by simp⟩
  | cons q l ih =>
    simp only [fR,frc_eq] at h
    have hl' : ∀ q ∈ l, autoOK T q = true := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    cases hb : Nat.beq (Nat.xor q.2 (Nat.land q.2 (covr u q.1 rest))) 0
    · rw [hb,cond_false] at h
      obtain ⟨A,h1,h2⟩ := ih hl' h
      refine ⟨_,h1,?_⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · intro x hx
        change (Nat.xor q.2 (Nat.land q.2 (covr u q.1 rest))).testBit x = true at hx
        rw [tb_xor,tb_land] at hx
        have m1 : q.2.testBit x = true := by
          cases h1 : q.2.testBit x
          · rw [h1] at hx; simp at hx
          · rfl
        have m2 : (covr u q.1 rest).testBit x = false := by
          cases h2 : (covr u q.1 rest).testBit x
          · rfl
          · rw [m1,h2] at hx; simp at hx
        obtain ⟨a1,a2,a3⟩ := auto_bits (s:=q.1) (m:=q.2) (hl q (by simp)) x m1
        exact ⟨a1,a2,a3,covr_bit u q.1 x a1 rest m2⟩
      · exact h2 r hr
    · rw [hb,cond_true] at h
      exact ih hl' h
theorem auto_sound {u T k rest a b o ka kb q} (lt : T < 2^128) (hT : RP u T rest q)
    (h : autoKill u a b (nb o a b) ka kb q = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨s,m⟩ := q
  simp only [autoKill,Bool.not_eq_true'] at h
  have ex : ∃ x, m.testBit x = true ∧ (Nat.lor (cvr u s (nb o a b))
      (Nat.lor (bif ka then cvr u s a else 0) (bif kb then cvr u s b else 0))).testBit x = false := by
    by_contra hne
    push Not at hne
    have eq : Nat.land m (Nat.lor (cvr u s (nb o a b))
      (Nat.lor (bif ka then cvr u s a else 0) (bif kb then cvr u s b else 0))) = m := by
      apply Nat.eq_of_testBit_eq
      intro x
      rw [tb_land]
      cases hx : m.testBit x
      · rfl
      · have := hne x hx
        rw [Bool.ne_false_iff] at this
        rw [this]
        rfl
    rw [eq,Nat.beq_refl] at h
    exact Bool.noConfusion h
  obtain ⟨x,hx,hc⟩ := ex
  obtain ⟨sx,t1,t2,r⟩ := hT x hx
  have x1 : x < 128 := by
    by_contra! hge
    have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by omega) hge))
    rw [this] at t1
    exact Bool.noConfusion t1
  rw [tb_lor,tb_lor,Bool.or_eq_false_iff,Bool.or_eq_false_iff] at hc
  obtain ⟨c2,c3,c4⟩ := hc
  apply sep_sound (p:=(x,x-s))
  · simp only [sepOK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true']
    exact ⟨⟨⟨x1,by omega⟩,t1⟩,t2⟩
  · rw [cvr_bit u s _ x sx] at c2
    simp only [sepEval,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true']
    refine ⟨⟨⟨by simpa using c2,?_⟩,?_⟩,r⟩
    · cases ka
      · exact Or.inl rfl
      · rw [cond_true,cvr_bit u s _ x sx] at c3
        exact Or.inr (by simpa using c3)
    · cases kb
      · exact Or.inl rfl
      · rw [cond_true,cvr_bit u s _ x sx] at c4
        exact Or.inr (by simpa using c4)
abbrev Tabs := List CutV × List (Nat × Nat) × List KwD × List (Nat × Nat)
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.seps (t : Tabs) : List (Nat × Nat) := t.2.1
def Tabs.kws (t : Tabs) : List KwD := t.2.2.1
def Tabs.perms (t : Tabs) : List (Nat × Nat) := t.2.2.2
def hintOK (u : Bool) (k : Nat) (next : List (List Nat)) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i 186 then (match t.cuts[i]? with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i 217 then (match t.seps[i-186]? with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt i 238 then (match t.kws[i-217]? with
    | some q => !u && Nat.beq (kidN rest a b z ka kb).length (k+1) && kwList (kidN rest a b z ka kb) q
    | none => false)
  else next.any (beqL (kidN rest a b z ka kb))
def cut2 (u : Bool) (k a b z : Nat) (ka kb : Bool) (q : CutV × Nat) : Bool :=
  keepB u q.1.1 q.1.2.2.2 ka a && keepB u q.1.1 q.1.2.2.2 kb b &&
  (bif av u q.1.1 q.1.2.2.2 z then
    Nat.blt (Nat.add k q.1.2.2.1) (Nat.add q.1.2.1 (Nat.add (Nat.add q.2 (cn q.1.1 z)) (Nat.add (keepC q.1.1 ka a) (keepC q.1.1 kb b))))
  else av u q.1.1 q.1.2.2.2 a && av u q.1.1 q.1.2.2.2 b &&
    Nat.blt (Nat.add (Nat.add k q.1.2.2.1) 1) (Nat.add q.1.2.1 (Nat.add (Nat.add q.2 (cn q.1.1 z)) (Nat.add (keepC q.1.1 ka a) (keepC q.1.1 kb b)))))
def sep2 (u : Bool) (a b z : Nat) (ka kb : Bool) (p : Nat × Nat) : Bool :=
  same u p z && (!ka || same u p a) && (!kb || same u p b)
def fH (u : Bool) (t : Tabs) (rest : List Nat) : List Nat → (List (CutV × Nat) → List (Nat × Nat) → List Nat → Bool) → Bool
  | [],c => c [] [] []
  | i::l,c => bif Nat.blt i 186 then (match t.cuts[i]? with
      | some q => bif rest.all (av u q.1 q.2.2.2) then
          frc (sumc q.1 rest) fun m => fH u t rest l fun x y z => c ((q,m)::x) y z
        else fH u t rest l c
      | none => fH u t rest l c)
    else bif Nat.blt i 217 then (match t.seps[i-186]? with
      | some q => bif rest.all (same u q) then fH u t rest l fun x y z => c x (q::y) z else fH u t rest l c
      | none => fH u t rest l c)
    else fH u t rest l fun x y z => c x y (i::z)
theorem fH_ok {u : Bool} {t : Tabs} {rest : List Nat} {l : List Nat} {c} (h : fH u t rest l c = true) :
    ∃ x y z, c x y z = true ∧ (∀ q ∈ x, q.1 ∈ t.cuts ∧ rest.all (av u q.1.1 q.1.2.2.2) = true ∧ q.2 = sumc q.1.1 rest) ∧
      (∀ q ∈ y, q ∈ t.seps ∧ rest.all (same u q) = true) := by
  induction l generalizing c with
  | nil => exact ⟨[],[],[],h,by simp,by simp⟩
  | cons i l ih =>
    unfold fH at h
    cases h1 : Nat.blt i 186
    · rw [h1,cond_false] at h
      cases h2 : Nat.blt i 217
      · rw [h2,cond_false] at h
        obtain ⟨x,y,z,g1,g2,g3⟩ := ih h
        exact ⟨x,y,i::z,g1,g2,g3⟩
      · rw [h2,cond_true] at h
        cases hg : t.seps[i-186]? with
        | none => rw [hg] at h; exact ih h
        | some q =>
          rw [hg] at h
          cases hr : rest.all (same u q)
          · simp only [hr,cond_false] at h; exact ih h
          · simp only [hr,cond_true] at h
            obtain ⟨x,y,z,g1,g2,g3⟩ := ih h
            refine ⟨x,q::y,z,g1,g2,?_⟩
            intro r hr'
            rcases List.mem_cons.mp hr' with rfl | hr'
            · exact ⟨List.mem_of_getElem? hg,hr⟩
            · exact g3 r hr'
    · rw [h1,cond_true] at h
      cases hg : t.cuts[i]? with
      | none => rw [hg] at h; exact ih h
      | some q =>
        rw [hg] at h
        cases hr : rest.all (av u q.1 q.2.2.2)
        · simp only [hr,cond_false] at h; exact ih h
        · simp only [hr,cond_true,frc_eq] at h
          obtain ⟨x,y,z,g1,g2,g3⟩ := ih h
          refine ⟨(q,sumc q.1 rest)::x,y,z,g1,?_,g3⟩
          intro r hr'
          rcases List.mem_cons.mp hr' with rfl | hr'
          · exact ⟨List.mem_of_getElem? hg,hr,rfl⟩
          · exact g2 r hr'
def kidOK (u : Bool) (k : Nat) (next : List (List Nat)) (t : Tabs) (rest : List Nat) (A : List (Nat × Nat))
    (x : List (CutV × Nat)) (y : List (Nat × Nat)) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  Nat.blt k (Nat.add (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) 0) ||
  A.any (autoKill u a b z kk.1 kk.2) || y.any (sep2 u a b z kk.1 kk.2) || x.any (cut2 u k a b z kk.1 kk.2) ||
  hints.any (hintOK u k next t rest a b z kk.1 kk.2)
def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (k : Nat) (next : List (List Nat)) (t : Tabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  frc p.1 fun a => frc p.2.1 fun b => fL p.2.2 fun rest => fR u rest t.perms fun A => fH u t rest hints fun x y h =>
  (opsOf u).all fun o => frc (nb o a b) fun z =>
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      keeps.all (kidOK u k next t rest A x y h a b z)
def allZip (f : Nat × Nat × List Nat → List Nat → Bool) : List (Nat × Nat × List Nat) → List (List Nat) → Bool
  | [],_ => true
  | p::ps,[] => f p [] && allZip f ps []
  | p::ps,h::hs => f p h && allZip f ps hs
theorem allZip_ok {f ps hs} (h : allZip f ps hs = true) : ∀ p ∈ ps, ∃ x, f p x = true := by
  induction ps generalizing hs with
  | nil => intro p hp; cases hp
  | cons q ps ih =>
    intro p hp
    cases hs with
    | nil =>
      simp only [allZip,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨_,h.1⟩
      · exact ih h.2 p hp
    | cons x hs =>
      simp only [allZip,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨_,h.1⟩
      · exact ih h.2 p hp
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2^128)
  | x::y::l => Nat.blt x y && asc (y::l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2^128 := by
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
def stOK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : List (List Nat)) (st : StD) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  allZip (pairOK u k next t st.1) (pairs st.1) st.2
def levelOK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : List (List Nat)) (D : List StD) : Bool :=
  D.all (stOK u T t k next)
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.seps.all (sepOK T) = true ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (autoOK T) = true
theorem TabsP.c {u R T t} (h : TabsP u R T t) : ∀ c ∈ t.cuts, CutP u R T c := h.1
theorem TabsP.s {u R T t} (h : TabsP u R T t) : t.seps.all (sepOK T) = true := h.2.1
theorem TabsP.k {u R T t} (h : TabsP u R T t) : t.kws.all (kwOK T) = true := h.2.2.1
theorem TabsP.p {u R T t} (h : TabsP u R T t) : t.perms.all (autoOK T) = true := h.2.2.2
def LevelN (u : Bool) (T k : Nat) (D : List StD) : Prop :=
  ∀ st ∈ D, Impossible u (W T) k (st.1.map W).toFinset
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SliceN u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut u Z), CutP u R T c := by
  intro c hc
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0,0,[]) ∈ Z := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0,0,[])).1 (Z.getD q.1 (0,0,[])).2.2) := by
    intro v hv'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank,b1,b2⟩ := mkPool_ok q.2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  refine ⟨f,roots,bank,dom,nc,?_,b2,lo⟩
  simpa [mkCut] using b1

theorem stStep {u R T E t k next st} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (h : stOK u T t k next st = true) : Impossible u (W T) (k+1) (st.1.map W).toFinset := by
  have b := baseOK_ok hB
  simp only [stOK,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨ha,hT⟩,hz⟩ := h
  obtain ⟨nd,ndW⟩ := asc_nodup ha
  have lt := (asc_ok ha).2
  have hTm : W T ∉ st.1.map W := by
    intro hm
    obtain ⟨x,hx,e⟩ := List.mem_map.mp hm
    have := W_inj (lt x hx) b.lt e
    subst this
    have : mem1 x st.1 = true := List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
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
  obtain ⟨x0,hx0⟩ := allZip_ok hz p hp
  simp only [pairOK,frc_eq,fL_eq] at hx0
  obtain ⟨A,hA,hAP⟩ := fR_ok (T:=T) (fun q hq => List.all_eq_true.mp ht.p q hq) hx0
  obtain ⟨cx,cy,x,hx,hcx,hcy⟩ := fH_ok hA

  have core : ∀ (o : Nat) (ja jb : Bool), allowed u o → W (nb o p.1 p.2.1) = bin d (W a) (W c) →
      (p.2.2.length + (bl ja + bl jb) ≤ k) →
      Impossible u (W T) k (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).toFinset := by
    intro o ja jb ho4 hW hl
    have hf := List.all_eq_true.mp hx o (inOps ho4)
    simp only [Bool.or_eq_true] at hf
    have pm (v : Nat) : v ∈ st.1 ↔ v = p.1 ∨ v = p.2.1 ∨ v ∈ p.2.2 := by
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
    have hk := List.all_eq_true.mp hf (ja,jb) (by cases ja <;> cases jb <;> simp [keeps])
    simp only [kidOK,Bool.or_eq_true] at hk
    have ndp : ((p.1::p.2.1::p.2.2).map W).Nodup := (perm.map W).nodup_iff.mpr ndW
    simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
    have nk : (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).Nodup := by
      have n1 := kept_nd jb (W p.2.1) _ ndp.2.2 ndp.2.1
      have n2 : W p.1 ∉ kept jb (W p.2.1) (p.2.2.map W) := by
        cases jb
        · exact ndp.1.2
        · simp only [kept,if_true,List.mem_cons,not_or]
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
    rcases hk with (((hk | hk) | hk) | hk) | hk
    rotate_left
    · obtain ⟨q,hq,ha⟩ := List.any_eq_true.mp hk
      exact auto_sound b.lt (hAP q hq) ha
    · obtain ⟨q,hq,ha⟩ := List.any_eq_true.mp hk
      obtain ⟨g1,g2⟩ := hcy q hq
      refine sep_sound (List.all_eq_true.mp ht.s q g1) ?_
      simp only [sepEval,Bool.and_eq_true]
      simp only [sep2,Bool.and_eq_true] at ha
      exact ⟨ha,g2⟩
    · obtain ⟨q,hq,ha⟩ := List.any_eq_true.mp hk
      obtain ⟨g1,g2,g3⟩ := hcx q hq
      refine cut_sound (ht.c q.1 g1) (opk ho4) nk ?_
      unfold cut2 at ha
      unfold cutEval
      rw [g2,Bool.true_and,←g3]
      exact ha
    rotate_left
    · exfalso
      rw [Nat.blt_eq] at hk
      have : k < p.2.2.length + (bl ja + bl jb) + 0 := hk
      omega
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hk
      unfold hintOK at hi
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^128 := by
        intro x hx
        have hx' : x = nb o p.1 p.2.1 ∨ x ∈ st.1 := by
          unfold kidN at hx
          rw [mem_ins] at hx
          rcases hx with hx | hx
          · exact Or.inl hx
          · right
            rw [pm]
            cases ja <;> cases jb <;> simp only [cond_true,cond_false,mem_ins] at hx <;> tauto
        rcases hx' with rfl | hx'
        · have l1 : p.1 < 2^128 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^128 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^128 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
          unfold nb
          cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
            first | exact la | exact Nat.or_lt_two_pow l1 l2 | exact Nat.xor_lt_two_pow l1 la | exact Nat.xor_lt_two_pow l2 la
        · exact lt x hx'
      cases h1 : Nat.blt i 186
      · rw [h1,cond_false] at hi
        cases h2 : Nat.blt i 217
        · rw [h2,cond_false] at hi
          cases h3 : Nat.blt i 238
          · rw [h3,cond_false] at hi
            obtain ⟨s,hs',e⟩ := List.any_eq_true.mp hi
            rw [←kid_fin,beqL_ok e]
            exact hn s hs'
          · rw [h3,cond_true] at hi
            cases hg : t.kws[i-217]? with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some q =>
              rw [hg] at hi
              simp only [Bool.and_eq_true,Bool.not_eq_true'] at hi
              obtain ⟨⟨hu,hlen⟩,hkw⟩ := hi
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
                    · rw [cond_false,List.length_cons,ih,List.length_cons]
                    · rfl
                unfold kidN kidW
                cases ja <;> cases jb <;> simp [kept,il]
              subst hu
              exact kw_sound nd' sz sub q (List.all_eq_true.mp ht.k q (List.mem_of_getElem? hg)) hkw
        · rw [h2,cond_true] at hi
          cases hg : t.seps[i-186]? with
          | none => rw [hg] at hi; exact Bool.noConfusion hi
          | some q =>
            rw [hg] at hi
            exact sep_sound (List.all_eq_true.mp ht.s q (List.mem_of_getElem? hg)) hi
      · rw [h1,cond_true] at hi
        cases hg : t.cuts[i]? with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some q =>
          rw [hg] at hi
          exact cut_sound (ht.c q (List.mem_of_getElem? hg)) (opk ho4) nk hi
  have rp : (((st.1.map W).erase (W a)).erase (W c)).Perm (p.2.2.map W) := by
    have e : (W a :: W c :: p.2.2.map W).Perm (st.1.map W) := by
      rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact perm.map W
      · exact (List.Perm.swap _ _ _).trans (perm.map W)
    have e1 := e.erase (W a)
    rw [List.erase_cons_head] at e1
    have e2 := e1.erase (W c)
    rw [List.erase_cons_head] at e2
    exact e2.symm
  have lenr : (((st.1.map W).erase (W a)).erase (W c)).length = p.2.2.length := by
    rw [rp.length_eq,List.length_map]
  have fits : p.2.2.length + (bl ka + bl kb) ≤ k := by
    have h := hlen
    unfold childTwo at h
    cases ka <;> cases kb <;> simp [kept,lenr] at h <;> simp [bl] <;> omega
  rw [Nat.add_sub_cancel]
  rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have r := core d ka kb hd (W_nb _ _ _) fits
    have e : (childTwo (st.1.map W) (W p.1) (W p.2.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb).toFinset := by
      unfold childTwo kidW
      rw [W_nb]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff]
    rw [e]
    exact r
  · have hfl := flip_flip hd
    have r := core (flipOp d) kb ka hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) (by omega)
    have e : (childTwo (st.1.map W) (W p.2.1) (W p.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb (flipOp d) p.1 p.2.1) kb ka).toFinset := by
      unfold childTwo kidW
      rw [W_nb,bin_flip hd]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff] <;> tauto
    rw [e]
    exact r

def bo (a b : Bool) : Bool := Bool.rec b true a
def bn (a b : Bool) : Bool := Bool.rec false b a
def bi {α : Type} (c : Bool) (a b : α) : α := Bool.rec b a c
theorem bo_eq (a b : Bool) : bo a b = (a || b) := by cases a <;> rfl
theorem bn_eq (a b : Bool) : bn a b = (a && b) := by cases a <;> rfl
theorem bi_eq {α : Type} (c : Bool) (a b : α) : bi c a b = bif c then a else b := by cases c <;> rfl
def anyF {α : Type} (p : α → Bool) (l : List α) : Bool := List.rec false (fun x _ ih => Bool.rec ih true (p x)) l
def allF {α : Type} (p : α → Bool) (l : List α) : Bool := List.rec true (fun x _ ih => Bool.rec false ih (p x)) l
theorem anyF_eq {α : Type} (p : α → Bool) (l : List α) : anyF p l = l.any p := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change (Bool.rec (anyF p l) true (p x) : Bool) = _
    rw [ih,List.any_cons]
    cases p x <;> rfl
theorem allF_eq {α : Type} (p : α → Bool) (l : List α) : allF p l = l.all p := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change (Bool.rec false (allF p l) (p x) : Bool) = _
    rw [ih,List.all_cons]
    cases p x <;> rfl
def tb (v p : Nat) : Bool := Nat.beq (Nat.land 1 (Nat.shiftRight v p)) 1
theorem tb_eq (v p : Nat) : tb v p = v.testBit p := by
  change Nat.beq (1 &&& (v >>> p)) 1 = (1 &&& (v >>> p) != 0)
  rw [Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (v >>> p) with h | h <;> rw [h] <;> rfl
def sameF (u : Bool) (p : Nat × Nat) (v : Nat) : Bool :=
  bi u (Bool.rec (Bool.rec true false (tb v p.2)) (tb v p.2) (tb v p.1)) (Bool.rec true (tb v p.2) (tb v p.1))
theorem sameF_eq : sameF = same := by
  funext u p v
  simp only [sameF,same,tb_eq,bi_eq]
  cases u <;> cases v.testBit p.1 <;> cases v.testBit p.2 <;> rfl
def avF (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  frc (Nat.land v d) fun m => bo (Nat.beq m 0) (bo (Nat.beq m d)
    (anyF (fun x => bo (Nat.beq x m) (bn u (Nat.beq x (Nat.xor d m)))) P))
theorem avF_eq : avF = av := by
  funext u d P v
  simp only [avF,av,frc_eq,bo_eq,bn_eq,anyF_eq,Bool.or_assoc]
def cnF (d v : Nat) : Nat := frc (Nat.land v d) fun m => bi (bo (Nat.beq m 0) (Nat.beq m d)) 1 0
theorem cnF_eq : cnF = cn := by
  funext d v
  simp only [cnF,cn,frc_eq,bo_eq,bi_eq]
def sumcF (d : Nat) (l : List Nat) : Nat := List.rec 0 (fun v _ ih => Nat.add (cnF d v) ih) l
theorem sumcF_eq : sumcF = sumc := by
  funext d l
  induction l with
  | nil => rfl
  | cons v l ih =>
    change Nat.add (cnF d v) (sumcF d l) = Nat.add (cn d v) (sumc d l)
    rw [ih,cnF_eq]
def cvrF (u : Bool) (s v : Nat) : Nat := bi u (Nat.xor v (Nat.shiftLeft v s)) (Nat.xor v (Nat.land v (Nat.shiftLeft v s)))
theorem cvrF_eq : cvrF = cvr := by
  funext u s v
  simp only [cvrF,cvr,bi_eq]
def covrF (u : Bool) (s : Nat) (l : List Nat) : Nat := List.rec 0 (fun v _ ih => Nat.lor (cvrF u s v) ih) l
theorem covrF_eq : covrF = covr := by
  funext u s l
  induction l with
  | nil => rfl
  | cons v l ih =>
    change Nat.lor (cvrF u s v) (covrF u s l) = Nat.lor (cvr u s v) (covr u s l)
    rw [ih,cvrF_eq]
def autoKillF (u : Bool) (a b z : Nat) (ka kb : Bool) (q : Nat × Nat) : Bool :=
  Bool.rec true false (Nat.beq (Nat.land q.2 (Nat.lor (cvrF u q.1 z)
    (Nat.lor (bi ka (cvrF u q.1 a) 0) (bi kb (cvrF u q.1 b) 0)))) q.2)
theorem autoKillF_eq : autoKillF = autoKill := by
  funext u a b z ka kb q
  simp only [autoKillF,autoKill,bi_eq,cvrF_eq]
  cases Nat.beq (Nat.land q.2 (Nat.lor (cvr u q.1 z)
    (Nat.lor (bif ka then cvr u q.1 a else 0) (bif kb then cvr u q.1 b else 0)))) q.2 <;> rfl
def cut2F (u : Bool) (k a b z : Nat) (ka kb : Bool) (q : CutV × Nat) : Bool :=
  bn (bi ka (avF u q.1.1 q.1.2.2.2 a) true) (bn (bi kb (avF u q.1.1 q.1.2.2.2 b) true)
  (bi (avF u q.1.1 q.1.2.2.2 z)
    (Nat.blt (Nat.add k q.1.2.2.1) (Nat.add q.1.2.1 (Nat.add (Nat.add q.2 (cnF q.1.1 z)) (Nat.add (bi ka (cnF q.1.1 a) 0) (bi kb (cnF q.1.1 b) 0)))))
    (bn (avF u q.1.1 q.1.2.2.2 a) (bn (avF u q.1.1 q.1.2.2.2 b)
    (Nat.blt (Nat.add (Nat.add k q.1.2.2.1) 1) (Nat.add q.1.2.1 (Nat.add (Nat.add q.2 (cnF q.1.1 z)) (Nat.add (bi ka (cnF q.1.1 a) 0) (bi kb (cnF q.1.1 b) 0)))))))))
theorem cut2F_eq : cut2F = cut2 := by
  funext u k a b z ka kb q
  simp only [cut2F,cut2,keepB,keepC,bn_eq,bi_eq,avF_eq,cnF_eq,Bool.and_assoc]
def sep2F (u : Bool) (a b z : Nat) (ka kb : Bool) (p : Nat × Nat) : Bool :=
  bn (sameF u p z) (bn (bi ka (sameF u p a) true) (bi kb (sameF u p b) true))
theorem sep2F_eq : sep2F = sep2 := by
  funext u a b z ka kb p
  simp only [sep2F,sep2,bn_eq,bi_eq,sameF_eq]
  cases ka <;> cases kb <;> simp [Bool.and_assoc]
def atF {α β : Type} (l : List α) (n : β) (s : α → β) : Nat → β :=
  List.rec (motive := fun _ => Nat → β) (fun _ => n) (fun x _ ih i => Bool.rec (ih (Nat.pred i)) (s x) (Nat.beq i 0)) l
theorem atF_eq {α β : Type} (l : List α) (n : β) (s : α → β) (i : Nat) :
    atF l n s i = match l[i]? with | some c => s c | none => n := by
  induction l generalizing i with
  | nil => rfl
  | cons x l ih =>
    change (Bool.rec (atF l n s (Nat.pred i)) (s x) (Nat.beq i 0) : β) = _
    cases i with
    | zero => rfl
    | succ i =>
      change atF l n s i = _
      rw [ih,List.getElem?_cons_succ]
def fRF (u : Bool) (rest : List Nat) (l : List (Nat × Nat)) : (List (Nat × Nat) → Bool) → Bool :=
  List.rec (motive := fun _ => (List (Nat × Nat) → Bool) → Bool) (fun c => c [])
    (fun q _ ih c => frc (Nat.xor q.2 (Nat.land q.2 (covrF u q.1 rest))) fun m =>
      bi (Nat.beq m 0) (ih c) (ih fun L => c ((q.1,m)::L))) l
theorem fRF_eq : fRF = fR := by
  funext u rest l c
  induction l generalizing c with
  | nil => rfl
  | cons q l ih =>
    change frc (Nat.xor q.2 (Nat.land q.2 (covrF u q.1 rest))) (fun m =>
      bi (Nat.beq m 0) (fRF u rest l c) (fRF u rest l fun L => c ((q.1,m)::L))) = _
    simp only [fR,frc_eq,bi_eq,covrF_eq,ih]
def fHF (u : Bool) (t : Tabs) (rest : List Nat) (l : List Nat) :
    (List (CutV × Nat) → List (Nat × Nat) → List Nat → Bool) → Bool :=
  List.rec (motive := fun _ => (List (CutV × Nat) → List (Nat × Nat) → List Nat → Bool) → Bool) (fun c => c [] [] [])
    (fun i _ ih c => bi (Nat.blt i 186)
      (atF t.cuts (ih c) (fun q => bi (allF (avF u q.1 q.2.2.2) rest)
        (frc (sumcF q.1 rest) fun m => ih fun x y z => c ((q,m)::x) y z) (ih c)) i)
      (bi (Nat.blt i 217)
        (atF t.seps (ih c) (fun q => bi (allF (sameF u q) rest) (ih fun x y z => c x (q::y) z) (ih c)) (Nat.sub i 186))
        (ih fun x y z => c x y (i::z)))) l
theorem fHF_eq : fHF = fH := by
  funext u t rest l c
  induction l generalizing c with
  | nil => rfl
  | cons i l ih =>
    change bi (Nat.blt i 186)
      (atF t.cuts (fHF u t rest l c) (fun q => bi (allF (avF u q.1 q.2.2.2) rest)
        (frc (sumcF q.1 rest) fun m => fHF u t rest l fun x y z => c ((q,m)::x) y z) (fHF u t rest l c)) i)
      (bi (Nat.blt i 217)
        (atF t.seps (fHF u t rest l c) (fun q => bi (allF (sameF u q) rest) (fHF u t rest l fun x y z => c x (q::y) z) (fHF u t rest l c)) (Nat.sub i 186))
        (fHF u t rest l fun x y z => c x y (i::z))) = _
    have es : Nat.sub i 186 = i - 186 := rfl
    rw [es]
    simp only [atF_eq,bi_eq,allF_eq,avF_eq,sameF_eq,sumcF_eq,ih]
    rw [fH]
    cases t.cuts[i]? <;> cases t.seps[i-186]? <;> rfl
def keyOf (l : List Nat) : Nat := List.rec 0 (fun x _ ih => Nat.add x ih) l
def hintF (u : Bool) (k : Nat) (nk : List (Nat × List Nat)) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bi (Nat.blt i 238) (hintOK u k [] t rest a b z ka kb i)
    (fL (kidN rest a b z ka kb) fun kd => frc (keyOf kd) fun key => anyF (fun q => bn (Nat.beq q.1 key) (beqL kd q.2)) nk)
def withKey (l : List Nat) : Nat × List Nat := (keyOf l,l)
theorem key_any (kd : List Nat) (next : List (List Nat)) :
    (next.map withKey).any (fun q => Nat.beq q.1 (keyOf kd) && beqL kd q.2) = next.any (beqL kd) := by
  induction next with
  | nil => rfl
  | cons l next ih =>
    rw [List.map_cons,List.any_cons,List.any_cons,ih]
    congr 1
    change (Nat.beq (keyOf l) (keyOf kd) && beqL kd l) = beqL kd l
    cases h : beqL kd l
    · simp
    · rw [beqL_ok h,Nat.beq_refl]
      rfl
theorem hintF_eq (u : Bool) (k : Nat) (next : List (List Nat)) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) :
    hintF u k (next.map withKey) t rest a b z ka kb i = hintOK u k next t rest a b z ka kb i := by
  unfold hintF
  rw [bi_eq]
  cases h : Nat.blt i 238
  · have g : ¬ i < 238 := by
      intro g
      rw [← Nat.blt_eq] at g
      rw [g] at h
      exact Bool.noConfusion h
    have h1 : Nat.blt i 186 = false := by
      rw [Bool.eq_false_iff]
      intro g'
      rw [Nat.blt_eq] at g'
      omega
    have h2 : Nat.blt i 217 = false := by
      rw [Bool.eq_false_iff]
      intro g'
      rw [Nat.blt_eq] at g'
      omega
    unfold hintOK
    rw [h1,h2,h]
    simp only [cond_false,fL_eq,frc_eq,anyF_eq,bn_eq,key_any]
  · unfold hintOK
    rw [h]
    simp only [cond_true]
def kidF (u : Bool) (k : Nat) (nk : List (Nat × List Nat)) (t : Tabs) (rest : List Nat) (rl : Nat) (A : List (Nat × Nat))
    (x : List (CutV × Nat)) (y : List (Nat × Nat)) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  bo (Nat.blt k (Nat.add (Nat.add rl (Nat.add (bl kk.1) (bl kk.2))) 0))
  (bo (anyF (autoKillF u a b z kk.1 kk.2) A) (bo (anyF (sep2F u a b z kk.1 kk.2) y) (bo (anyF (cut2F u k a b z kk.1 kk.2) x)
  (anyF (hintF u k nk t rest a b z kk.1 kk.2) hints))))
def pairF (u : Bool) (k : Nat) (nk : List (Nat × List Nat)) (t : Tabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  frc p.1 fun a => frc p.2.1 fun b => fL p.2.2 fun rest => frc rest.length fun rl => fRF u rest t.perms fun A => fHF u t rest hints fun x y h =>
  allF (fun o => frc (nb o a b) fun z =>
    bo (anyF (fun x => Nat.beq x z) s) (bo (Nat.beq z 0) (bo (Nat.beq z full)
      (allF (kidF u k nk t rest rl A x y h a b z) keeps)))) (opsOf u)
theorem kidF_eq (u : Bool) (k : Nat) (next : List (List Nat)) (t : Tabs) (rest : List Nat) (A : List (Nat × Nat))
    (x : List (CutV × Nat)) (y : List (Nat × Nat)) (hints : List Nat) (a b z : Nat) :
    kidF u k (next.map withKey) t rest rest.length A x y hints a b z = kidOK u k next t rest A x y hints a b z := by
  funext kk
  have e : hintF u k (next.map withKey) t rest a b z kk.1 kk.2 = hintOK u k next t rest a b z kk.1 kk.2 := by
    funext i
    exact hintF_eq u k next t rest a b z kk.1 kk.2 i
  simp only [kidF,kidOK,bo_eq,anyF_eq,autoKillF_eq,sep2F_eq,cut2F_eq,e,Bool.or_assoc]
theorem pairF_eq (u : Bool) (k : Nat) (next : List (List Nat)) (t : Tabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) :
    pairF u k (next.map withKey) t s p hints = pairOK u k next t s p hints := by
  simp only [pairF,pairOK,frc_eq,fL_eq,fRF_eq,fHF_eq,allF_eq,anyF_eq,bo_eq,kidF_eq,mem1,Bool.or_assoc]
def fC {α : Type} : List CutV → (List CutV → α) → α
  | [],k => k []
  | c::l,k => frc c.1 fun d => frc c.2.1 fun L => frc c.2.2.1 fun p => fL c.2.2.2 fun P => fC l fun l => k ((d,L,p,P)::l)
theorem fC_eq {α : Type} (l : List CutV) (k : List CutV → α) : fC l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih => simp only [fC,frc_eq,fL_eq,ih]
def fN {α : Type} : List (List Nat) → (List (Nat × List Nat) → α) → α
  | [],k => k []
  | l::ls,k => fL l fun l => frc (keyOf l) fun q => fN ls fun r => k ((q,l)::r)
theorem fN_eq {α : Type} (l : List (List Nat)) (k : List (Nat × List Nat) → α) : fN l k = k (l.map withKey) := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih => simp only [fN,fL_eq,frc_eq,ih,List.map_cons,withKey]
def stF (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (nk : List (Nat × List Nat)) (st : StD) : Bool :=
  fL st.1 fun s => asc s && !(mem1 T s) && allZip (pairF u k nk t s) (pairs s) st.2
def levelF (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : List (List Nat)) (D : List StD) : Bool :=
  fC t.cuts fun c => fN next fun nk => allF (stF u T (c,t.2) k nk) D
theorem levelF_ok {u : Bool} {T : Nat} {t : Tabs} {k : Nat} {next : List (List Nat)} {D : List StD}
    (h : levelF u T t k next D = true) : levelOK u T t k next D = true := by
  have e : ∀ s : List Nat, pairF u k (next.map withKey) t s = pairOK u k next t s := by
    intro s
    funext p hints
    exact pairF_eq u k next t s p hints
  have e2 : stF u T t k (next.map withKey) = stOK u T t k next := by
    funext st
    simp only [stF,stOK,fL_eq,e]
  simp only [levelF,fC_eq,fN_eq,allF_eq] at h
  change D.all (stF u T t k (next.map withKey)) = true at h
  rw [e2] at h
  exact h
theorem levelStep {u R T E t k D' D} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hI : LevelN u T k D') (h : levelOK u T t k (D'.map Prod.fst) D = true) : LevelN u T (k+1) D := by
  intro st hst
  refine stStep hB ht ?_ (List.all_eq_true.mp h st hst)
  intro s hs
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hs
  exact hI q hq
theorem chunks {u : Bool} {T : Nat} {t : Tabs} {k : Nat} {next : List (List Nat)} (c : Nat) (D : List StD) (n : Nat) (hc : 0 < c)
    (hl : Nat.ble D.length (n*c) = true)
    (h : ∀ i, i < n → levelOK u T t k next ((D.drop (i*c)).take c) = true) : levelOK u T t k next D = true := by
  rw [levelOK,List.all_eq_true]
  intro x hx
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hx
  have hl' := Nat.le_of_ble_eq_true hl
  have hi : j / c < n := by
    rw [Nat.div_lt_iff_lt_mul hc]
    omega
  refine List.all_eq_true.mp (h _ hi) _ ?_
  have hm : j / c * c + j % c = j := by rw [Nat.mul_comm]; exact Nat.div_add_mod j c
  have hmod := Nat.mod_lt j hc
  refine List.mem_of_getElem? (i := j % c) ?_
  rw [List.getElem?_take_of_lt hmod,List.getElem?_drop,hm]
  exact List.getElem?_eq_getElem hj
theorem lowSearch {u R T E K D} (hB : baseOK T R E = true) (hI : LevelN u T K D)
    (h : (D.map Prod.fst).contains (R.map xN) = true) : LowN u R T (K+1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨q,hq,e⟩ := List.mem_map.mp h
  have := hI q hq
  rw [e] at this
  simpa only [rootsW,List.map_map,Function.comp_def] using this


def nth : List Nat → Nat → Nat
  | [],_ => 0
  | x::l,i => bif Nat.beq i 0 then x else nth l (Nat.pred i)
def rv {α : Type} (x : Nat) (k : Nat → Nat → α) : α :=
  frc (Nat.mod x 16) fun a => bif Nat.blt a 8 then k a (Nat.div x 16) else
    frc (Nat.mod (Nat.div x 16) 16) fun b => bif Nat.blt b 8 then k (Nat.add (Nat.sub a 8) (Nat.mul 8 b)) (Nat.div x 256) else
      k (Nat.add (Nat.add (Nat.sub a 8) (Nat.mul 8 (Nat.sub b 8))) (Nat.mul 64 (Nat.mod (Nat.div x 256) 16))) (Nat.div x 4096)
def rdS (P d : List Nat) : Nat → Nat → List Nat → List (List Nat)
  | 0,_,_ => []
  | f+1,x,acc => frc x fun x => bif Nat.beq x 0 then [] else rv x fun v y =>
      frc v fun v => bif Nat.beq v 0 then acc :: rdS P d f y d else frc (nth P (Nat.pred v)) fun h => rdS P d f y (h :: acc)

def w0 : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w1 : Nat := 0xcccccccccccccccccccccccccccccccc
def w2 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w3 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00
def w4 : Nat := 0xffff0000ffff0000ffff0000ffff0000
def w5 : Nat := 0x88888888888888888888888888888888
def w6 : Nat := 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w7 : Nat := 0x22222222222222222222222222222222
def w8 : Nat := 0x44444444444444444444444444444444
def w9 : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def wa : Nat := 0xfafafafafafafafafafafafafafafafa
def wb : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def wc : Nat := 0x50505050505050505050505050505050
def wd : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa00
def we : Nat := 0xffaaffaaffaaffaaffaaffaaffaaffaa
def wf : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa
def wg0 : Nat := 0x55005500550055005500550055005500
def wh : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa0000
def wi : Nat := 0xffffaaaaffffaaaaffffaaaaffffaaaa
def wj : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa
def wk : Nat := 0x55550000555500005555000055550000
def wl : Nat := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def wm : Nat := 0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def wn : Nat := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def wo : Nat := 0x30303030303030303030303030303030
def wp : Nat := 0xcc00cc00cc00cc00cc00cc00cc00cc00
def wq : Nat := 0xffccffccffccffccffccffccffccffcc
def wr : Nat := 0xcc00cc00cc00cc00cc00cc00cc00cc
def ws : Nat := 0x33003300330033003300330033003300
def wt : Nat := 0xcccc0000cccc0000cccc0000cccc0000
def wu : Nat := 0xffffccccffffccccffffccccffffcccc
def wv : Nat := 0xcccc0000cccc0000cccc0000cccc
def ww : Nat := 0x33330000333300003333000033330000
def wx : Nat := 0xf000f000f000f000f000f000f000f000
def wy : Nat := 0xfff0fff0fff0fff0fff0fff0fff0fff0
def wz : Nat := 0xf000f000f000f000f000f000f000f0
def wA : Nat := 0xf000f000f000f000f000f000f000f00
def wB : Nat := 0xf0f00000f0f00000f0f00000f0f00000
def wC : Nat := 0xfffff0f0fffff0f0fffff0f0fffff0f0
def wD : Nat := 0xf0f00000f0f00000f0f00000f0f0
def wE : Nat := 0xf0f00000f0f00000f0f00000f0f0000
def wF : Nat := 0xff000000ff000000ff000000ff000000
def wG : Nat := 0xffffff00ffffff00ffffff00ffffff00
def wH : Nat := 0xff000000ff000000ff000000ff00
def wI : Nat := 0xff000000ff000000ff000000ff0000
def wJ : Nat := 0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
def wK : Nat := 0x70707070707070707070707070707070
def wL : Nat := 0xeeee0000eeee0000eeee0000eeee0000
def wM : Nat := 0xeeee0000eeee0000eeee0000eeee
def wN : Nat := 0xecececececececececececececececec
def wO : Nat := 0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
def wP : Nat := 0xfa00fa00fa00fa00fa00fa00fa00fa00
def wQ : Nat := 0xfa00fa00fa00fa00fa00fa00fa00fa
def wR : Nat := 0xffffaa00ffffaa00ffffaa00ffffaa00
def wS : Nat := 0x55ff000055ff000055ff000055ff0000
def wT : Nat := 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
def wU : Nat := 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a
def wV : Nat := 0xffaaff00ffaaff00ffaaff00ffaaff00
def wW : Nat := 0x5500ff005500ff005500ff005500ff00
def wX : Nat := 0xcccc8888cccc8888cccc8888cccc8888
def wY : Nat := 0x33332222333322223333222233332222
def wZ : Nat := 0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def w10 : Nat := 0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a
def w11 : Nat := 0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
def w12 : Nat := 0x54545454545454545454545454545454
def w13 : Nat := 0xfc00fc00fc00fc00fc00fc00fc00fc00
def w14 : Nat := 0xfc00fc00fc00fc00fc00fc00fc00fc
def w15 : Nat := 0xfcfc0000fcfc0000fcfc0000fcfc0000
def w16 : Nat := 0xfcfc0000fcfc0000fcfc0000fcfc
def w17 : Nat := 0xaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaee
def w18 : Nat := 0xaa22aa22aa22aa22aa22aa22aa22aa22
def w19 : Nat := 0xf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fc
def w1a : Nat := 0xf030f030f030f030f030f030f030f030
def w1b : Nat := 0xbbaabbaabbaabbaabbaabbaabbaabbaa
def w1c : Nat := 0x88aa88aa88aa88aa88aa88aa88aa88aa
def w1d : Nat := 0xffff3300ffff3300ffff3300ffff3300
def w1e : Nat := 0xccff0000ccff0000ccff0000ccff0000
def w1f : Nat := 0xeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa
def w1g : Nat := 0x2222aaaa2222aaaa2222aaaa2222aaaa
def w1h : Nat := 0xfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0
def w1i : Nat := 0x3030f0f03030f0f03030f0f03030f0f0
def w1j : Nat := 0xffccff00ffccff00ffccff00ffccff00
def w1k : Nat := 0x3300ff003300ff003300ff003300ff00
def w1l : Nat := 0xaaaa8888aaaa8888aaaa8888aaaa8888
def w1m : Nat := 0x55554444555544445555444455554444
def w1n : Nat := 0xfaaafaaafaaafaaafaaafaaafaaafaaa
def w1o : Nat := 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa
def w1p : Nat := 0xfcccfcccfcccfcccfcccfcccfcccfccc
def w1q : Nat := 0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc
def w1r : Nat := 0xfffff000fffff000fffff000fffff000
def w1s : Nat := 0xfff00000fff00000fff00000fff0000
def w1t : Nat := 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
def w1u : Nat := 0x55505550555055505550555055505550
def w1v : Nat := 0xaaaafafaaaaafafaaaaafafaaaaafafa
def w1w : Nat := 0xaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0a
def w1x : Nat := 0xccccfcfcccccfcfcccccfcfcccccfcfc
def w1y : Nat := 0xcccc0c0ccccc0c0ccccc0c0ccccc0c0c
def w1z : Nat := 0xafafaaaaafafaaaaafafaaaaafafaaaa
def w1A : Nat := 0xa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaa
def w1B : Nat := 0xff0fff00ff0fff00ff0fff00ff0fff00
def w1C : Nat := 0xf000ff00f000ff00f000ff00f000ff00
def w1D : Nat := 0xffaaaaaaffaaaaaaffaaaaaaffaaaaaa
def w1E : Nat := 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa
def w1F : Nat := 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa00
def w1G : Nat := 0x55555500555555005555550055555500
def w1H : Nat := 0xcccccc00cccccc00cccccc00cccccc00
def w1I : Nat := 0x33333300333333003333330033333300
def w1J : Nat := 0xf0f0f000f0f0f000f0f0f000f0f0f000
def w1K : Nat := 0xf0f0f000f0f0f000f0f0f000f0f0f00
def w1L : Nat := 0x66666666666666666666666666666666
def w1M : Nat := 0x5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a
def w1N : Nat := 0x55aa55aa55aa55aa55aa55aa55aa55aa
def w1O : Nat := 0x5555aaaa5555aaaa5555aaaa5555aaaa
def w1P : Nat := 0x33cc33cc33cc33cc33cc33cc33cc33cc
def w1Q : Nat := 0xf0ff0f00f0ff0f00f0ff0f00f0ff0f0
def w1R : Nat := 0xffffffff00000000ffffffff00000000
def w1S : Nat := 0xffffffffaaaaaaaaffffffffaaaaaaaa
def w1T : Nat := 0xaaaaaaaa00000000aaaaaaaa
def w1U : Nat := 0xffffffffccccccccffffffffcccccccc
def w1V : Nat := 0xcccccccc00000000cccccccc
def w1W : Nat := 0xfffffffff0f0f0f0fffffffff0f0f0f0
def w1X : Nat := 0xf0f0f0f000000000f0f0f0f0
def w1Y : Nat := 0xffff0000aaaa0000ffff0000aaaa0000
def w1Z : Nat := 0xff00ff00cc00cc00ff00ff00cc00cc00
def w20 : Nat := 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c
def w21 : Nat := 0x33333030333330303333303033333030
def w22 : Nat := 0xddccddccddccddccddccddccddccddcc
def w23 : Nat := 0xf5f5f0f0f5f5f0f0f5f5f0f0f5f5f0f0
def w24 : Nat := 0xf3f3f0f0f3f3f0f0f3f3f0f0f3f3f0f0
def w25 : Nat := 0xffff0f00ffff0f00ffff0f00ffff0f00
def w26 : Nat := 0xf0000000f0000000f0000000f00
def w27 : Nat := 0xff00f000ff00f000ff00f000ff00f000
def w28 : Nat := 0xffccccccffccccccffccccccffcccccc
def w29 : Nat := 0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0
def w2a : Nat := 0xf0fff0f0f0fff0f0f0fff0f0f0fff0f0
def w2b : Nat := 0xffffffffffffffff0000000000000000
def w2c : Nat := 0xffffffffffffffffaaaaaaaaaaaaaaaa
def w2d : Nat := 0x55555555555555550000000000000000
def w2e : Nat := 0xcccccccccccccccc0000000000000000
def w2f : Nat := 0xcccccccccccccccc
def w2g : Nat := 0xf0f0f0f0f0f0f0f00000000000000000
def w2h : Nat := 0xf0f0f0f0f0f0f0f0
def w2i : Nat := 0xffffffffffff0000ffffffffffff0000
def w2j : Nat := 0xffff000000000000ffff0000
def w2k : Nat := 0xffff0000ffff00000000000000000000
def w2l : Nat := 0xffffffffffffffffffff0000ffff0000
def w2m : Nat := 0xffff0000ffff0000
def w2n : Nat := 0xffff0000ffff0000000000000000
def w2o : Nat := 0xffffffffffffffffffffffff00000000
def w2p : Nat := 0xffffffff0000000000000000
def w2q : Nat := 0xffffffffffffaaaaffffffffffffaaaa
def w2r : Nat := 0xffffaaaa00000000ffffaaaa
def w2s : Nat := 0xffffaaaaffffaaaa0000000000000000
def w2t : Nat := 0xffffffffffffffffffffaaaaffffaaaa
def w2u : Nat := 0xffffaaaaffffaaaa
def w2v : Nat := 0x5555000055550000000000000000
def w2w : Nat := 0xffffffff55550000ffffffff55550000
def w2x : Nat := 0xffffffffffffffff5555000055550000
def w2y : Nat := 0xaaaaffffaaaaffff0000000000000000
def w2z : Nat := 0xffff0000aaaa0000ffff0000aaaa
def w2A : Nat := 0xffffffffaaaaaaaa0000000000000000
def w2B : Nat := 0xffffffffffffffffffffffffaaaaaaaa
def w2C : Nat := 0xffffffffaaaaaaaa
def w2D : Nat := 0x555555550000000000000000
def w2E : Nat := 0xffff0000ffff0000aaaa0000aaaa
def w2F : Nat := 0xffffffff00000000aaaaaaaa
def w2G : Nat := 0xffff5555ffff5555ffff0000ffff0000
def w2H : Nat := 0xffffffff55555555ffffffff00000000
def w2I : Nat := 0xffffc0c0ffffc0c0ffffc0c0ffffc0c0
def w2J : Nat := 0xc0c00000c0c00000c0c00000c0c0
def w2K : Nat := 0xc0c0c0c0c0c0c0c00000000000000000
def w2L : Nat := 0xffffffffffffffffc0c0c0c0c0c0c0c0
def w2M : Nat := 0xc0c0c0c0c0c0c0c0
def w2N : Nat := 0x3f3f3f3f3f3f3f3f0000000000000000
def w2O : Nat := 0xffffffffcccc0000ffffffffcccc0000
def w2P : Nat := 0xffffffffffffffffcccc0000cccc0000
def w2Q : Nat := 0x3333ffff3333ffff0000000000000000
def w2R : Nat := 0xf0f03030f0f03030f0f03030f0f03030
def w2S : Nat := 0xffffffff0000ccccffffffff0000cccc
def w2T : Nat := 0xcccc000000000000cccc
def w2U : Nat := 0xcccc0000cccc0000000000000000
def w2V : Nat := 0xffffffffffffffff0000cccc0000cccc
def w2W : Nat := 0xcccc0000cccc
def w2X : Nat := 0xffff3333ffff33330000000000000000
def w2Y : Nat := 0xffff0000ffffccccffff0000ffffcccc
def w2Z : Nat := 0xcccccccc0000000000000000
def w30 : Nat := 0xffffffffffffffff00000000cccccccc
def w31 : Nat := 0xcccccccc
def w32 : Nat := 0xffffffff333333330000000000000000
def w33 : Nat := 0x3030303030303030f0f0f0f0f0f0f0f0
def w34 : Nat := 0xffffccccffffccccffff0000ffff0000
def w35 : Nat := 0x3333000033330000ffff0000ffff0000
def w36 : Nat := 0xffffffffccccccccffffffff00000000
def w37 : Nat := 0xaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeee
def w38 : Nat := 0xf0f0f0f0f0f0f0f03030303030303030
def w39 : Nat := 0xffff0000ffff0000ffffccccffffcccc
def w3a : Nat := 0xffffffff00000000ffffffffcccccccc
def w3b : Nat := 0xc0ccccc0c0ccccc0c0ccccc0c0ccccc
def w3c : Nat := 0xfffffffffffffffff0f00000f0f00000
def w3d : Nat := 0xf0fffff0f0fffff0000000000000000
def w3e : Nat := 0xf0f00000f0f00000000000000000
def w3f : Nat := 0xffffffffffffffff0000f0f00000f0f0
def w3g : Nat := 0xf0f00000f0f0
def w3h : Nat := 0xffff0f0fffff0f0f0000000000000000
def w3i : Nat := 0xc0c0c0c0c0c0c0ccccccccccccccccc
def w3j : Nat := 0xfffff0f0fffff0f0ffff0000ffff0000
def w3k : Nat := 0xcccccccccccccccc0c0c0c0c0c0c0c0c
def w3l : Nat := 0xffff0000ffff0000fffff0f0fffff0f0
def w3m : Nat := 0x55555555555500005555555555550000
def w3n : Nat := 0xcccccccccccc0000cccccccccccc0000
def w3o : Nat := 0xffffffffffff00000000000000000000
def w3p : Nat := 0xffffffffffffffffffffffffffff0000
def w3q : Nat := 0xffffffffffff0000
def w3r : Nat := 0xffff0000000000000000
def w3s : Nat := 0xaaaaaaaaffffaaaaaaaaaaaaffffaaaa
def w3t : Nat := 0xcccccccc0000cccccccccccc0000cccc
def w3u : Nat := 0xffffffffffffffff00000000ffff0000
def w3v : Nat := 0xffffffff0000ffff0000000000000000
def w3w : Nat := 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaa
def w3x : Nat := 0xcccc0000cccccccccccccccccccc
def w3y : Nat := 0xf0f00000f0f0f0f0f0f0f0f0f0f0
def w3z : Nat := 0xffffffffffff0000ffffffff00000000
def w3A : Nat := 0xaaaaaaaaaaaaaaaaaaaa0000aaaa0000
def w3B : Nat := 0x55555555555555555555000055550000
def w3C : Nat := 0xcccccccccccccccccccc0000cccc0000
def w3D : Nat := 0xf0f0f0f0f0f0f0f0f0f00000f0f00000
def w3E : Nat := 0xffffffff00000000ffff0000
def w3F : Nat := 0xaaaaaaaaaaaaaaaaffffaaaaffffaaaa
def w3G : Nat := 0xcccccccccccccccc0000cccc0000cccc
def w3H : Nat := 0xf0f0f0f0f0f0f0f00000f0f00000f0f0
def w3I : Nat := 0xffffffff00000000ffffffffffff0000
def w3J : Nat := 0xaaaaffffaaaaffffaaaaaaaaaaaaaaaa
def w3K : Nat := 0xcccc0000cccc0000cccccccccccccccc
def w3L : Nat := 0xf0f00000f0f00000f0f0f0f0f0f0f0f0
def w3M : Nat := 0xffffffff0000ffffffffffff00000000
def w3N : Nat := 0x55555555555555555555555500000000
def w3O : Nat := 0xcccccccccccccccccccccccc00000000
def w3P : Nat := 0xffff0000
def w3Q : Nat := 0xffff0000ffff0000ffff00000000
def w3R : Nat := 0xaaaaaaaaffffffffaaaaaaaaaaaaaaaa
def w3S : Nat := 0xcccccccc00000000cccccccccccccccc
def w3T : Nat := 0xffff0000ffffffffffff0000ffff0000
def w3U : Nat := 0xffff000000000000ffff0000ffff0000
def w3V : Nat := 0xffffffffffffaaaa0000000000000000
def w3W : Nat := 0xffffffffffffaaaa
def w3X : Nat := 0x505000005050f0f0f0f0f0f0f0f0
def w3Y : Nat := 0xffffffffffffffffffffffff55550000
def w3Z : Nat := 0xffff0000aaaa
def w40 : Nat := 0xffffffffaaaaaaaaffff0000aaaa0000
def w41 : Nat := 0x50505050f0f0f0f0f0f0f0f0
def w42 : Nat := 0xffffffffffffaaaaffff0000ffff0000
def w43 : Nat := 0xffffffffffff5555ffffffffffff0000
def w44 : Nat := 0xaaaaaaaaaaaa0000ffffffffffff0000
def w45 : Nat := 0xffffffffffffffffffffc0c0ffffc0c0
def w46 : Nat := 0xffffffffffffffff0000c0c00000c0c0
def w47 : Nat := 0xffff0000ffff0000c0c00000c0c0
def w48 : Nat := 0xaaaaaaaaaaaaaaaaeaeaeaeaeaeaeaea
def w49 : Nat := 0xffffffff00000000ffffffffc0c0c0c0
def w4a : Nat := 0xffff3f3fffff3f3fffff0000ffff0000
def w4b : Nat := 0x3f3f3f3f3f3f3f3f3f3f00003f3f0000
def w4c : Nat := 0xc0c0ffffc0c0ffffc0c0c0c0c0c0c0c0
def w4d : Nat := 0xffffffffffffffffffffffffcccc0000
def w4e : Nat := 0xffffffffcccc0000
def w4f : Nat := 0xffffffff00000000cccc0000
def w4g : Nat := 0xcccc0000ffffffffcccc0000cccc0000
def w4h : Nat := 0xffffffff0000cccc
def w4i : Nat := 0xffffffffffffffff000000000000cccc
def w4j : Nat := 0xffffffff000000000000cccc
def w4k : Nat := 0xaaaaaaaaaaaaaaaaaaaaeeeeaaaaeeee
def w4l : Nat := 0xffffffff00000000ffffffff0000cccc
def w4m : Nat := 0xffffbbbbffffbbbbaaaaaaaaaaaaaaaa
def w4n : Nat := 0xc0c00000c0c0f0f0f0f0f0f0f0f0
def w4o : Nat := 0x55550000555544445555000055554444
def w4p : Nat := 0xf0f00000f0f0c0c0f0f00000f0f0c0c0
def w4q : Nat := 0xffff0000ffffcccc
def w4r : Nat := 0xffff0000ffffccccffff0000ffff0000
def w4s : Nat := 0xffff0000ffff000000000000cccc
def w4t : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaeeeeeeee
def w4u : Nat := 0xffff0000ffff0000ffff0000ffffcccc
def w4v : Nat := 0xffffffffbbbbbbbbaaaaaaaaaaaaaaaa
def w4w : Nat := 0xc0c0c0c0f0f0f0f0f0f0f0f0
def w4x : Nat := 0xffffffffffff3333ffff0000ffff0000
def w4y : Nat := 0x55554444555544445555000055550000
def w4z : Nat := 0xffffffffffffccccffffffffffff0000
def w4A : Nat := 0xffffcccc00000000ffff0000
def w4B : Nat := 0x3333333333330000ffffffffffff0000
def w4C : Nat := 0xccccccccffffcccc00000000ffff0000
def w4D : Nat := 0xccccccccccccccccffff0000ffff0000
def w4E : Nat := 0xffff000000000000ffffcccc
def w4F : Nat := 0xffff000000000000ffff0000cccc
def w4G : Nat := 0x55555555555555555050000050500000
def w4H : Nat := 0xffffffffffffffffcccc0c0ccccc0c0c
def w4I : Nat := 0xaaaaaaaaaaaaaaaaaaaafafaaaaafafa
def w4J : Nat := 0xffffccccffffccccffff0c0cffff0c0c
def w4K : Nat := 0xeeeeeeeeeeeeaaaaeeeeeeeeeeeeaaaa
def w4L : Nat := 0xffffffffffffffffcccccccccccc0000
def w4M : Nat := 0xffffffffffffaaaaaaaaaaaaaaaaaaaa
def w4N : Nat := 0xcccccccccccccccccccc
def w4O : Nat := 0xf0f0f0f0f0f0f0f0f0f0
def w4P : Nat := 0x55555555555555555555555555550000
def w4Q : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000
def w4R : Nat := 0xcccc00000000cccccccc
def w4S : Nat := 0xffff0000ffffffff0000ffff0000
def w4T : Nat := 0xa0a0a0a0a0a0a0a0a0a0f0f0a0a0f0f0
def w4U : Nat := 0xffffffffccccccccffffffffcccc0000
def w4V : Nat := 0xffffffff00000000ffff0000ffff0000
def w4W : Nat := 0xffffffffffff0000ffff0000
def w4X : Nat := 0xeeeeaaaaeeeeaaaaeeeeeeeeeeeeeeee
def w4Y : Nat := 0xffffccccffffccccffffccccffff0000
def w4Z : Nat := 0xeeeeeeeeaaaaaaaaeeeeeeeeeeeeeeee
def w50 : Nat := 0xaaaa0000aaaaaaaaaaaa0000aaaa0000
def w51 : Nat := 0x55550000555555555555000055550000
def w52 : Nat := 0x3333333333333333c0c0c0c0c0c0c0c0
def w53 : Nat := 0xffffffffffffffff0000
def w54 : Nat := 0xaaaaaaaaaaaaaaaaaaaaffffaaaa0000
def w55 : Nat := 0xcccccccc00000000cccccccc00000000
def w56 : Nat := 0xf0f0f0f000000000f0f0f0f000000000
def w57 : Nat := 0xeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaa
def w58 : Nat := 0xfcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0
def w59 : Nat := 0xffccffccff00ff00ffccffccff00ff00
def w5a : Nat := 0xffffccccffff0000ffffccccffff0000
def w5b : Nat := 0xfafafafaaaaaaaaafafafafaaaaaaaaa
def w5c : Nat := 0xfcfcfcfcccccccccfcfcfcfccccccccc
def w5d : Nat := 0xfff0fff0ff00ff00fff0fff0ff00ff00
def w5e : Nat := 0xfffff0f0ffff0000fffff0f0ffff0000
def w5f : Nat := 0xff00ff0000000000ff00ff0000000000
def w5g : Nat := 0xffffffffff00ff00ffffffffff00ff00
def w5h : Nat := 0xffff000000000000ffff000000000000
def w5i : Nat := 0xffffffffcc00cc00ffffffffcc00cc00
def w5j : Nat := 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0
def w5k : Nat := 0xffffcccc00000000ffffcccc00000000
def w5l : Nat := 0xffff0000cccc0000ffff0000cccc0000
def w5m : Nat := 0xffccffccccccccccffccffcccccccccc
def w5n : Nat := 0xcccccccccc00cc00cccccccccc00cc00
def w5o : Nat := 0xf0f0f0f0f000f000f0f0f0f0f000f000
def w5p : Nat := 0xffff0000ff000000ffff0000ff000000
def w5q : Nat := 0xffffccccccccccccffffcccccccccccc
def w5r : Nat := 0xffffff00ff00ff00ffffff00ff00ff00
def w5s : Nat := 0xff00ff0000000000ff00ff00000000
def w5t : Nat := 0xaa000000aa000000aa000000aa0000
def w5u : Nat := 0xff550000ff550000ff550000ff550000
def w5v : Nat := 0x22aa22aa22aa22aa22aa22aa22aa22aa
def w5w : Nat := 0xaaaa2222aaaa2222aaaa2222aaaa2222
def w5x : Nat := 0xcc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0c
def w5y : Nat := 0xcccccc00cccccc00cccccc00cccccc
def w5z : Nat := 0xf0f0f000f0f0f000f0f0f000f0f0f0
def w5A : Nat := 0xaaaa00aaaaaa00aaaaaa00aaaaaa00aa
def w5B : Nat := 0xaaaaaaaaaaaaaaaa0000000000000000
def w5C : Nat := 0xffffffffffffffffcccccccccccccccc
def w5D : Nat := 0xff00ff00ff00ff000000000000000000
def w5E : Nat := 0xffffffffffffffffff00ff00ff00ff00
def w5F : Nat := 0xffff8888ffff8888ffff8888ffff8888
def w5G : Nat := 0xffffffff88888888ffffffff88888888
def w5H : Nat := 0xffffffffffffffff8888888888888888
def w5I : Nat := 0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
def w5J : Nat := 0xeeeeeeeeeeeeeeee0000000000000000
def w5K : Nat := 0xffffa0a0ffffa0a0ffffa0a0ffffa0a0
def w5L : Nat := 0xffffffffa0a0a0a0ffffffffa0a0a0a0
def w5M : Nat := 0xffffffffffffffffa0a0a0a0a0a0a0a0
def w5N : Nat := 0xffffffffffffffffaa00aa00aa00aa00
def w5O : Nat := 0xcc88cc88cc88cc88cc88cc88cc88cc88
def w5P : Nat := 0xffaa0000ffaa0000ffaa0000ffaa0000
def w5Q : Nat := 0xffaaffaaffaaffaa0000000000000000
def w5R : Nat := 0xeeeecccceeeecccceeeecccceeeecccc
def w5S : Nat := 0xffffffffaaaa0000ffffffffaaaa0000
def w5T : Nat := 0xffffffffffffffffaaaa0000aaaa0000
def w5U : Nat := 0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0
def w5V : Nat := 0xff00aa00ff00aa00ff00aa00ff00aa00
def w5W : Nat := 0xcccccccc88888888cccccccc88888888
def w5X : Nat := 0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0
def w5Y : Nat := 0xffaaffaaffaaffaaff00ff00ff00ff00
def w5Z : Nat := 0xffffaaaaffffaaaaffff0000ffff0000
def w60 : Nat := 0xffffffffaaaaaaaaffffffff00000000
def w61 : Nat := 0xcccccccccccccccc8888888888888888
def w62 : Nat := 0xf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0
def w63 : Nat := 0xff00ff00ff00ff00aa00aa00aa00aa00
def w64 : Nat := 0xffff0000ffff0000aaaa0000aaaa0000
def w65 : Nat := 0xffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0
def w66 : Nat := 0xc0c00000c0c00000c0c00000c0c00000
def w67 : Nat := 0xffffffffc0c0c0c0ffffffffc0c0c0c0
def w68 : Nat := 0xeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
def w69 : Nat := 0xffffcc00ffffcc00ffffcc00ffffcc00
def w6a : Nat := 0xffffffffffffffffcc00cc00cc00cc00
def w6b : Nat := 0xffcc0000ffcc0000ffcc0000ffcc0000
def w6c : Nat := 0xffccffccffccffcc0000000000000000
def w6d : Nat := 0xcccc0000cccc00000000000000000000
def w6e : Nat := 0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0
def w6f : Nat := 0xffffccccffffcccc0000000000000000
def w6g : Nat := 0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0
def w6h : Nat := 0xffffffffcccccccc0000000000000000
def w6i : Nat := 0xeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaa
def w6j : Nat := 0xffccffccffccffccff00ff00ff00ff00
def w6k : Nat := 0xf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0
def w6l : Nat := 0xffff0000ffff0000cccc0000cccc0000
def w6m : Nat := 0xfffffffffffffffff000f000f000f000
def w6n : Nat := 0xfafaaaaafafaaaaafafaaaaafafaaaaa
def w6o : Nat := 0xfcfcccccfcfcccccfcfcccccfcfccccc
def w6p : Nat := 0xfff0ff00fff0ff00fff0ff00fff0ff00
def w6q : Nat := 0xfffffffff0f00000fffffffff0f00000
def w6r : Nat := 0xf0f00000f0f000000000000000000000
def w6s : Nat := 0xfafafafafafafafaaaaaaaaaaaaaaaaa
def w6t : Nat := 0xfcfcfcfcfcfcfcfccccccccccccccccc
def w6u : Nat := 0xfff0fff0fff0fff0ff00ff00ff00ff00
def w6v : Nat := 0xfffffffff0f0f0f0ffffffff00000000
def w6w : Nat := 0xffffffffffffffffff000000ff000000
def w6x : Nat := 0xffffff00ffffff000000000000000000
def w6y : Nat := 0xffaaffaaffaaffaaaaaaaaaaaaaaaaaa
def w6z : Nat := 0xffffff00ffffff00ffff0000ffff0000
def w6A : Nat := 0xcccccccccccccccccc00cc00cc00cc00
def w6B : Nat := 0xf0f0f0f0f0f0f0f0f000f000f000f000
def w6C : Nat := 0xffff0000ffff0000ff000000ff000000
def w6D : Nat := 0xaaaaaaaaaaaa0000aaaaaaaaaaaa0000
def w6E : Nat := 0xffffffffffffccccffffffffffffcccc
def w6F : Nat := 0xf0f0f0f0f0f00000f0f0f0f0f0f00000
def w6G : Nat := 0xffffccccffffcccccccccccccccccccc
def w6H : Nat := 0xfffff0f0fffff0f0f0f0f0f0f0f0f0f0
def w6I : Nat := 0xffffff00ffffff00ff00ff00ff00ff00
def w6J : Nat := 0xffffffffffffffffffffccccffffcccc
def w6K : Nat := 0xff00ff00ff00ff00ff000000ff000000
def w6L : Nat := 0xffffffffffffffffffffff00ffffff00
def w6M : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaa00000000
def w6N : Nat := 0xffffffffffffffffffffffffcccccccc
def w6O : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f000000000
def w6P : Nat := 0xffff0000ffff0000ffff000000000000
def w6Q : Nat := 0xffffffffffff8888ffffffffffff8888
def w6R : Nat := 0xffffffffffffffffffff8888ffff8888
def w6S : Nat := 0xffffffffffffffffffffffff88888888
def w6T : Nat := 0xff888888ff888888ff888888ff888888
def w6U : Nat := 0xff88ff88ff88ff888888888888888888
def w6V : Nat := 0xffff8888ffff88888888888888888888
def w6W : Nat := 0xffffe0e0ffffe0e0ffffe0e0ffffe0e0
def w6X : Nat := 0xffffffffe0e0e0e0ffffffffe0e0e0e0
def w6Y : Nat := 0xffffffffffffffffe0e0e0e0e0e0e0e0
def w6Z : Nat := 0xe000e000e000e000e000e000e000e000
def w70 : Nat := 0xffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0
def w71 : Nat := 0xe0e00000e0e00000e0e00000e0e00000
def w72 : Nat := 0xe0e0e0e0e0e0e0e00000000000000000
def w73 : Nat := 0xffffffffeeee0000ffffffffeeee0000
def w74 : Nat := 0xffffffffffffffffeeee0000eeee0000
def w75 : Nat := 0xffffeeeeffffeeeeffff0000ffff0000
def w76 : Nat := 0xffffffffeeeeeeeeffffffff00000000
def w77 : Nat := 0xeeeeee00eeeeee00eeeeee00eeeeee00
def w78 : Nat := 0xeeeeeeeeeeeeeeeeee00ee00ee00ee00
def w79 : Nat := 0xeeeeeeeeeeee0000eeeeeeeeeeee0000
def w7a : Nat := 0xeeeeeeeeeeeeeeeeeeee0000eeee0000
def w7b : Nat := 0xeeeeeeeeeeeeeeeeeeeeeeee00000000
def w7c : Nat := 0xffffffffffffa0a0ffffffffffffa0a0
def w7d : Nat := 0xffffffffffffffffffffa0a0ffffa0a0
def w7e : Nat := 0xffffffffffffffffffffffffa0a0a0a0
def w7f : Nat := 0xffffa0a0ffffa0a0a0a0a0a0a0a0a0a0
def w7g : Nat := 0xffffffffffffffffffffaa00ffffaa00
def w7h : Nat := 0xffffaa00ffffaa00aa00aa00aa00aa00
def w7i : Nat := 0xc080c080c080c080c080c080c080c080
def w7j : Nat := 0xffffcc88ffffcc88ffffcc88ffffcc88
def w7k : Nat := 0xffffffffffffffffcc88cc88cc88cc88
def w7l : Nat := 0xfffff0a0fffff0a0fffff0a0fffff0a0
def w7m : Nat := 0xfffffffffffffffff0a0f0a0f0a0f0a0
def w7n : Nat := 0xffffffffffffffffffaa0000ffaa0000
def w7o : Nat := 0xffffffaaffffffaaffff0000ffff0000
def w7p : Nat := 0xffaaffaaffaaffaaffaa0000ffaa0000
def w7q : Nat := 0xffffffffffffffffffffffffaaaa0000
def w7r : Nat := 0xffaaff00ffaaff00aaaa0000aaaa0000
def w7s : Nat := 0xc0c08080c0c08080c0c08080c0c08080
def w7t : Nat := 0xffffffffcccc8888ffffffffcccc8888
def w7u : Nat := 0xffffffffffffffffcccc8888cccc8888
def w7v : Nat := 0xfffffffff0f0a0a0fffffffff0f0a0a0
def w7w : Nat := 0xfffffffffffffffff0f0a0a0f0f0a0a0
def w7x : Nat := 0xffffaaaaffffaaaaff00aa00ff00aa00
def w7y : Nat := 0xcccccccccccc8888cccccccccccc8888
def w7z : Nat := 0xf0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0
def w7A : Nat := 0xffffffaaffffffaaff00ff00ff00ff00
def w7B : Nat := 0xffffffffffffaaaaffffffff00000000
def w7C : Nat := 0xcccccccccccccccccccc8888cccc8888
def w7D : Nat := 0xf0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0
def w7E : Nat := 0xffffaaaaffffaaaaffffaaaa00000000
def w7F : Nat := 0xc0c0c0c080808080c0c0c0c080808080
def w7G : Nat := 0xffffccccffff8888ffffccccffff8888
def w7H : Nat := 0xffffffffffffffffcccccccc88888888
def w7I : Nat := 0xfffff0f0ffffa0a0fffff0f0ffffa0a0
def w7J : Nat := 0xfffffffffffffffff0f0f0f0a0a0a0a0
def w7K : Nat := 0xffffffffffffffffffff0000aaaa0000
def w7L : Nat := 0xcccccccccccccccccccccccc88888888
def w7M : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0
def w7N : Nat := 0xffffffffffffaaaaffffffffffff0000
def w7O : Nat := 0xffaaaaaaffaaaaaaff000000ff000000
def w7P : Nat := 0xc0c0c0c0c0c0c0c08080808080808080
def w7Q : Nat := 0xffffccccffffccccffff8888ffff8888
def w7R : Nat := 0xffffffffccccccccffffffff88888888
def w7S : Nat := 0xfffff0f0fffff0f0ffffa0a0ffffa0a0
def w7T : Nat := 0xfffffffff0f0f0f0ffffffffa0a0a0a0
def w7U : Nat := 0xffffff00ffffff00aaaaaa00aaaaaa00
def w7V : Nat := 0xffffffffffff0000aaaaaaaaaaaa0000
def w7W : Nat := 0xffffffffffff0000ffffffffaaaa0000
def w7X : Nat := 0xeaeaaaaaeaeaaaaaeaeaaaaaeaeaaaaa
def w7Y : Nat := 0xffc0ff00ffc0ff00ffc0ff00ffc0ff00
def w7Z : Nat := 0xffffffffc0c00000ffffffffc0c00000
def w80 : Nat := 0xffffffffffffffffc0c00000c0c00000
def w81 : Nat := 0xffffffffffffc0c0ffffffffffffc0c0
def w82 : Nat := 0xff00ff00c000c000ff00ff00c000c000
def w83 : Nat := 0xffffffffffffffffffffffffc0c0c0c0
def w84 : Nat := 0xffffc0c0ffffc0c0ffff0000ffff0000
def w85 : Nat := 0xffffffffc0c0c0c0ffffffff00000000
def w86 : Nat := 0xc0c0c000c0c0c000c0c0c000c0c0c000
def w87 : Nat := 0xc0c0c0c0c0c0c0c0c000c000c000c000
def w88 : Nat := 0xc0c0c0c0c0c00000c0c0c0c0c0c00000
def w89 : Nat := 0xffffc0c0ffffc0c0c0c0c0c0c0c0c0c0
def w8a : Nat := 0xc0c0c0c0c0c0c0c0c0c00000c0c00000
def w8b : Nat := 0xc0c0c0c0c0c0c0c0c0c0c0c000000000
def w8c : Nat := 0xf0f0c000f0f0c000f0f0c000f0f0c000
def w8d : Nat := 0xffffffffffffffffffffcc00ffffcc00
def w8e : Nat := 0xffffcc00ffffcc00cc00cc00cc00cc00
def w8f : Nat := 0xfffff0c0fffff0c0fffff0c0fffff0c0
def w8g : Nat := 0xfffffffffffffffff0c0f0c0f0c0f0c0
def w8h : Nat := 0xffffffffffffffffffcc0000ffcc0000
def w8i : Nat := 0xffffffccffffffccffff0000ffff0000
def w8j : Nat := 0xffccffccffccffccffcc0000ffcc0000
def w8k : Nat := 0xe0e0a0a0e0e0a0a0e0e0a0a0e0e0a0a0
def w8l : Nat := 0xee00aa00ee00aa00ee00aa00ee00aa00
def w8m : Nat := 0xeeeeaaaaeeeeaaaa0000000000000000
def w8n : Nat := 0xf0f0f0f0c0c00000f0f0f0f0c0c00000
def w8o : Nat := 0xeeeeaaaaeeeeaaaaaaaaaaaaaaaaaaaa
def w8p : Nat := 0xffffffffcccc0000ffffffff00000000
def w8q : Nat := 0xf0f0f0f0f0f0f0f0c0c00000c0c00000
def w8r : Nat := 0xfcccf000fcccf000fcccf000fcccf000
def w8s : Nat := 0xfcfcf0f0fcfcf0f0cccc0000cccc0000
def w8t : Nat := 0xffccff00ffccff00cccc0000cccc0000
def w8u : Nat := 0xfffffffff0f0c0c0fffffffff0f0c0c0
def w8v : Nat := 0xfffffffffffffffff0f0c0c0f0f0c0c0
def w8w : Nat := 0xf000c000f000c000f000c000f000c000
def w8x : Nat := 0xfff0ffc0fff0ffc0fff0ffc0fff0ffc0
def w8y : Nat := 0xf0f0c0c0f0f0c0c00000000000000000
def w8z : Nat := 0xffffccccffffccccff00cc00ff00cc00
def w8A : Nat := 0xffffffffffffccccffffffff00000000
def w8B : Nat := 0xffffccccffffccccffffcccc00000000
def w8C : Nat := 0xfffff0f0ffffc0c0fffff0f0ffffc0c0
def w8D : Nat := 0xfffffffffffffffff0f0f0f0c0c0c0c0
def w8E : Nat := 0xffffffffffffffffffff0000cccc0000
def w8F : Nat := 0xffffffffccccccccffff0000cccc0000
def w8G : Nat := 0xffffffffffffccccffff0000ffff0000
def w8H : Nat := 0xe0e0e0e0e0e0e0e0a0a0a0a0a0a0a0a0
def w8I : Nat := 0xaaaa8888aaaa8888aaaa0000aaaa0000
def w8J : Nat := 0xf0f0c0c0f0f0c0c0f0f00000f0f00000
def w8K : Nat := 0xf0f0f0f0c0c0c0c0f0f0f0f000000000
def w8L : Nat := 0xfcccfcccfcccfcccf000f000f000f000
def w8M : Nat := 0xfcfcccccfcfcccccf0f00000f0f00000
def w8N : Nat := 0xffccccccffccccccff000000ff000000
def w8O : Nat := 0xfffff0f0fffff0f0ffffc0c0ffffc0c0
def w8P : Nat := 0xfffffffff0f0f0f0ffffffffc0c0c0c0
def w8Q : Nat := 0xffffff00ffffff00cccccc00cccccc00
def w8R : Nat := 0xffffffffffff0000cccccccccccc0000
def w8S : Nat := 0xffffaaaaffffaaaaeeeeaaaaeeeeaaaa
def w8T : Nat := 0xffffffffffff0000ffffffffcccc0000
def w8U : Nat := 0xc888c888c888c888c888c888c888c888
def w8V : Nat := 0xccccc000ccccc000ccccc000ccccc000
def w8W : Nat := 0xfffffffffffffffffffff000fffff000
def w8X : Nat := 0xccccccccccccccccc000c000c000c000
def w8Y : Nat := 0xfffff000fffff000f000f000f000f000
def w8Z : Nat := 0xc8c88888c8c88888c8c88888c8c88888
def w90 : Nat := 0xccccccccc0c00000ccccccccc0c00000
def w91 : Nat := 0xfffffffffffffffffffffffff0f00000
def w92 : Nat := 0xfafaaaaafafaaaaaaaaaaaaaaaaaaaaa
def w93 : Nat := 0xfffffffff0f00000ffffffff00000000
def w94 : Nat := 0xaaaaaaaaaaaaaaaaa0a00000a0a00000
def w95 : Nat := 0xccccccccccccccccc0c00000c0c00000
def w96 : Nat := 0xc8c8c8c8c8c8c8c88888888888888888
def w97 : Nat := 0xccccc0c0ccccc0c0cccc0000cccc0000
def w98 : Nat := 0xfffffffffffff0f0ffffffffffff0000
def w99 : Nat := 0xccccccccc0c0c0c0cccccccc00000000
def w9a : Nat := 0xcc888888cc888888cc888888cc888888
def w9b : Nat := 0xcccccccccccccccccc000000cc000000
def w9c : Nat := 0xffffffffffffffffcccccc00cccccc00
def w9d : Nat := 0xfffffffffffffffff0f0f000f0f0f000
def w9e : Nat := 0xa0a0a000a0a0a000a0a0a000a0a0a000
def w9f : Nat := 0xfafafaaafafafaaafafafaaafafafaaa
def w9g : Nat := 0xfcfcfcccfcfcfcccfcfcfcccfcfcfccc
def w9h : Nat := 0xf0f0f000f0f0f0000000000000000000
def w9i : Nat := 0xcc88cc88cc88cc888888888888888888
def w9j : Nat := 0xcccccc00cccccc00cccc0000cccc0000
def w9k : Nat := 0xffffccccffffccccffffcc00ffffcc00
def w9l : Nat := 0xfffff0f0fffff0f0fffff000fffff000
def w9m : Nat := 0xeeeeeeeeeeeecccceeeeeeeeeeeecccc
def w9n : Nat := 0xaaaaaaaaaaaa8888aaaaaaaaaaaa8888
def w9o : Nat := 0xf0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0
def w9p : Nat := 0xffffffffffffcccc0000000000000000
def w9q : Nat := 0xfffffffffffffffff0f0f0f0f0f00000
def w9r : Nat := 0xffffffffffffcccccccccccccccccccc
def w9s : Nat := 0xcccccccccccccccccccccccccccc0000
def w9t : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f00000
def w9u : Nat := 0xcccc8888cccc88888888888888888888
def w9v : Nat := 0xf0f0a0a0f0f0a0a0a0a0a0a0a0a0a0a0
def w9w : Nat := 0xff00aa00ff00aa00aa00aa00aa00aa00
def w9x : Nat := 0xcccccccccccc0000cccccccc00000000
def w9y : Nat := 0xf0f0f0f0f0f00000f0f0f0f000000000
def w9z : Nat := 0xaaaaaaaaaaaa0000aaaaaaaa00000000
def w9A : Nat := 0xffffffffffffaaaaffffffffaaaaaaaa
def w9B : Nat := 0xffffffffffffccccffffffffcccccccc
def w9C : Nat := 0xff00ff00ff000000ff00ff0000000000
def w9D : Nat := 0xffffffffffffff00ffffffffff00ff00
def w9E : Nat := 0xaaaaaaaaaaaaaaaaaaaa8888aaaa8888
def w9F : Nat := 0xf0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0
def w9G : Nat := 0xfffffffff0f0f0f0fffffffff0f00000
def w9H : Nat := 0xaaaaaaaaaaaaaaaaaaaaaa00aaaaaa00
def w9I : Nat := 0xcccccccccccccccccccccc00cccccc00
def w9J : Nat := 0xf0f0f0f0f0f0f0f0f0f0f000f0f0f000
def w9K : Nat := 0xfffff0f0fffff0f0fffff0f0ffff0000
def w9L : Nat := 0xffff8888ffff8888aaaa8888aaaa8888
def w9M : Nat := 0xffffffffffffffffe000e000e000e000
def w9N : Nat := 0xffe0ff00ffe0ff00ffe0ff00ffe0ff00
def w9O : Nat := 0xffffffffe0e00000ffffffffe0e00000
def w9P : Nat := 0xffffffffffffffffe0e00000e0e00000
def w9Q : Nat := 0xff00ff00e000e000ff00ff00e000e000
def w9R : Nat := 0xffff0000ffff0000e0e00000e0e00000
def w9S : Nat := 0xe0e0e000e0e0e000e0e0e000e0e0e000
def w9T : Nat := 0xffffe0e0ffffe0e0e0e0e0e0e0e0e0e0
def w9U : Nat := 0xffffaaaaffffaaaaa0a0a0a0a0a0a0a0
def w9V : Nat := 0xffffffffc080c080ffffffffc080c080
def w9W : Nat := 0xf0f0c080f0f0c080f0f0c080f0f0c080
def w9X : Nat := 0xffffaaaaffffaaaaaaaa0000aaaa0000
def w9Y : Nat := 0xffffffffaaaaaaaaaaaa0000aaaa0000
def w9Z : Nat := 0xffffffffc0c08080ffffffffc0c08080
def wa0 : Nat := 0xfafafaaafafafaaaf0f0f000f0f0f000
def wa1 : Nat := 0xffffccccffffccccc0c0c0c0c0c0c0c0
def wa2 : Nat := 0xffffffffc0c0c000ffffffffc0c0c000
def wa3 : Nat := 0xffffffffffffffffc0c0c000c0c0c000
def wa4 : Nat := 0xf0f0f0f0f0f0f0f0f0f0c000f0f0c000
def wa5 : Nat := 0xffeeffaaffeeffaaff00ff00ff00ff00
def wa6 : Nat := 0xffffc000ffffc000ffffc000ffffc000
def wa7 : Nat := 0xff00ff00f000c000ff00ff00f000c000
def wa8 : Nat := 0xffffff00ffffcc00ff00ff00cc00cc00
def wa9 : Nat := 0xccccccccccccccccccccc000ccccc000
def waa : Nat := 0xccccccccccccccccc0c0c000c0c0c000
def wab : Nat := 0xffffffffffffffffa0a0a000a0a0a000
def wac : Nat := 0xc8c8c888c8c8c888c8c8c888c8c8c888
def wad : Nat := 0xeaeaeaaaeaeaeaaaeaeaeaaaeaeaeaaa
def wae : Nat := 0xa8a8a888a8a8a888a8a8a888a8a8a888
def waf : Nat := 0xfafafaaafafafaaaaaaaaaaaaaaaaaaa
def wag : Nat := 0xaaaaaaaaaaaaaaaaa0a0a000a0a0a000
def wah : Nat := 0xf0f0c0c0f0f0c0c0f0f0c000f0f0c000
def wai : Nat := 0xeeeeeeeeeeeecccceeeeeeeecccccccc
def waj : Nat := 0xeeeeeeeeeeeeaaaaeeeeeeeeaaaaaaaa
def wak : Nat := 0xff00ff00ff00cc00ff00ff00cc00cc00
def wal : Nat := 0xffaaffaaffaaaaaaffaaffaaaaaaaaaa
def wam : Nat := 0xffccffccffccccccffccffcccccccccc
def b0_T : Nat := 0xfcecf800fcecf800fcecf800fcecf800
def b0_R : List Nat := [0, 1, 2, 3, 4]
def b0_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11),(4,2,18)]
theorem b0_B : baseOK b0_T b0_R b0_E = true := by decide +kernel
def b0_Z : List SliceD := []
theorem b0_Y : ∀ s ∈ b0_Z, SliceN true b0_R b0_T s := by
  intro s h; cases h
def b0_C : List (Nat × List (Nat × Nat × Nat)) := []
def b0_t : Tabs := (b0_C.map (mkCut true b0_Z),[(12,10),(11,25),(11,7),(12,20)],[],[(1,0x200800002008000020080000200800),(2,0xc4c08000c4c08000c4c08000c4c0800),(4,0x30207000302070003020700030207000),(8,0x1000f8001000f8001000f8001000f800),(16,0x4ec000004ec000004ec000004ec0000)])
theorem b0_W : TabsP true b0_R b0_T b0_t := ⟨cutsGood b0_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b0_d : List Nat := [186,187,188,189,238]
def b0_P : List Nat := []
noncomputable def b0_D6 : List StD := ([
([w0,w1,w2,w3,w4],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
noncomputable def b0_D5 : List StD := ([
([w5,w0,w1,w2,w3,w4],0x1000000000000000),
([w0,w1,w6,w2,w3,w4],0x1000000000000000),
([w7,w0,w1,w2,w3,w4],0x1000000000000000),
([w8,w0,w1,w2,w3,w4],0x1000000000000000),
([w9,w0,w1,w2,w3,w4],0x1000000000000000),
([w0,w1,w2,wa,w3,w4],0x1000000000000000),
([wb,w0,w1,w2,w3,w4],0x1000000000000000),
([wc,w0,w1,w2,w3,w4],0x1000000000000000),
([wd,w0,w1,w2,w3,w4],0x1000000000000000),
([w0,w1,w2,w3,we,w4],0x1000000000000000),
([wf,w0,w1,w2,w3,w4],0x1000000000000000),
([wg0,w0,w1,w2,w3,w4],0x1000000000000000),
([wh,w0,w1,w2,w3,w4],0x1000000000000000),
([w0,w1,w2,w3,w4,wi],0x1000000000000000),
([wj,w0,w1,w2,w3,w4],0x1000000000000000),
([wk,w0,w1,w2,w3,w4],0x1000000000000000),
([w0,wl,w1,w2,w3,w4],0x1000000000000000),
([w0,w1,w2,wm,w3,w4],0x1000000000000000),
([wn,w0,w1,w2,w3,w4],0x1000000000000000),
([wo,w0,w1,w2,w3,w4],0x1000000000000000),
([w0,wp,w1,w2,w3,w4],0x1000000000000000),
([w0,w1,w2,w3,wq,w4],0x1000000000000000),
([wr,w0,w1,w2,w3,w4],0x1000000000000000),
([ws,w0,w1,w2,w3,w4],0x1000000000000000),
([w0,wt,w1,w2,w3,w4],0x1000000000000000),
([w0,w1,w2,w3,w4,wu],0x1000000000000000),
([wv,w0,w1,w2,w3,w4],0x1000000000000000),
([ww,w0,w1,w2,w3,w4],0x1000000000000000),
([w0,w1,wx,w2,w3,w4],0x1000000000000000),
([w0,w1,w2,w3,wy,w4],0x1000000000000000),
([wz,w0,w1,w2,w3,w4],0x1000000000000000),
([wA,w0,w1,w2,w3,w4],0x1000000000000000),
([w0,w1,wB,w2,w3,w4],0x1000000000000000),
([w0,w1,w2,w3,w4,wC],0x1000000000000000),
([wD,w0,w1,w2,w3,w4],0x1000000000000000),
([wE,w0,w1,w2,w3,w4],0x1000000000000000),
([w0,w1,w2,wF,w3,w4],0x1000000000000000),
([w0,w1,w2,w3,w4,wG],0x1000000000000000),
([wH,w0,w1,w2,w3,w4],0x1000000000000000),
([wI,w0,w1,w2,w3,w4],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
noncomputable def b0_D4 : List StD := ([
([w0,w1,wJ,w3,w4],0x10000000000),
([wK,w0,w1,w3,w4],0x10000000000),
([w5,w6,w2,w3,w4],0x10000000000),
([w0,w1,wL,w2,w3],0x10000000000),
([wM,w0,w1,w2,w3],0x10000000000),
([w7,w8,w2,w3,w4],0x10000000000),
([w0,wN,w2,w3,w4],0x10000000000),
([wO,w0,w2,w3,w4],0x10000000000),
([w9,w1,wa,w3,w4],0x10000000000),
([w0,w1,w2,wP,w4],0x10000000000),
([wQ,w0,w1,w2,w4],0x10000000000),
([wb,wc,w1,w3,w4],0x10000000000),
([w0,w1,w2,w3,wR],0x10000000000),
([wS,w0,w1,w2,w3],0x10000000000),
([wd,w1,w2,we,w4],0x10000000000),
([w0,w1,wT,w3,w4],0x10000000000),
([wU,w0,w1,w3,w4],0x10000000000),
([wf,wg0,w1,w2,w4],0x10000000000),
([w0,w1,w2,wV,w4],0x10000000000),
([wW,w0,w1,w2,w4],0x10000000000),
([wh,w1,w2,w3,wi],0x10000000000),
([w0,wX,w2,w3,w4],0x10000000000),
([wY,w0,w2,w3,w4],0x10000000000),
([wj,wk,w1,w2,w3],0x10000000000),
([w1,wZ,w2,w3,w4],0x10000000000),
([w10,w1,w2,w3,w4],0x10000000000),
([w11,w1,w2,w3,w4],0x10000000000),
([w12,w1,w2,w3,w4],0x10000000000),
([w0,w1,w2,w13,w4],0x10000000000),
([w14,w0,w1,w2,w4],0x10000000000),
([w0,w1,w2,w15,w3],0x10000000000),
([w16,w0,w1,w2,w3],0x10000000000),
([wn,wo,w0,w3,w4],0x10000000000),
([w0,wp,w2,wq,w4],0x10000000000),
([w17,w1,w2,w3,w4],0x10000000000),
([w18,w1,w2,w3,w4],0x10000000000),
([w0,w1,w19,w3,w4],0x10000000000),
([w0,w1,w1a,w3,w4],0x10000000000),
([wr,ws,w0,w2,w4],0x10000000000),
([w1b,w1,w2,w3,w4],0x10000000000),
([w1c,w1,w2,w3,w4],0x10000000000),
([w0,w1,w2,w3,w1d],0x10000000000),
([w0,w1,w1e,w2,w3],0x10000000000),
([w1,w1f,w2,w3,w4],0x10000000000),
([w1g,w1,w2,w3,w4],0x10000000000),
([w0,w1,w1h,w3,w4],0x10000000000),
([w1i,w0,w1,w3,w4],0x10000000000),
([w0,w1,w2,w1j,w4],0x10000000000),
([w1k,w0,w1,w2,w4],0x10000000000),
([w1l,w1,w2,w3,w4],0x10000000000),
([w1m,w1,w2,w3,w4],0x10000000000),
([wv,ww,w0,w2,w3],0x10000000000),
([w1,w2,w1n,w3,w4],0x10000000000),
([w1o,w1,w2,w3,w4],0x10000000000),
([w0,w2,w1p,w3,w4],0x10000000000),
([w1q,w0,w2,w3,w4],0x10000000000),
([w0,w1,w2,w3,w1r],0x10000000000),
([w1s,w0,w1,w2,w3],0x10000000000),
([w1t,w1,w2,w3,w4],0x10000000000),
([w1u,w1,w2,w3,w4],0x10000000000),
([wz,wA,w0,w1,w4],0x10000000000),
([w0,w1,wB,w3,wC],0x10000000000),
([w1v,w1,w2,w3,w4],0x10000000000),
([w1w,w1,w2,w3,w4],0x10000000000),
([w0,w1x,w2,w3,w4],0x10000000000),
([w0,w1y,w2,w3,w4],0x10000000000),
([wD,wE,w0,w1,w3],0x10000000000),
([w1z,w1,w2,w3,w4],0x10000000000),
([w1A,w1,w2,w3,w4],0x10000000000),
([w0,w1,w2,w1B,w4],0x10000000000),
([w0,w1,w1C,w2,w4],0x10000000000),
([w1,w2,w3,w1D,w4],0x10000000000),
([w1E,w1,w2,w3,w4],0x10000000000),
([w1F,w1,w2,w3,w4],0x10000000000),
([w1G,w1,w2,w3,w4],0x10000000000),
([w0,w1H,w2,w3,w4],0x10000000000),
([w1I,w0,w2,w3,w4],0x10000000000),
([w0,w1,w1J,w3,w4],0x10000000000),
([w1K,w0,w1,w3,w4],0x10000000000),
([wH,wI,w0,w1,w2],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
noncomputable def b0_D3 : List StD := ([
([w6,wJ,w3,w4],0x1000000),
([w1L,w2,w3,w4],0x1000000),
([w5,wL,w2,w3],0x1000000),
([wN,wa,w3,w4],0x1000000),
([w1M,w1,w3,w4],0x1000000),
([w9,w1,wP,w4],0x1000000),
([w1,w2,we,wR],0x1000000),
([w1N,w1,w2,w4],0x1000000),
([wd,w1,wT,w4],0x1000000),
([w1,w2,wV,wi],0x1000000),
([w1O,w1,w2,w3],0x1000000),
([wh,wX,w2,w3],0x1000000),
([w1P,w0,w2,w4],0x1000000),
([w1Q,w0,w1,w3],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
noncomputable def b0_D2 : List StD := ([
([wL,wJ,w3],0x1000),
([wN,wP,w4],0x1000),
([w1,wT,wR],0x1000),
([wX,w2,wV],0x1000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
def b0_D1 : List StD := []
theorem b0_I1 : LevelN true b0_T 1 b0_D1 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b0_C2x0 : levelOK true b0_T b0_t 1 (b0_D1.map Prod.fst) ((b0_D2.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_I2 : LevelN true b0_T 2 b0_D2 := levelStep b0_B b0_W b0_I1 (chunks 16 b0_D2 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C2x0
  ))
set_option maxRecDepth 100000 in
theorem b0_C3x0 : levelOK true b0_T b0_t 2 (b0_D2.map Prod.fst) ((b0_D3.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_I3 : LevelN true b0_T 3 b0_D3 := levelStep b0_B b0_W b0_I2 (chunks 16 b0_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C3x0
  ))
set_option maxRecDepth 100000 in
theorem b0_C4x0 : levelOK true b0_T b0_t 3 (b0_D3.map Prod.fst) ((b0_D4.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_C4x1 : levelOK true b0_T b0_t 3 (b0_D3.map Prod.fst) ((b0_D4.drop (1*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_C4x2 : levelOK true b0_T b0_t 3 (b0_D3.map Prod.fst) ((b0_D4.drop (2*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_C4x3 : levelOK true b0_T b0_t 3 (b0_D3.map Prod.fst) ((b0_D4.drop (3*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_C4x4 : levelOK true b0_T b0_t 3 (b0_D3.map Prod.fst) ((b0_D4.drop (4*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_I4 : LevelN true b0_T 4 b0_D4 := levelStep b0_B b0_W b0_I3 (chunks 16 b0_D4 5 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C4x0
  · exact b0_C4x1
  · exact b0_C4x2
  · exact b0_C4x3
  · exact b0_C4x4
  ))
set_option maxRecDepth 100000 in
theorem b0_C5x0 : levelOK true b0_T b0_t 4 (b0_D4.map Prod.fst) ((b0_D5.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_C5x1 : levelOK true b0_T b0_t 4 (b0_D4.map Prod.fst) ((b0_D5.drop (1*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_C5x2 : levelOK true b0_T b0_t 4 (b0_D4.map Prod.fst) ((b0_D5.drop (2*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_I5 : LevelN true b0_T 5 b0_D5 := levelStep b0_B b0_W b0_I4 (chunks 16 b0_D5 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C5x0
  · exact b0_C5x1
  · exact b0_C5x2
  ))
set_option maxRecDepth 100000 in
theorem b0_C6x0 : levelOK true b0_T b0_t 5 (b0_D5.map Prod.fst) ((b0_D6.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_I6 : LevelN true b0_T 6 b0_D6 := levelStep b0_B b0_W b0_I5 (chunks 16 b0_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C6x0
  ))
theorem b0_L : LowN true b0_R b0_T 7 := lowSearch b0_B b0_I6 (by decide +kernel)
def b1_T : Nat := 0xfffffffffcecf800fffffffffcecf800
def b1_R : List Nat := [0, 1, 2, 3, 4, 5]
def b1_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11),(4,2,18),(5,0,32)]
theorem b1_B : baseOK b1_T b1_R b1_E = true := by decide +kernel
theorem b1_S0 : SliceN true b1_R b1_T (0xffffffff,7,[0, 1, 2, 3, 4]) := mkSlice (w:=0) b1_B b0_B b0_L (by decide +kernel)
def b1_Z : List SliceD := [(0xffffffff,7,[0, 1, 2, 3, 4])]
theorem b1_Y : ∀ s ∈ b1_Z, SliceN true b1_R b1_T s := by
  unfold b1_Z
  simp only [List.forall_mem_cons]
  exact ⟨b1_S0,by simp⟩
def b1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b1_t : Tabs := (b1_C.map (mkCut true b1_Z),[],[],[(1,0x2008000000000000200800),(2,0xc4c0800000000000c4c0800),(4,0x302070000000000030207000),(8,0x1000f800000000001000f800),(16,0x4ec00000000000004ec0000),(32,0x31307ff00000000031307ff00000000)])
theorem b1_W : TabsP true b1_R b1_T b1_t := ⟨cutsGood b1_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b1_d : List Nat := []
def b1_P : List Nat := [0]
noncomputable def b1_D7 : List StD := ([
([w0,w1,w2,w3,w4,w1R],0x1010101010101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P b1_d 900 p.2 b1_d)
def b1_D6 : List StD := []
theorem b1_I6 : LevelN true b1_T 6 b1_D6 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b1_C7x0 : levelOK true b1_T b1_t 6 (b1_D6.map Prod.fst) ((b1_D7.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b1_I7 : LevelN true b1_T 7 b1_D7 := levelStep b1_B b1_W b1_I6 (chunks 16 b1_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b1_C7x0
  ))
theorem b1_L : LowN true b1_R b1_T 8 := lowSearch b1_B b1_I7 (by decide +kernel)
def b2_T : Nat := 0xffffff00e0a0c000ffffff00e0a0c000
def b2_R : List Nat := [0, 1, 2, 3, 4, 5]
def b2_E : List (Nat × Nat × Nat) := [(0,20,21),(1,12,14),(2,10,14),(3,6,14),(4,5,21),(5,8,40)]
theorem b2_B : baseOK b2_T b2_R b2_E = true := by decide +kernel
def b2_Z : List SliceD := []
theorem b2_Y : ∀ s ∈ b2_Z, SliceN true b2_R b2_T s := by
  intro s h; cases h
def b2_C : List (Nat × List (Nat × Nat × Nat)) := []
def b2_t : Tabs := (b2_C.map (mkCut true b2_Z),[],[],[(1,0x20a000000000000020a00000),(2,0x4000c000000000004000c000),(4,0xe0a0c00000000000e0a0c000),(8,0xff004000c0000000ff004000c000),(16,0xff000020a0000000ff000020a00000),(32,0x1f5f3f00000000001f5f3f0000000000)])
theorem b2_W : TabsP true b2_R b2_T b2_t := ⟨cutsGood b2_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b2_d : List Nat := [238]
def b2_P : List Nat := []
noncomputable def b2_D6 : List StD := ([
([w0,w1,w2,w3,w4,w1R],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P b2_d 900 p.2 b2_d)
noncomputable def b2_D5 : List StD := ([
([w9,w1,w2,w3,w4,w1R],0x1000000000000000),
([wc,w1,w2,w3,w4,w1R],0x1000000000000000),
([wh,w1,w2,w3,w4,w1R],0x1000000000000000),
([wk,w1,w2,w3,w4,w1R],0x1000000000000000),
([w1,w2,w3,w4,w1R,w1S],0x1000000000000000),
([w1T,w1,w2,w3,w4,w1R],0x1000000000000000),
([w0,wl,w2,w3,w4,w1R],0x1000000000000000),
([wo,w0,w2,w3,w4,w1R],0x1000000000000000),
([w0,wp,w2,w3,w4,w1R],0x1000000000000000),
([ws,w0,w2,w3,w4,w1R],0x1000000000000000),
([w0,w2,w3,w4,w1R,w1U],0x1000000000000000),
([w1V,w0,w2,w3,w4,w1R],0x1000000000000000),
([w0,w1,w3,w4,w1R,w1W],0x1000000000000000),
([w1X,w0,w1,w3,w4,w1R],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P b2_d 900 p.2 b2_d)
noncomputable def b2_D4 : List StD := ([
([w9,wl,w3,w4,w1R],0x10000000000),
([w1,w2,w3,w1Y,w1R],0x10000000000),
([w0,w2,w1Z,w4,w1R],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P b2_d 900 p.2 b2_d)
def b2_D3 : List StD := []
theorem b2_I3 : LevelN true b2_T 3 b2_D3 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b2_C4x0 : levelOK true b2_T b2_t 3 (b2_D3.map Prod.fst) ((b2_D4.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b2_I4 : LevelN true b2_T 4 b2_D4 := levelStep b2_B b2_W b2_I3 (chunks 16 b2_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b2_C4x0
  ))
set_option maxRecDepth 100000 in
theorem b2_C5x0 : levelOK true b2_T b2_t 4 (b2_D4.map Prod.fst) ((b2_D5.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b2_I5 : LevelN true b2_T 5 b2_D5 := levelStep b2_B b2_W b2_I4 (chunks 16 b2_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b2_C5x0
  ))
set_option maxRecDepth 100000 in
theorem b2_C6x0 : levelOK true b2_T b2_t 5 (b2_D5.map Prod.fst) ((b2_D6.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b2_I6 : LevelN true b2_T 6 b2_D6 := levelStep b2_B b2_W b2_I5 (chunks 16 b2_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b2_C6x0
  ))
theorem b2_L : LowN true b2_R b2_T 7 := lowSearch b2_B b2_I6 (by decide +kernel)
def b3_T : Nat := 0xfac0fac0fac0fac0fac0fac0fac0fac0
def b3_R : List Nat := [0, 1, 2, 3]
def b3_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem b3_B : baseOK b3_T b3_R b3_E = true := by decide +kernel
def b3_Z : List SliceD := []
theorem b3_Y : ∀ s ∈ b3_Z, SliceN true b3_R b3_T s := by
  intro s h; cases h
def b3_C : List (Nat × List (Nat × Nat × Nat)) := []
def b3_t : Tabs := (b3_C.map (mkCut true b3_Z),[],[],[(1,0xa000a000a000a000a000a000a000a00),(2,0xc000c000c000c000c000c000c000c0),(4,0x50c050c050c050c050c050c050c050c0),(8,0x3a003a003a003a003a003a003a003a00)])
theorem b3_W : TabsP true b3_R b3_T b3_t := ⟨cutsGood b3_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b3_d : List Nat := []
def b3_P : List Nat := []
noncomputable def b3_D3 : List StD := ([
([w0,w1,w2,w3],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
def b3_D2 : List StD := []
theorem b3_I2 : LevelN true b3_T 2 b3_D2 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b3_C3x0 : levelOK true b3_T b3_t 2 (b3_D2.map Prod.fst) ((b3_D3.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b3_I3 : LevelN true b3_T 3 b3_D3 := levelStep b3_B b3_W b3_I2 (chunks 16 b3_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b3_C3x0
  ))
theorem b3_L : LowN true b3_R b3_T 4 := lowSearch b3_B b3_I3 (by decide +kernel)
def b4_T : Nat := 0xfeeefac0feeefac0feeefac0feeefac0
def b4_R : List Nat := [0, 1, 2, 3, 4]
def b4_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,1,17)]
theorem b4_B : baseOK b4_T b4_R b4_E = true := by decide +kernel
theorem b4_S0 : SliceN true b4_R b4_T (0x55555555,4,[3, 4, 1, 2]) := mkSlice (w:=0) b4_B b3_B b3_L (by decide +kernel)
theorem b4_S1 : SliceN true b4_R b4_T (0x33333333,4,[2, 4, 0, 3]) := mkSlice (w:=0) b4_B b3_B b3_L (by decide +kernel)
theorem b4_S2 : SliceN true b4_R b4_T (0xf0f0f0f,4,[1, 3, 0, 4]) := mkSlice (w:=0) b4_B b3_B b3_L (by decide +kernel)
theorem b4_S3 : SliceN true b4_R b4_T (0xff00ff,4,[0, 2, 1, 4]) := mkSlice (w:=0) b4_B b3_B b3_L (by decide +kernel)
theorem b4_S4 : SliceN true b4_R b4_T (0xffff,4,[0, 1, 2, 3]) := mkSlice (w:=0) b4_B b3_B b3_L (by decide +kernel)
def b4_Z : List SliceD := [(0x55555555,4,[3, 4, 1, 2]),(0x33333333,4,[2, 4, 0, 3]),(0xf0f0f0f,4,[1, 3, 0, 4]),(0xff00ff,4,[0, 2, 1, 4]),(0xffff,4,[0, 1, 2, 3])]
theorem b4_Y : ∀ s ∈ b4_Z, SliceN true b4_R b4_T s := by
  unfold b4_Z
  simp only [List.forall_mem_cons]
  exact ⟨b4_S0,b4_S1,b4_S2,b4_S3,b4_S4,by simp⟩
def b4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def b4_t : Tabs := (b4_C.map (mkCut true b4_Z),[],[],[(1,0x2220a0002220a0002220a0002220a00),(2,0x44400c0044400c0044400c0044400c0),(4,0x100050c0100050c0100050c0100050c0),(8,0x10003a0010003a0010003a0010003a00),(16,0x42e0000042e0000042e0000042e0000)])
theorem b4_W : TabsP true b4_R b4_T b4_t := ⟨cutsGood b4_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b4_d : List Nat := [0,1,2,3,4,238]
def b4_P : List Nat := []
noncomputable def b4_D6 : List StD := ([
([w0,w1,w2,w3,w4],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P b4_d 900 p.2 b4_d)
noncomputable def b4_D5 : List StD := ([
([w0,w1,w6,w2,w3,w4],0x1000000000000000),
([w0,w1,w2,wa,w3,w4],0x1000000000000000),
([w0,w1,w2,w3,we,w4],0x1000000000000000),
([w0,w1,w2,w3,w4,wi],0x1000000000000000),
([w0,w1,w2,wm,w3,w4],0x1000000000000000),
([w0,w1,w2,w3,wq,w4],0x1000000000000000),
([w0,w1,w2,w3,w4,wu],0x1000000000000000),
([w0,w1,w2,w3,wy,w4],0x1000000000000000),
([w0,w1,w2,w3,w4,wC],0x1000000000000000),
([w0,w1,w2,w3,w4,wG],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P b4_d 900 p.2 b4_d)
noncomputable def b4_D4 : List StD := ([
([wM,w0,w1,w2,w3],0x10000000000),
([wQ,w0,w1,w2,w4],0x10000000000),
([w20,w0,w1,w3,w4],0x10000000000),
([w21,w0,w2,w3,w4],0x10000000000),
([w1G,w1,w2,w3,w4],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P b4_d 900 p.2 b4_d)
def b4_D3 : List StD := []
theorem b4_I3 : LevelN true b4_T 3 b4_D3 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b4_C4x0 : levelOK true b4_T b4_t 3 (b4_D3.map Prod.fst) ((b4_D4.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b4_I4 : LevelN true b4_T 4 b4_D4 := levelStep b4_B b4_W b4_I3 (chunks 16 b4_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b4_C4x0
  ))
set_option maxRecDepth 100000 in
theorem b4_C5x0 : levelOK true b4_T b4_t 4 (b4_D4.map Prod.fst) ((b4_D5.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b4_I5 : LevelN true b4_T 5 b4_D5 := levelStep b4_B b4_W b4_I4 (chunks 16 b4_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b4_C5x0
  ))
set_option maxRecDepth 100000 in
theorem b4_C6x0 : levelOK true b4_T b4_t 5 (b4_D5.map Prod.fst) ((b4_D6.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b4_I6 : LevelN true b4_T 6 b4_D6 := levelStep b4_B b4_W b4_I5 (chunks 16 b4_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b4_C6x0
  ))
theorem b4_L : LowN true b4_R b4_T 7 := lowSearch b4_B b4_I6 (by decide +kernel)
def b5_T : Nat := 0xfefafc00fefafc00fefafc00fefafc00
def b5_R : List Nat := [0, 1, 2, 3, 4]
def b5_E : List (Nat × Nat × Nat) := [(0,16,17),(1,8,10),(2,8,12),(3,2,10),(4,1,17)]
theorem b5_B : baseOK b5_T b5_R b5_E = true := by decide +kernel
def b5_Z : List SliceD := []
theorem b5_Y : ∀ s ∈ b5_Z, SliceN true b5_R b5_T s := by
  intro s h; cases h
def b5_C : List (Nat × List (Nat × Nat × Nat)) := []
def b5_t : Tabs := (b5_C.map (mkCut true b5_Z),[],[],[(1,0x20a0000020a0000020a0000020a0000),(2,0x4000c0004000c0004000c0004000c00),(4,0x10503000105030001050300010503000),(8,0x400fc000400fc000400fc000400fc00),(16,0x2fa000002fa000002fa000002fa0000)])
theorem b5_W : TabsP true b5_R b5_T b5_t := ⟨cutsGood b5_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b5_d : List Nat := []
def b5_P : List Nat := []
noncomputable def b5_D4 : List StD := ([
([w0,w1,w2,w3,w4],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
def b5_D3 : List StD := []
theorem b5_I3 : LevelN true b5_T 3 b5_D3 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b5_C4x0 : levelOK true b5_T b5_t 3 (b5_D3.map Prod.fst) ((b5_D4.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_I4 : LevelN true b5_T 4 b5_D4 := levelStep b5_B b5_W b5_I3 (chunks 16 b5_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C4x0
  ))
theorem b5_L : LowN true b5_R b5_T 5 := lowSearch b5_B b5_I4 (by decide +kernel)
def b6_T : Nat := 0xfff08800fff08800fff08800fff08800
def b6_R : List Nat := [0, 1, 2, 3, 4]
def b6_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,16,20),(3,3,11),(4,4,20)]
theorem b6_B : baseOK b6_T b6_R b6_E = true := by decide +kernel
theorem b6_S0 : SliceN true b6_R b6_T (0xaaaaaaaa,4,[1, 2, 4, 3]) := mkSlice (w:=1) b6_B b3_B b3_L (by decide +kernel)
def b6_Z : List SliceD := [(0xaaaaaaaa,4,[1, 2, 4, 3])]
theorem b6_Y : ∀ s ∈ b6_Z, SliceN true b6_R b6_T s := by
  unfold b6_Z
  simp only [List.forall_mem_cons]
  exact ⟨b6_S0,by simp⟩
def b6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b6_t : Tabs := (b6_C.map (mkCut true b6_Z),[],[],[(1,0x8800000088000000880000008800),(2,0x8800000088000000880000008800),(4,0xf0000000f0000000f0000000f00000),(8,0xf0088000f0088000f0088000f008800),(16,0x77f0000077f0000077f0000077f00000)])
theorem b6_W : TabsP true b6_R b6_T b6_t := ⟨cutsGood b6_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b6_d : List Nat := []
def b6_P : List Nat := [0]
noncomputable def b6_D4 : List StD := ([
([w0,w1,w2,w3,w4],0x100000000001)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P b6_d 900 p.2 b6_d)
def b6_D3 : List StD := []
theorem b6_I3 : LevelN true b6_T 3 b6_D3 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b6_C4x0 : levelOK true b6_T b6_t 3 (b6_D3.map Prod.fst) ((b6_D4.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b6_I4 : LevelN true b6_T 4 b6_D4 := levelStep b6_B b6_W b6_I3 (chunks 16 b6_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b6_C4x0
  ))
theorem b6_L : LowN true b6_R b6_T 5 := lowSearch b6_B b6_I4 (by decide +kernel)
def b7_T : Nat := 0xffccf080ffccf080ffccf080ffccf080
def b7_R : List Nat := [0, 1, 2, 3, 4]
def b7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,4,12),(4,2,18)]
theorem b7_B : baseOK b7_T b7_R b7_E = true := by decide +kernel
def b7_Z : List SliceD := []
theorem b7_Y : ∀ s ∈ b7_Z, SliceN true b7_R b7_T s := by
  intro s h; cases h
def b7_C : List (Nat × List (Nat × Nat × Nat)) := []
def b7_t : Tabs := (b7_C.map (mkCut true b7_Z),[],[],[(1,0x80000000800000008000000080),(2,0xcc008000cc008000cc008000cc0080),(4,0xf0800000f0800000f0800000f080),(8,0x33007000330070003300700033007000),(16,0xf4c00000f4c00000f4c00000f4c0000)])
theorem b7_W : TabsP true b7_R b7_T b7_t := ⟨cutsGood b7_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b7_d : List Nat := []
def b7_P : List Nat := []
noncomputable def b7_D4 : List StD := ([
([w0,w1,w2,w3,w4],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P b7_d 900 p.2 b7_d)
def b7_D3 : List StD := []
theorem b7_I3 : LevelN true b7_T 3 b7_D3 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b7_C4x0 : levelOK true b7_T b7_t 3 (b7_D3.map Prod.fst) ((b7_D4.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_I4 : LevelN true b7_T 4 b7_D4 := levelStep b7_B b7_W b7_I3 (chunks 16 b7_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b7_C4x0
  ))
theorem b7_L : LowN true b7_R b7_T 5 := lowSearch b7_B b7_I4 (by decide +kernel)
def b8_T : Nat := 0xfeccf000feccf000feccf000feccf000
def b8_R : List Nat := [0, 1, 2, 3, 4]
def b8_E : List (Nat × Nat × Nat) := [(0,24,25),(1,16,18),(2,8,12),(3,4,12),(4,2,18)]
theorem b8_B : baseOK b8_T b8_R b8_E = true := by decide +kernel
def b8_Z : List SliceD := []
theorem b8_Y : ∀ s ∈ b8_Z, SliceN true b8_R b8_T s := by
  intro s h; cases h
def b8_C : List (Nat × List (Nat × Nat × Nat)) := []
def b8_t : Tabs := (b8_C.map (mkCut true b8_Z),[],[],[(1,0x2000000020000000200000002000000),(2,0x4cc000004cc000004cc000004cc0000),(4,0x1000f0001000f0001000f0001000f000),(8,0x3200f0003200f0003200f0003200f000),(16,0xecc00000ecc00000ecc00000ecc0000)])
theorem b8_W : TabsP true b8_R b8_T b8_t := ⟨cutsGood b8_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b8_d : List Nat := []
def b8_P : List Nat := []
noncomputable def b8_D4 : List StD := ([
([w0,w1,w2,w3,w4],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P b8_d 900 p.2 b8_d)
def b8_D3 : List StD := []
theorem b8_I3 : LevelN true b8_T 3 b8_D3 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b8_C4x0 : levelOK true b8_T b8_t 3 (b8_D3.map Prod.fst) ((b8_D4.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b8_I4 : LevelN true b8_T 4 b8_D4 := levelStep b8_B b8_W b8_I3 (chunks 16 b8_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C4x0
  ))
theorem b8_L : LowN true b8_R b8_T 5 := lowSearch b8_B b8_I4 (by decide +kernel)
def b9_T : Nat := 0xfe80fe80fe80fe80fe80fe80fe80fe80
def b9_R : List Nat := [0, 1, 2, 3]
def b9_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9)]
theorem b9_B : baseOK b9_T b9_R b9_E = true := by decide +kernel
def b9_Z : List SliceD := []
theorem b9_Y : ∀ s ∈ b9_Z, SliceN true b9_R b9_T s := by
  intro s h; cases h
def b9_C : List (Nat × List (Nat × Nat × Nat)) := []
def b9_t : Tabs := (b9_C.map (mkCut true b9_Z),[],[],[(1,0x2800280028002800280028002800280),(2,0x4800480048004800480048004800480),(4,0x10801080108010801080108010801080),(8,0x7e007e007e007e007e007e007e007e00)])
theorem b9_W : TabsP true b9_R b9_T b9_t := ⟨cutsGood b9_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b9_d : List Nat := []
def b9_P : List Nat := []
noncomputable def b9_D4 : List StD := ([
([w0,w1,w2,w3],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b9_P b9_d 900 p.2 b9_d)
def b9_D3 : List StD := []
theorem b9_I3 : LevelN true b9_T 3 b9_D3 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b9_C4x0 : levelOK true b9_T b9_t 3 (b9_D3.map Prod.fst) ((b9_D4.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b9_I4 : LevelN true b9_T 4 b9_D4 := levelStep b9_B b9_W b9_I3 (chunks 16 b9_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b9_C4x0
  ))
theorem b9_L : LowN true b9_R b9_T 5 := lowSearch b9_B b9_I4 (by decide +kernel)
def b10_T : Nat := 0xffeef800ffeef800ffeef800ffeef800
def b10_R : List Nat := [0, 1, 2, 3, 4]
def b10_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11),(4,1,17)]
theorem b10_B : baseOK b10_T b10_R b10_E = true := by decide +kernel
theorem b10_S0 : SliceN true b10_R b10_T (0x55555555,4,[1, 2, 3, 4]) := mkSlice (w:=0) b10_B b3_B b3_L (by decide +kernel)
theorem b10_S1 : SliceN true b10_R b10_T (0x33333333,4,[0, 2, 3, 4]) := mkSlice (w:=0) b10_B b3_B b3_L (by decide +kernel)
theorem b10_S2 : SliceN true b10_R b10_T (0xf0f0f0f,5,[0, 1, 3, 4]) := mkSlice (w:=0) b10_B b9_B b9_L (by decide +kernel)
def b10_Z : List SliceD := [(0x55555555,4,[1, 2, 3, 4]),(0x33333333,4,[0, 2, 3, 4]),(0xf0f0f0f,5,[0, 1, 3, 4])]
theorem b10_Y : ∀ s ∈ b10_Z, SliceN true b10_R b10_T s := by
  unfold b10_Z
  simp only [List.forall_mem_cons]
  exact ⟨b10_S0,b10_S1,b10_S2,by simp⟩
def b10_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[])]
def b10_t : Tabs := (b10_C.map (mkCut true b10_Z),[(12,20),(17,9)],[],[(1,0x220800002208000022080000220800),(2,0x440800004408000044080000440800),(4,0x7000000070000000700000007000),(8,0x1100f8001100f8001100f8001100f800),(16,0x7ee000007ee000007ee000007ee0000)])
theorem b10_W : TabsP true b10_R b10_T b10_t := ⟨cutsGood b10_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b10_d : List Nat := [0,1,2,186,187,238]
def b10_P : List Nat := []
noncomputable def b10_D6 : List StD := ([
([w0,w1,w2,w3,w4],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P b10_d 900 p.2 b10_d)
noncomputable def b10_D5 : List StD := ([
([w0,w1,w6,w2,w3,w4],0x1000000000000000),
([w0,w1,w2,w3,we,w4],0x1000000000000000),
([wg0,w0,w1,w2,w3,w4],0x1000000000000000),
([w0,w1,w2,w3,w4,wi],0x1000000000000000),
([wk,w0,w1,w2,w3,w4],0x1000000000000000),
([w0,w1,w2,w3,wq,w4],0x1000000000000000),
([ws,w0,w1,w2,w3,w4],0x1000000000000000),
([w0,w1,w2,w3,w4,wu],0x1000000000000000),
([ww,w0,w1,w2,w3,w4],0x1000000000000000),
([wA,w0,w1,w3,w4],0x10000000000),
([w0,w1,w3,w4,wC],0x10000000000),
([w0,w1,w2,wF,w3,w4],0x1000000000000000),
([w0,w1,w2,w3,w4,wG],0x1000000000000000),
([wH,w0,w1,w2,w3,w4],0x1000000000000000),
([wI,w0,w1,w2,w3,w4],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P b10_d 900 p.2 b10_d)
noncomputable def b10_D4 : List StD := ([
([wU,w0,w1,w3,w4],0x10000000000),
([w0,w22,w2,w3,w4],0x10000000000),
([wY,w0,w2,w3,w4],0x10000000000),
([w0,w1,w23,w3,w4],0x10000000000),
([w20,w0,w1,w3,w4],0x10000000000),
([w1b,w1,w2,w3,w4],0x10000000000),
([w1m,w1,w2,w3,w4],0x10000000000),
([w0,w1,w24,w3,w4],0x10000000000),
([w0,w1,w3,w4,w25],0x10000000000),
([w26,w0,w1,w3,w4],0x10000000000),
([w0,w1,w3,wC,wG],0x10000000000),
([wI,w0,w1,w3,wC],0x10000000000),
([w0,w1,w27,w3,w4],0x10000000000),
([w1,w2,w3,w1D,w4],0x10000000000),
([w0,w2,w3,w28,w4],0x10000000000),
([w0,w1,w3,w29,w4],0x10000000000),
([w1G,w1,w2,w3,w4],0x10000000000),
([w1I,w0,w2,w3,w4],0x10000000000),
([w1K,w0,w1,w3,w4],0x10000000000),
([wH,wI,w0,w1,w2],0x10000000000),
([w0,w1,w2a,w3,w4],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P b10_d 900 p.2 b10_d)
def b10_D3 : List StD := []
theorem b10_I3 : LevelN true b10_T 3 b10_D3 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b10_C4x0 : levelOK true b10_T b10_t 3 (b10_D3.map Prod.fst) ((b10_D4.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C4x1 : levelOK true b10_T b10_t 3 (b10_D3.map Prod.fst) ((b10_D4.drop (1*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_I4 : LevelN true b10_T 4 b10_D4 := levelStep b10_B b10_W b10_I3 (chunks 16 b10_D4 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C4x0
  · exact b10_C4x1
  ))
set_option maxRecDepth 100000 in
theorem b10_C5x0 : levelOK true b10_T b10_t 4 (b10_D4.map Prod.fst) ((b10_D5.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_I5 : LevelN true b10_T 5 b10_D5 := levelStep b10_B b10_W b10_I4 (chunks 16 b10_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C5x0
  ))
set_option maxRecDepth 100000 in
theorem b10_C6x0 : levelOK true b10_T b10_t 5 (b10_D5.map Prod.fst) ((b10_D6.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_I6 : LevelN true b10_T 6 b10_D6 := levelStep b10_B b10_W b10_I5 (chunks 16 b10_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C6x0
  ))
theorem b10_L : LowN true b10_R b10_T 7 := lowSearch b10_B b10_I6 (by decide +kernel)
def b11_T : Nat := 0xfac00000fac00000fac00000fac00000
def b11_R : List Nat := [0, 1, 2, 3, 4]
def b11_E : List (Nat × Nat × Nat) := [(0,24,25),(1,20,22),(2,18,22),(3,17,25),(4,6,22)]
theorem b11_B : baseOK b11_T b11_R b11_E = true := by decide +kernel
def b11_Z : List SliceD := []
theorem b11_Y : ∀ s ∈ b11_Z, SliceN true b11_R b11_T s := by
  intro s h; cases h
def b11_C : List (Nat × List (Nat × Nat × Nat)) := []
def b11_t : Tabs := (b11_C.map (mkCut true b11_Z),[],[],[(1,0xa0000000a0000000a0000000a000000),(2,0xc0000000c0000000c0000000c00000),(4,0x50c0000050c0000050c0000050c00000),(8,0x3a0000003a0000003a0000003a000000),(16,0xfac00000fac00000fac00000fac00000)])
theorem b11_W : TabsP true b11_R b11_T b11_t := ⟨cutsGood b11_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b11_d : List Nat := []
def b11_P : List Nat := []
noncomputable def b11_D4 : List StD := ([
([w0,w1,w2,w3,w4],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P b11_d 900 p.2 b11_d)
def b11_D3 : List StD := []
theorem b11_I3 : LevelN true b11_T 3 b11_D3 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b11_C4x0 : levelOK true b11_T b11_t 3 (b11_D3.map Prod.fst) ((b11_D4.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b11_I4 : LevelN true b11_T 4 b11_D4 := levelStep b11_B b11_W b11_I3 (chunks 16 b11_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C4x0
  ))
theorem b11_L : LowN true b11_R b11_T 5 := lowSearch b11_B b11_I4 (by decide +kernel)
def b12_T : Nat := 0xffffffffffffc888ffe0ff00e0e0c000
def b12_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b12_E : List (Nat × Nat × Nat) := [(0,20,21),(1,12,14),(2,10,14),(3,6,14),(4,5,21),(5,8,40),(6,3,67)]
theorem b12_B : baseOK b12_T b12_R b12_E = true := by decide +kernel
theorem b12_S0 : SliceN true b12_R b12_T (0xff00ff00ff00ff00ff00ff00ff00ff00,8,[0, 1, 4, 6, 2, 5]) := mkSlice (w:=8) b12_B b1_B b1_L (by decide +kernel)
theorem b12_S1 : SliceN true b12_R b12_T (0xffff0000ffff0000ffff0000ffff,7,[0, 2, 1, 3, 6, 5]) := mkSlice (w:=0) b12_B b2_B b2_L (by decide +kernel)
theorem b12_S2 : SliceN true b12_R b12_T (0x1010101010101010101010101010101,4,[3, 4, 6, 5]) := mkSlice (w:=0) b12_B b3_B b3_L (by decide +kernel)
theorem b12_S3 : SliceN true b12_R b12_T (0x44444444444444444444444444444444,7,[2, 5, 6, 4, 3]) := mkSlice (w:=2) b12_B b4_B b4_L (by decide +kernel)
theorem b12_S4 : SliceN true b12_R b12_T (0x22222222222222222222222222222222,5,[2, 3, 6, 5, 4]) := mkSlice (w:=1) b12_B b5_B b5_L (by decide +kernel)
theorem b12_S5 : SliceN true b12_R b12_T (0x50505050505050505050505050505050,7,[1, 5, 6, 4, 3]) := mkSlice (w:=4) b12_B b4_B b4_L (by decide +kernel)
theorem b12_S6 : SliceN true b12_R b12_T (0x550055005500550055005500550055,5,[1, 2, 5, 4, 6]) := mkSlice (w:=0) b12_B b6_B b6_L (by decide +kernel)
theorem b12_S7 : SliceN true b12_R b12_T (0x5555000055550000555500005555,5,[1, 2, 6, 3, 5]) := mkSlice (w:=0) b12_B b6_B b6_L (by decide +kernel)
theorem b12_S8 : SliceN true b12_R b12_T (0xaaaa0000aaaa0000aaaa0000aaaa,5,[2, 1, 3, 5, 6]) := mkSlice (w:=1) b12_B b7_B b7_L (by decide +kernel)
theorem b12_S9 : SliceN true b12_R b12_T (0xaaaaaaaa00000000aaaaaaaa,5,[3, 1, 2, 4, 6]) := mkSlice (w:=1) b12_B b7_B b7_L (by decide +kernel)
theorem b12_S10 : SliceN true b12_R b12_T (0xaaaaaaaaaaaaaaaa,5,[1, 4, 5, 3, 2]) := mkSlice (w:=1) b12_B b8_B b8_L (by decide +kernel)
theorem b12_S11 : SliceN true b12_R b12_T (0x30303030303030303030303030303030,5,[0, 3, 6, 5, 4]) := mkSlice (w:=4) b12_B b5_B b5_L (by decide +kernel)
theorem b12_S12 : SliceN true b12_R b12_T (0x330033003300330033003300330033,5,[0, 2, 5, 4, 6]) := mkSlice (w:=0) b12_B b6_B b6_L (by decide +kernel)
theorem b12_S13 : SliceN true b12_R b12_T (0xcccc0000cccc0000cccc0000cccc,5,[0, 2, 5, 3, 6]) := mkSlice (w:=2) b12_B b5_B b5_L (by decide +kernel)
theorem b12_S14 : SliceN true b12_R b12_T (0xcccccccc00000000cccccccc,5,[0, 3, 4, 2, 6]) := mkSlice (w:=2) b12_B b5_B b5_L (by decide +kernel)
theorem b12_S15 : SliceN true b12_R b12_T (0x4444444444444444,4,[4, 5, 3, 2]) := mkSlice (w:=2) b12_B b3_B b3_L (by decide +kernel)
theorem b12_S16 : SliceN true b12_R b12_T (0xf000f000f000f000f000f000f000f0,7,[0, 1, 5, 6, 4]) := mkSlice (w:=4) b12_B b10_B b10_L (by decide +kernel)
theorem b12_S17 : SliceN true b12_R b12_T (0xf0f00000f0f00000f0f00000f0f,5,[0, 1, 3, 6, 5]) := mkSlice (w:=0) b12_B b6_B b6_L (by decide +kernel)
theorem b12_S18 : SliceN true b12_R b12_T (0xf0f00000f0f00000f0f00000f0f0,5,[0, 1, 6, 5, 3]) := mkSlice (w:=4) b12_B b7_B b7_L (by decide +kernel)
theorem b12_S19 : SliceN true b12_R b12_T (0xf0f0f0f000000000f0f0f0f0,7,[0, 6, 3, 1, 4]) := mkSlice (w:=4) b12_B b10_B b10_L (by decide +kernel)
theorem b12_S20 : SliceN true b12_R b12_T (0xf0f0f0f0f0f0f0f0,5,[0, 5, 1, 3, 4]) := mkSlice (w:=4) b12_B b5_B b5_L (by decide +kernel)
theorem b12_S21 : SliceN true b12_R b12_T (0xffffffff,5,[0, 3, 1, 4, 2]) := mkSlice (w:=0) b12_B b11_B b11_L (by decide +kernel)
def b12_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff00,8,[0, 1, 4, 6, 2, 5]),(0xffff0000ffff0000ffff0000ffff,7,[0, 2, 1, 3, 6, 5]),(0x1010101010101010101010101010101,4,[3, 4, 6, 5]),(0x44444444444444444444444444444444,7,[2, 5, 6, 4, 3]),(0x22222222222222222222222222222222,5,[2, 3, 6, 5, 4]),(0x50505050505050505050505050505050,7,[1, 5, 6, 4, 3]),(0x550055005500550055005500550055,5,[1, 2, 5, 4, 6]),(0x5555000055550000555500005555,5,[1, 2, 6, 3, 5]),(0xaaaa0000aaaa0000aaaa0000aaaa,5,[2, 1, 3, 5, 6]),(0xaaaaaaaa00000000aaaaaaaa,5,[3, 1, 2, 4, 6]),(0xaaaaaaaaaaaaaaaa,5,[1, 4, 5, 3, 2]),(0x30303030303030303030303030303030,5,[0, 3, 6, 5, 4]),(0x330033003300330033003300330033,5,[0, 2, 5, 4, 6]),(0xcccc0000cccc0000cccc0000cccc,5,[0, 2, 5, 3, 6]),(0xcccccccc00000000cccccccc,5,[0, 3, 4, 2, 6]),(0x4444444444444444,4,[4, 5, 3, 2]),(0xf000f000f000f000f000f000f000f0,7,[0, 1, 5, 6, 4]),(0xf0f00000f0f00000f0f00000f0f,5,[0, 1, 3, 6, 5]),(0xf0f00000f0f00000f0f00000f0f0,5,[0, 1, 6, 5, 3]),(0xf0f0f0f000000000f0f0f0f0,7,[0, 6, 3, 1, 4]),(0xf0f0f0f0f0f0f0f0,5,[0, 5, 1, 3, 4]),(0xffffffff,5,[0, 3, 1, 4, 2])]
theorem b12_Y : ∀ s ∈ b12_Z, SliceN true b12_R b12_T s := by
  unfold b12_Z
  simp only [List.forall_mem_cons]
  exact ⟨b12_S0,b12_S1,b12_S2,b12_S3,b12_S4,b12_S5,b12_S6,b12_S7,b12_S8,b12_S9,b12_S10,b12_S11,b12_S12,b12_S13,b12_S14,b12_S15,b12_S16,b12_S17,b12_S18,b12_S19,b12_S20,b12_S21,by simp⟩
def b12_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(3,[]),(10,[]),(8,[]),(19,[]),(5,[]),(15,[]),(9,[]),(12,[]),(0,[]),(21,[]),(16,[]),(0,[(1,0,2)]),(16,[(1,0,4)]),(0,[(3,0,2)]),(16,[(3,0,4)]),(0,[(1,0,5)]),(16,[(1,0,2)]),(0,[(1,0,3)]),(16,[(1,0,3)]),(0,[(3,0,3)]),(16,[(3,0,3)]),(17,[]),(11,[]),(0,[(0,1,2)]),(19,[(0,3,4)]),(13,[]),(0,[(2,1,2)]),(19,[(2,3,4)]),(14,[]),(0,[(2,1,5)]),(0,[(0,1,3)]),(0,[(2,1,3)]),(19,[(3,1,3)]),(18,[]),(3,[(2,0,3)]),(3,[(2,0,2)]),(20,[]),(3,[(1,1,3)]),(0,[(1,2,5)]),(16,[(1,2,4)]),(7,[]),(0,[(2,2,5)]),(16,[(3,2,4)]),(0,[(0,2,3)]),(16,[(0,3,4)]),(3,[(1,2,3)]),(5,[(1,2,3)]),(0,[(1,2,3)]),(16,[(1,3,4)]),(19,[(1,1,4)]),(0,[(2,2,3)]),(16,[(3,3,4)]),(19,[(3,1,4)]),(0,[(3,2,3)]),(16,[(2,3,4)]),(19,[(2,1,4)]),(3,[(1,1,2)]),(0,[(1,3,5)]),(16,[(1,2,3)]),(0,[(2,3,5)]),(16,[(3,2,3)]),(0,[(1,0,2),(0,3,6)]),(0,[(1,0,2),(3,3,6)]),(16,[(3,0,4),(1,2,5)]),(3,[(2,1,3)]),(19,[(2,0,4)]),(19,[(2,0,1)]),(5,[(2,2,3)]),(0,[(1,0,3),(3,2,6)]),(16,[(1,0,3),(3,2,5)]),(5,[(1,0,3)]),(16,[(1,1,4)]),(19,[(1,3,4)]),(3,[(1,0,2)]),(19,[(1,1,3)]),(16,[(1,1,3)]),(0,[(0,1,4)]),(16,[(3,1,3)]),(19,[(0,1,3)]),(4,[]),(0,[(0,1,2),(1,0,6)]),(1,[(2,2,5)]),(3,[(3,1,3)]),(0,[(2,1,3),(1,0,6)]),(0,[(2,1,3),(1,2,6)]),(19,[(0,1,4)]),(16,[(1,2,4),(1,3,4)]),(16,[(1,2,4),(3,3,4)]),(0,[(1,2,5),(1,3,5)]),(16,[(1,2,4),(0,3,5)]),(3,[(1,1,3),(3,2,5)]),(16,[(1,2,4),(2,3,5)]),(0,[(0,2,3),(1,0,6)]),(16,[(0,3,4),(1,0,5)]),(0,[(0,2,3),(2,1,6)]),(0,[(0,2,3),(2,4,6)]),(0,[(0,2,3),(1,5,6)]),(16,[(0,3,4),(1,2,5)]),(0,[(0,2,3),(1,2,3)]),(6,[]),(0,[(1,2,3),(0,0,6)]),(19,[(1,1,4),(0,0,5)]),(0,[(1,2,3),(3,0,6)]),(16,[(1,3,4),(3,0,5)]),(19,[(1,1,4),(3,0,5)]),(16,[(1,3,4),(3,2,5)]),(16,[(3,3,4),(1,2,5)]),(0,[(2,2,3),(3,2,3)]),(16,[(3,3,4),(2,3,4)]),(0,[(1,3,5),(2,3,5)]),(16,[(3,2,3),(1,4,5)]),(0,[(0,2,3),(1,5,6),(1,2,3)]),(0,[(0,2,3),(1,2,3),(3,6,7)]),(0,[(2,2,3),(3,2,3),(1,6,7)])]
def b12_t : Tabs := (b12_C.map (mkCut true b12_Z),[(22,70),(14,28)],[],[(1,0x8880020000020200000),(2,0xc888004000004040c000),(4,0x400000e00000e0e0c000),(8,0x40001f00ff000000c000),(16,0x3777000000e0000020e00000),(32,0x3777000000001f003f0000000000),(64,0x1f00ff1f1f08880000000000000000)])
theorem b12_W : TabsP true b12_R b12_T b12_t := ⟨cutsGood b12_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b12_d : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,238]
def b12_P : List Nat := [24,47,12,27,38,23,51,39,42,48,186,58,30,35,81,54,46,84,57,56,29,37,50,53,40,41,69,99,105,110,17,34,26,104,59,60,62,49,83,87,66,36,55,92,75,31,32,33,43,98,109,13,14,21,22,61,74,90,76,80,187,85,18,19,20,28,45,52,103,82,94,95,96,97,15,16,25,44,113,114,115,63,64,65,67,68,70,71,72,73,77,78,79,86,88,89,91,93,100,101,102,106,107,108,111,112]
noncomputable def b12_D10 : List StD := ([
([w0,w1,w2,w3,w4,w1R,w2b],0x1000030303000030000300000300)] : List (List Nat × Nat)).map fun p => (p.1, rdS b12_P b12_d 900 p.2 b12_d)
noncomputable def b12_D9 : List StD := ([
([w0,w1,w2,w3,w4,wi,w1R,w2b],0x100000006c6d06c6d06d6c06c6d000000000000000000),
([wk,w0,w1,w2,w3,w4,w1R,w2b],0x1000019b19c019b19c000000000000000000003000),
([w0,w1,w2,w3,w4,w1R,w1S,w2b],0x100000003f7f07f3f003f7f00000000000000003f00),
([w0,w1,w2,w3,w4,w1R,w2b,w2c],0x100000003018818901881890188189000000000000000000),
([w2d,w0,w1,w2,w3,w4,w1R,w2b],0x100006e6f06e6f06e6f000000000000000000036e6f000),
([w0,wl,w1,w2,w3,w4,w1R,w2b],0x1006003003000000000000603000000000),
([w0,wt,w1,w2,w3,w4,w1R,w2b],0x104900019d019d001010010000000003000000000),
([wv,w0,w1,w2,w3,w4,w1R,w2b],0x102d002d018a018a018a01010101000000000000404003000),
([w1V,w0,w1,w2,w3,w4,w1R,w2b],0x100005e005e000000005e000000001d001d03000),
([w0,w2e,w1,w2,w3,w4,w1R,w2b],0x100005f05f05f010101010000000003000000000),
([w2f,w0,w1,w2,w3,w4,w1R,w2b],0x10480048068068068010101010000000000000003000),
([w0,w1,wB,w2,w3,w4,w1R,w2b],0x1000030000003000030040004000000000),
([wD,w0,w1,w2,w3,w4,w1R,w2b],0x100003003000005a005a03000000001e0003000),
([w0,w1,w2g,w2,w3,w4,w1R,w2b],0x1006003003000000060300000000000000),
([w2h,w0,w1,w2,w3,w4,w1R,w2b],0x100650030030000302e0062e030000000000603000),
([w0,w1,w2,w3,w4,w1R,w2i,w2b],0x10000000393a03a3903a0393a0000001801800180393a00180180018018393a0018),
([w2j,w0,w1,w2,w3,w4,w1R,w2b],0x100006919e006900000400046919e001900019001900003000),
([w0,w1,w2,w3,w2k,w4,w1R,w2b],0x1001b0000018b29018b29003050296000290000018b29061e0000000),
([w0,w1,w2,w3,w4,w1R,w2b,w2l],0x100707001b0702f4e04e2f04e2f04e2f01a01a0701a02f02020270204e2f021a020202702024e2f021a02),
([w2m,w0,w1,w2,w3,w4,w1R,w2b],0x102800018c38018c3800386028003804042800418c380461e019019001901901900003000),
([w2n,w0,w1,w2,w3,w4,w1R,w2b],0x100005b2c05b2c05b2c0502c2b02c02c00005b2c02c000000000035b2c0500),
([w0,w1,w2,w3,w4,w1R,w2b,w2o],0x100000004c4b04b4c004b4c0000001c01c001c04b4c001c01c001c01c4b4c001c),
([w2p,w0,w1,w2,w3,w4,w1R,w2b],0x10000784d04d0784d00000000784d000000000003784d000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b12_P b12_d 900 p.2 b12_d)
noncomputable def b12_D8 : List StD := ([
([w1,w2,w3,w4,wi,w1R,w2b,w2c],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,wi,w1R,w2i,w2b],0x100000019000000000000000000000000000000),
([w0,w1,w2,w3,w4,wi,w1R,w2b,w2l],0x100000190000000000000000000000000000000),
([w0,w1,w2,w3,w4,w1R,w2q,w2b],0x100000000000000000000000000018018),
([w2r,w0,w1,w2,w3,w4,w1R,w2b],0x10001900000000000001900190019019019000000),
([w0,w1,w2,w3,w4,w2s,w1R,w2b],0x10000190001aa0030000000000000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w2t],0x10000000000000000000000000000),
([w2u,w0,w1,w2,w3,w4,w1R,w2b],0x10019001ab00000000000000000001900000),
([w2v,w0,w1,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,wi,w1R,w2b,w2o],0x1000019000000000000000000000000000001c000),
([w0,w1,w2,w3,w4,w1R,w2w,w2b],0x10000000001ac0000000000000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w2x],0x1000000000000000000000000200002),
([w0,w2y,w1,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([wk,w1,w2,w3,w4,w1R,w1S,w2b],0x1000000000000000000000000003f00),
([wk,w2d,w1,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([wk,w0,w1,w2,w3,w4,w1R,w2b,w2o],0x100000000000000000000000001c00000000000),
([w1,w2,w3,w4,w1R,w1S,w2b,w2c],0x1000000000003f00000000000000000),
([w2z,w0,w1,w2,w3,w4,w1R,w2b],0x10001ad0000000000000590000590590000000),
([w0,w1,w2,w3,w4,w1R,w1S,w2b,w2l],0x10000000000000000000000000000000020000),
([w0,w1,w2,w3,w4,w1R,w2A,w2b],0x100000000300000000000000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w2B],0x10000000000000000000000000000),
([w2C,w0,w1,w2,w3,w4,w1R,w2b],0x101ae000000000000000000000000000),
([w2D,w0,w1,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w2d,w1,w2,w3,w4,w1R,w2b,w2c],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w1R,w2i,w2b,w2c],0x100000000000000000000000000000018000000),
([w0,w1,w2,w3,w4,w1R,w2b,w2c,w2l],0x10000000000000000000000000000000200000),
([w2E,w0,w1,w2,w3,w4,w1R,w2b],0x10000001af0003b0000000000000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w2c,w2o],0x1000000000000000000000000000000000000),
([w2F,w0,w1,w2,w3,w4,w1R,w2b],0x1000001b800000000000000000000000),
([w0,w1,w2,w3,w4,w2G,w1R,w2b],0x10000000000000000000000200000202),
([w0,w1,w2,w3,w4,w1R,w2H,w2b],0x100000000000000000000000001c001c01c),
([w2d,w0,w1,w2,w3,w4,w1R,w2i,w2b],0x100000000000000000000001800000000000000),
([w2d,w0,w1,w2,w3,w4,w1R,w2b,w2l],0x1000000000000000000000002000000190000000),
([w0,w1,w2,w3,w4,w2I,w1R,w2b],0x10060679000000061ba061b90060400000000000000),
([w2J,w0,w1,w2,w3,w4,w1R,w2b],0x100000001001000000000000002d060000),
([w0,w2K,w1,w2,w3,w4,w1R,w2b],0x100000000000000000060000000000),
([w0,wl,w1,w2,w3,w4,w1R,w2b,w2L],0x10000000000000000000005d000000000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w2L],0x1007b0000001bb000000005d7b0505d7b05d000000000),
([w2M,w0,w1,w2,w3,w4,w1R,w2b],0x1000000000002e02e02e000000000048060000),
([w2N,w0,wl,w1,w2,w3,w4,w1R,w2b],0x1000000000000000000000000000000001bc0000),
([w2N,w0,w1,w2,w3,w4,w1R,w2b],0x100001bd0000000000000000000003000),
([wv,w0,wl,w2,w3,w4,w1R,w2b],0x1000000010010000000000000502d00000),
([w0,wl,w2e,w2,w3,w4,w1R,w2b],0x1000000010010007c00005000000000000),
([w0,wl,w1,wB,w3,w4,w1R,w2b],0x1004000000000400400000403000000000),
([w2h,w0,wl,w1,w3,w4,w1R,w2b],0x100000002e002e0000603000000000040000),
([w0,wl,w1,w2,w3,w4,w1R,w2b,w2l],0x1000001b00000000000000002000000001f0000000),
([w2n,w0,wl,w1,w2,w3,w4,w1R,w2b],0x10060000000000000000000000000000000000),
([w1,w1f,w2,w3,w4,w1R,w2b],0x1000018e018e0010100100000000000),
([w1i,w0,w1,w2,w3,w4,w1R,w2b],0x100000001000005a000000000010100000),
([w0,w1,w2,w3,w4,w1R,w2O,w2b],0x10049000000000001000000000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w2P],0x1000000000000100000020000000000),
([w2Q,w0,w1,w2,w3,w4,w1R,w2b],0x100000001000000000000000000000),
([w1V,w0,wt,w2,w3,w4,w1R,w2b],0x10000000000000000000000007d4f0000),
([w0,wt,w1,w2,w3,w4,w1R,w2b,w2o],0x10004900000000000000007d000000000000000001c),
([w2p,w0,wt,w1,w2,w3,w4,w1R,w2b],0x104900000000000000000000000000000000000),
([w0,w1,w2R,w2,w3,w4,w1R,w2b],0x100000000101001010000000000000000),
([w0,w1,w2,w3,w4,w1R,w2S,w2b],0x1040000040043000000002a0004002d000000042a),
([w2T,w0,w1,w2,w3,w4,w1R,w2b],0x10000000000018004f0000000000401d0000),
([w2U,w0,w1,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w2V],0x1004000400000000000000000000000),
([w2W,w0,w1,w2,w3,w4,w1R,w2b],0x100000000000000000000004000000),
([w0,w1,w2,w3,w4,w2X,w1R,w2b],0x10000400000300000000000050000000),
([w2f,wv,w0,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([wv,w0,w1,w2,w3,w4,w1R,w2i,w2b],0x10000000000000000000000000000000400000),
([wv,w0,w1,w2,w3,w4,w1R,w2b,w2l],0x100000000000000000000001f000000004000000),
([wv,w2n,w0,w1,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000040000000),
([wv,w0,w1,w2,w3,w4,w1R,w2b,w2o],0x10002d00000000000000001c000000000040000000),
([w2p,wv,w0,w1,w2,w3,w4,w1R,w2b],0x102d000000000000000000000000000000000004),
([w0,w1,w2,w3,w4,w2Y,w1R,w2b],0x1001d0001d000000001d00059001d04f7d00790001d000059),
([w2Z,w0,w1,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w30],0x10001d01d000000000000000000000000),
([w31,w0,w1,w2,w3,w4,w1R,w2b],0x100000000000000000000001d000000),
([w0,w1,w2,w3,w4,w1R,w32,w2b],0x1000000003000000000000050000000),
([w2f,w1V,w0,w2,w3,w4,w1R,w2b],0x10000000000000000000000004f0000),
([w1V,w0,w1,w2,w3,w2k,w4,w1R,w2b],0x1001b000000005e0000000000000001f00000001d0000),
([w1V,w0,w1,w2,w3,w4,w1R,w2b,w2l],0x1000001b0000000000000200001f00000001d0000000),
([w2m,w1V,w0,w1,w2,w3,w4,w1R,w2b],0x100000000000040000000000000000000000001d),
([w1V,w2n,w0,w1,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000000000001d),
([w2f,w0,w2e,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w33,w0,w1,w2,w3,w4,w1R,w2b],0x100000000101000000000000001010000),
([w0,w2e,w1,w2,w3,w4,w34,w1R,w2b],0x10000000000000000200000000000000000000),
([w0,w1,w2,w3,w4,w34,w1R,w2b],0x10000000000000000200000200020000),
([w35,w0,w2e,w1,w2,w3,w4,w1R,w2b],0x10000000000040000000000000000000000000),
([w0,w1,w2,w3,w4,w1R,w36,w2b],0x10000000000000000000007c0000000),
([w0,w2e,w1,w2,w3,w4,w1R,w2i,w2b],0x100000000000000001800000000000000000000),
([w2j,w0,w2e,w1,w2,w3,w4,w1R,w2b],0x1000000000002a0000000000000000000005f0000),
([w0,w2e,w1,w2,w3,w4,w1R,w2b,w2l],0x100000000000000000200000400000000000000),
([w2m,w0,w2e,w1,w2,w3,w4,w1R,w2b],0x10000000000040000000000000000000000000),
([w2f,w37,w1,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w37,w1,w2,w3,w4,w1R,w2b],0x100007e07e07e0101010100000000000),
([w0,w1,w38,w2,w3,w4,w1R,w2b],0x1000000000000101000000000000000),
([w0,w1,w2,w3,w4,w39,w1R,w2b],0x100000000001be000000000000000000),
([w0,w1,w2,w3,w4,w1R,w3a,w2b],0x100000000000001000000000000000),
([w2f,w0,w1,w2,w3,w4,w1R,w2i,w2b],0x1000000480000000000180000000000000000000018),
([w2f,w2j,w0,w1,w2,w3,w4,w1R,w2b],0x100048000000002a000000000000006800000000002a0),
([w2f,w0,w1,w2,w3,w4,w1R,w2b,w2l],0x1000000000000000002000001f000000000000002),
([w2f,w2m,w0,w1,w2,w3,w4,w1R,w2b],0x1000000000004000000000000000000000000190),
([w2f,w0,w1,w2,w3,w4,w1R,w2b,w2o],0x10000000000000000000000000000000000001c),
([w3b,w0,w1,w2,w3,w4,w1R,w2b],0x10000000000040000000000040400000),
([w0,w1,w2,w3,w4,w1R,w2b,w3c],0x1007005050700000007002f00400001a01a000000),
([w3d,w0,w1,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w2n,w0,w1,wB,w2,w3,w1R,w2b],0x1000002b02c050003b00003b0000000002b000500),
([w0,w1y,w1,w2,w3,w4,w1R,w2b],0x1000000010010005a05a00004900000000000),
([w3e,w0,w1,w2,w3,w4,w1R,w2b],0x100000000000000000000000060000),
([w0,w1,w2,w3,w4,w1R,w2b,w3f],0x10028001e01e5028003800000000000000000000),
([w3g,w0,w1,w2,w3,w4,w1R,w2b],0x10050700000000000000000001e07060000),
([w0,w1,w2,w3,w4,w3h,w1R,w2b],0x100001e000290030000000000000000000),
([w2h,wD,w0,w1,w3,w4,w1R,w2b],0x1005000000000000000003000000000),
([wD,w0,w1,w2,w3,w2k,w1R,w2b],0x10050580000500000000000000050060000),
([wD,w0,w1,w2,w3,w4,w1R,w2b,w2l],0x100005000000000000000000000000001e000000),
([wD,w2n,w0,w1,w2,w3,w4,w1R,w2b],0x1000000000000000000000000000001e0000000),
([wD,w2n,w0,w1,w2,w3,w1R,w2b],0x10000500000000000002b00500051e0000005),
([w3i,w0,w1,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w2h,w0,w1,w2g,w3,w4,w1R,w2b],0x1000000000603000000000000000000),
([w0,w1,w2,w3,w4,w3j,w1R,w2b],0x100070070000001a600000000000000000),
([w0,w1,w2g,w2,w3,w4,w1R,w2b,w2l],0x10000000000001a00001e00000000000000000000),
([w0,w3k,w1,w2,w3,w4,w1R,w2b],0x1000000000002e0000007c00000000000),
([w0,w1,w2,w3,w4,w3l,w1R,w2b],0x10002b05000000000000000000000000),
([w2h,w0,w1,w2,w3,w4,w1R,w2b,w2l],0x100000600000001a0000000000000000000050000),
([w0,w1,w2,w3,w4,w1R,w2i,w2q,w2b],0x10000019000000000000000000000000001800000),
([w3m,w0,w1,w2,w3,w4,w1R,w2i,w2b],0x100000000000000000000000180000000000000),
([w3m,w0,w1,w2,w3,w4,w1R,w2b],0x1000000000000000000000180000000),
([w0,w3n,w1,w2,w3,w4,w1R,w2i,w2b],0x1000000490000000000018000000000000000000018),
([w0,w3n,w1,w2,w3,w4,w1R,w2b],0x100000000000018018000000000000000),
([w2T,w0,w1,w2,w3,w4,w1R,w2i,w2b],0x10000002d000000000001800000000000000401d0000),
([w0,w1,w2,w3,w4,w1R,w2i,w2b,w2l],0x1007000000000000000000000000000180000000),
([w0,w1,w2,w3,w1R,w2i,w2b,w2l],0x100701b0707003900071bf0700000000000000000),
([w2m,w0,w1,w2,w3,w1R,w2i,w2b],0x100280000281c800000000000000000003902800),
([w2n,w0,w1,w2,w3,w4,w1R,w2i,w2b],0x1000000000000000000000000000000000000),
([w0,w1,w2,w3,w4,w2i,w2b,w2o],0x100000003a07a007a000000000000000000),
([w0,w1,w2,w3,w4,w1R,w3o,w2i,w2b],0x10000000000000393a000000000001800000001800000),
([w0,w1,w2,w3,w4,w1R,w3o,w2b],0x100001b0000301c9000005800000000000000),
([w0,w1,w2,w3,w4,w1R,w2i,w2b,w3p],0x1000000000070000000000000000000180000000),
([w0,w1,w2,w3,w4,w1R,w2b,w3p],0x100700000000000000000000000000),
([w3q,w0,w1,w2,w3,w4,w1R,w2i,w2b],0x100000028000000000000000000000000000000),
([w3q,w0,w1,w2,w3,w4,w1R,w2b],0x10280000000000000005c000000000000),
([w3r,w0,w1,w2,w3,w4,w1R,w2i,w2b],0x1000000000000000000000000000000000000),
([w3r,w0,w1,w2,w3,w4,w1R,w2b],0x1000001ca00002b0000000000000000000),
([w0,w3s,w1,w2,w3,w4,w1R,w2b],0x1000000000000000000000000002a02a0),
([w0,w3t,w1,w2,w3,w4,w1R,w2b],0x1000000000002a02a0000402a00000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w3u],0x1007070000000000000000000000000),
([w0,w1,w2,w3,w4,w1R,w3v,w2b],0x1000000000000002b00000000000000),
([w2j,w0,w1,w2,w3,w1R,w2b,w2l],0x10000690006000000000000000000000),
([w0,w1,w2,w3,w4,w3w,w1R,w2b],0x10000000000000000000000000000),
([w1,w2,w3,w4,w3w,w1R,w2b],0x1000000018f198018f1980005061e00061e001f0001f01f),
([w3x,w0,w1,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w3x,w0,w2,w3,w4,w1R,w2b],0x1000019901990010100100000000000),
([w3y,w0,w1,w2,w3,w4,w1R,w2b],0x1000000029029002900000000000001e00000),
([w3y,w0,w1,w3,w4,w1R,w2b],0x1000019a2902919a000000000002901e001e00),
([w0,w1,w2,w3,w4,w1R,w3z,w2b],0x10000000006a3c00005805800000000000000),
([w0,w1,w2,w3,w4,w3z,w2b],0x100006a3c06a3c00503c6003c00006a3c03c6000000),
([w2n,w0,w1,w2,w3,w4,w1R,w2b],0x100000000050000000000000000000),
([w0,w1,w2,w3,w2k,w1R,w2b,w2l],0x1000000001b1cb0006050000000000000000),
([w3A,w1,w2,w3,w4,w1R,w2b,w2l],0x1019018d000191b001cc1cd0000000000000002000000),
([w0,w1,w2,w3,w4,w1R,w2b,w2l,w2t],0x1001900000000000000000000000000002000000),
([w3B,w0,w1,w2,w3,w4,w1R,w2b,w2l],0x10000000000000000000000200000000000000),
([w3B,w0,w1,w2,w3,w4,w1R,w2b],0x10000000000000000000202020000000),
([w3B,w1,w2,w3,w4,w1R,w2b,w2l],0x1000001b004a3d00001a0000021f0000002000000),
([w3B,w1,w2,w3,w4,w1R,w2b],0x100004a3d04a3d04a3d01a01a1ce01a03d021f021f021f04a3d021f00004a3d01a01f),
([w0,w3C,w1,w2,w3,w4,w1R,w2b,w2l],0x1000001b00000000000200000000000001f0000000),
([w0,w3C,w1,w2,w3,w4,w1R,w2b],0x10000000000020202000000000000000),
([w2W,w0,w1,w2,w3,w4,w1R,w2b,w2l],0x1000001b0000000000020000001f0000000040000002),
([w0,w1,w3D,w2,w3,w4,w1R,w2b,w2l],0x10000501b0000001a0000000000000000000000000),
([w0,w1,w3D,w2,w3,w4,w1R,w2b],0x10050700001a01a01a01a00701a000000000000000),
([w3g,w0,w1,w2,w3,w4,w1R,w2b,w2l],0x10000501b0000001a00000000000000000001e00500002),
([w2n,w0,w1,w2,w3,w4,w1R,w2b,w2l],0x1000000000000000000000000000000000000),
([w2n,w0,w1,w2,w3,w1R,w2b,w2l],0x100000005000000000000000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w2l,w2o],0x100000070000000000000000000000001c000000),
([w2p,w0,w1,w2,w3,w4,w1R,w2b,w2l],0x10007000000000000000000000000000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w2l,w3p],0x100000700001b0000000000000000000020000000),
([w3E,w0,w1,w2,w3,w4,w1R,w2b,w2l],0x10070001b0000000000000000000000000000000),
([w3E,w0,w1,w2,w3,w4,w1R,w2b],0x1070070071cf00000000000000000000000),
([w0,w3F,w1,w2,w3,w4,w1R,w2b],0x1000000000000000000000000001901f0),
([w0,w3G,w1,w2,w3,w4,w1R,w2b],0x10000000000040000040400000000000),
([w0,w1,w3H,w2,w3,w4,w1R,w2b],0x100502800003800003801e0000000000000000),
([w0,w1,w2,w3,w4,w1R,w3I,w2b],0x100280000000281d80000000000000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w2l],0x10000000000000000000000000000),
([w2m,w2n,w0,w1,w2,w3,w1R,w2b],0x1006b3e0050000000000000000000005000),
([w2m,w2n,w0,w1,w2,w3,w1R],0x106b3e03e603e006b3e03e60000006b3e05000000001b),
([w2m,w0,w1,w2,w3,w4,w1R,w2b,w2o],0x100028000000000000000000000000000000000),
([w2m,w2p,w0,w1,w2,w3,w4,w1R,w2b],0x102800000000000000000000000000000000000),
([w0,w3J,w1,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w0,w3K,w1,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w0,w1,w3L,w2,w3,w4,w1R,w2b],0x1000000003b03b03b002b03b000000000000000),
([w0,w1,w2,w3,w4,w1R,w3M,w2b],0x1000000000000002b00000000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w2o,w2B],0x1000000000000000000000000000000000000),
([w3N,w0,w1,w2,w3,w4,w1R,w2b],0x1000000000000000000001c01c0000000),
([w0,w3O,w1,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w31,w0,w1,w2,w3,w4,w1R,w2b,w2o],0x1000480000000000000000000000000001d0000001c),
([w0,w1,w2,w3,w4,w1R,w2b,w2o,w3p],0x10000007000000000000000000000001c0000000),
([w3P,w0,w1,w2,w3,w4,w1R,w2b,w2o],0x1000280000000000000000000000000000004b4c000),
([w3Q,w0,w1,w2,w3,w4,w1R,w2b],0x10000000002b0000000000000000000),
([w2p,w0,w1,w2,w3,w4,w2b,w2o],0x100004d01d900000000000000000000000),
([w0,w3R,w1,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w0,w3S,w1,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w2p,w0,w1,w2,w3,w4,w3T,w1R,w2b],0x10700000000000000000000000000000000000),
([w0,w1,w2,w3,w4,w3T,w1R,w2b],0x1070000700071da00000000000000000000),
([w2p,w0,w1,w2,w3,w3U,w4,w1R,w2b],0x102800000000000000000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b12_P b12_d 900 p.2 b12_d)
noncomputable def b12_D7 : List StD := ([
([w1,w2,w3,w4,w2s,w1R,w2c],0x1000000000000000000000),
([w0,w1,w2,w3,w4,w1R,w3V],0x1000000000000000000000),
([w3W,w0,w1,w2,w3,w4,w1R],0x1000000000000000000000),
([w3X,w0,w1,w3,w4,w1R,w2b],0x1000000000000000000000),
([w3B,w1,w2,w3,w4,w1R,w2b],0x1000000000000000000000),
([w0,w1,w2,w3,w4,w2w,w2b,w2o],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w3Y],0x10000000000000000000000000000),
([w2d,w1,w2,w3,w4,w1R,w2x],0x1000000000000000000000),
([w2z,wk,w1,w2,w3,w1R,w2b],0x1000000000000000000000),
([wk,w1,w2,w3,w2G,w1R,w2b],0x1000000000000000000000),
([w1,w2,w3,w4,w1R,w2A,w2c],0x1000000000000000000000),
([w3Z,w0,w1,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w1R,w40,w2b],0x10000000000000000000000000000),
([w41,w0,w1,w3,w4,w1R,w2b],0x1000000000000000000000),
([w0,w1,w2,w3,w4,w1R,w42,w2b],0x10000000000000000000000000000),
([w0,w1,w2,w3,w2G,w1R,w2i,w2b],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w1R,w43,w2b],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w2H,w2i,w2b],0x10000000000000000000000000000),
([w44,w0,w1,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w0,w1,wB,w3,w2I,w1R,w2b],0x1000790000001000000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w45],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w46],0x10000000000000000000000000000),
([wv,w0,w2,w3,w4,w1R,w2b,w2L],0x10000000000000000000000000000),
([w0,w2e,w2,w3,w4,w1R,w2L],0x1000000000000000000000),
([w0,w1,w2,w3,w4,w1R,w2L,w2l],0x10000000000000000000000000000),
([w2n,w0,w1,w2,w3,w4,w1R,w2L],0x10000000000000000000000000000),
([w47,w0,w1,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w48,w1,w2,w3,w4,w1R,w2b],0x1000000000000000000000),
([w0,w1,w2,w3,w4,w49,w2b],0x1000000000000000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w2L],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w4a,w1R,w2b],0x10000000000000000000000000000),
([w2h,w2N,w0,w1,w3,w4,w1R],0x1000000000000000000000),
([w2N,w0,w1,w2,w3,w4,w1R,w2l],0x10000000000000000000000000000),
([w0,wl,w2,w3,w4,w34,w1R,w2b],0x10000000000000000000000000000),
([w0,wl,w1,w3,w4,w1R,w2b,w3c],0x1000001b000000040000000000000000),
([w2n,w0,wl,w1,wB,w3,w1R,w2b],0x10000000000000000000000000000),
([w4b,w0,w1,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w0,w4c,w1,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w1V,w1f,w2,w3,w4,w1R,w2b],0x10000000000000000004f000),
([w1,w1f,w2,w3,w4,w1R,w2b,w2o],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w2O,w2b,w2o],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w4d],0x10000000000000000000000000000),
([w4e,w0,w1,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w1V,w0,w2,w3,w4,w1R,w2b,w2P],0x10000000000000000000000000000),
([w4f,w0,w1,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w0,w4g,w1,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w2f,w0,w2,w3,w4,w1R,w2S,w2b],0x10000000000000000000000000000),
([w4h,w0,w1,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w4i],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w34,w1R,w2b],0x10000000000000000000000000000),
([w4j,w0,w1,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w4k,w1,w2,w3,w4,w1R,w2b],0x1000000000000000000000),
([w0,w1,w2,w3,w4,w1R,w4l,w2b],0x10000000000000000000000000000),
([w1,w2,w3,w4,w4m,w1R,w2b],0x1000000000000000000000),
([w2f,w0,w2,w3,w4,w2X,w1R],0x1000000000000000000000),
([w4n,w0,w1,w3,w4,w1R,w2b],0x1000000000000000000000),
([wv,w37,w2,w3,w4,w1R,w2b],0x1000000000000000000000),
([w4o,w1,w2,w3,w4,w1R,w2b],0x1000000000000000000000),
([w2f,w0,w2,w3,w4,w2Y,w1R,w2b],0x10000000000000000000000000000),
([w0,w1,w4p,w3,w4,w1R,w2b],0x10001d000000000000000000),
([w4q,w0,w1,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w4r,w1R,w2b],0x10000000000000000000000000000),
([w4s,w0,w1,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w4t,w1,w2,w3,w4,w1R,w2b],0x1000000000000000000000),
([w0,w1,w2,w3,w4,w4u,w1R,w2b],0x10000000000000000000000000000),
([w1,w2,w3,w4,w1R,w4v,w2b],0x1000000000000000000000),
([w2f,w0,w2,w3,w4,w1R,w32],0x1000000000000000000000),
([w4w,w0,w1,w3,w4,w1R,w2b],0x1000000000000000000000),
([w0,w1,w2,w3,w4,w1R,w4x,w2b],0x10000000000000000000000000000),
([w1V,w37,w2,w3,w4,w1R,w2b],0x1000000000000000000000),
([w1V,w0,w1,w2,w3,w4,w3z,w2b],0x10000000000000000000000000000),
([w2m,w1V,w2n,w0,w1,w2,w3,w1R],0x10000000000000000000000000001b0),
([w2f,w0,w2,w3,w4,w34,w1R,w2b],0x10000000000000000000000000000),
([w4y,w1,w2,w3,w4,w34,w1R,w2b],0x10000000000000000000000000000),
([w4y,w1,w2,w3,w4,w1R,w2b],0x1000000000000000000000),
([w0,w1,w2,w3,w34,w1R,w2i,w2b],0x10000000000000000000000000000),
([w2j,w0,w1,w2,w3,w34,w1R,w2b],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w1R,w4z,w2b],0x10000000000000000000000000000),
([w4A,w0,w1,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w36,w2i,w2b],0x10000000000000000000000000000),
([w4B,w0,w1,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w3q,w0,w2e,w1,w2,w3,w4,w1R],0x10000000000000000000000000000),
([w0,w1,w4C,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w0,w1,w4D,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w37,w1,w2,w3,w4,w1R,w2i,w2b],0x10000000000000000000000000000),
([w37,w1,w2,w3,w4,w1R,w2b,w2l],0x10000000000000000000000000000),
([w37,w1,w2,w3,w4,w1R,w2b,w2o],0x10000000000000000000000000000),
([w4E,w0,w1,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w4F,w0,w1,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w2f,w3q,w0,w1,w2,w3,w4,w1R],0x10000000000000000000000000005c0),
([w4G,w1,w2,w3,w4,w1R,w2b,w3c],0x10000000000000000000000000000),
([w4G,w1,w2,w3,w4,w1R,w2b],0x1000000000000000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w4H],0x10000000000000000000000000000),
([w2n,w0,w1,w2,w3,w1R,w3f],0x10000000000000000600000),
([w4I,w1,w2,w3,w4,w1R,w2b],0x1000000000000000000000),
([w2h,w0,w1,w3,w4,w3h,w1R],0x1000000000000000000000),
([wD,w0,w1,w2,w3,w3z,w2b],0x100005000000000000500000),
([wD,w3B,w1,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w4J,w1R,w2b],0x10000000000000000000000000000),
([w2h,w3B,w1,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w2z,w0,w1,w2,w3,w1R,w2i,w2b],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w1R,w2i,w3V],0x10000000000000000000000000000),
([w3W,w0,w1,w2,w3,w4,w1R,w2i],0x10000000000000000000000000000),
([w1,w4K,w2,w3,w4,w1R,w2i,w2b],0x1000000000000000000000001800000),
([w1,w4K,w2,w3,w4,w1R,w2b],0x1000000000000000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w4L],0x10000000000000000000000000000),
([w3B,w1,w2,w3,w4,w1R,w2i,w2b],0x10000000000000000000000000000),
([w3E,w0,w1,w2,w3,w4,w2i,w2b],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w1R,w3o,w2l],0x10000000000000000000000000000),
([w3q,w0,w1,w2,w3,w4,w1R,w2l],0x100000000000000005c000000000000),
([w3A,w1,w2,w3,w1R,w2i,w2b,w2l],0x1000018d000000000000000000000000),
([w3B,w1,w2,w3,w1R,w2i,w2b,w2l],0x10000000000000000000000000000),
([w0,w1,w2,w3,w2i,w2b,w2l,w2o],0x10000000000000000000000000000),
([w3E,w0,w1,w2,w3,w2i,w2b,w2l],0x10000000000000000000000000000),
([w0,w1,w2,w3,w1R,w3o,w2i,w2l],0x10000000000000000000000000000),
([w3q,w0,w1,w2,w3,w1R,w2i,w2l],0x10000000000000000000000000000),
([w0,w1,w2,w3,w1R,w2i,w2b,w2l],0x10000000000000000000000000000),
([w2m,w0,w1,w2,w3,w2i,w2b,w2o],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w3M,w2i,w2b],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w3p],0x10000000000000000000000000000),
([w3q,w2n,w0,w1,w2,w3,w4,w1R],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w3o,w2i,w2o],0x10000000007a0000000000000000000),
([w0,w1,w2,w3,w4,w3o,w2o],0x100000000058000000000000),
([w3q,w0,w1,w2,w3,w4,w2i,w2o],0x10000000000000000000000000000),
([w1,w2,w3,w4,w1R,w2i,w4M,w2b],0x10000000000000000000000000000),
([w4N,w0,w2,w3,w4,w1R,w2i,w2b],0x10000000000000000000000000000),
([w4O,w0,w1,w3,w4,w1R,w2i,w2b],0x10000000000000000000000000000),
([w3q,w0,w1,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w1R,w3o,w3p],0x10000000000000000000000000000),
([w1,w2,w3,w4,w1R,w4M,w2b],0x1000000000000000000000),
([w4N,w0,w2,w3,w4,w1R,w2b],0x1000000000000000000000),
([w4O,w0,w1,w3,w4,w1R,w2b],0x1000000000000000000000),
([w4P,w1,w2,w3,w4,w1R,w2i,w2b],0x10000000000000000000000000000),
([w3q,w0,w1,w2,w3,w4,w1R,w3p],0x100000000000000005c000000000000),
([w4Q,w1,w2,w3,w4,w1R,w2b,w3p],0x10000000000000000000000000000),
([w4P,w1,w2,w3,w4,w1R,w2b,w3p],0x10000000000000000000000000000),
([w4P,w1,w2,w3,w4,w1R,w2b],0x1000000000000000000000),
([w3E,w0,w1,w2,w3,w4,w2b,w3p],0x10000000000000000000000000000),
([w3q,w3r,w0,w1,w2,w3,w4,w1R],0x10000000000000000000000000000),
([w0,w1,w2,w3,w3T,w1R,w2i,w2b],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w3T,w1R,w2b],0x10000000000000000000000000000),
([w2j,w3A,w1,w2,w3,w1R,w2b,w2l],0x10000000000000000000000000000),
([w2j,w3B,w1,w2,w3,w1R,w2b,w2l],0x10000000000000000000000000000),
([w4R,w0,w1,w2,w3,w4,w3z,w2b],0x10000000000000000000000000000),
([w0,w1,w2,w3,w3z,w2b,w2l],0x10000019f00600000000000000),
([w4S,w0,w1,w2,w3,w1R,w2b,w2l],0x10000000000000000000000000000),
([w4S,w0,w1,w2,w3,w1R,w2b],0x1001b1a800500000000000000000),
([w3B,w1,w2,w3,w4,w1R,w2b,w2l],0x10000000000000000000000000000),
([w3A,w1,w2,w3,w4,w1R,w2b,w3p],0x10000000000000000000000000000),
([w3E,w3A,w1,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w3B,w1,w3D,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w3g,w3B,w1,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w3B,w1,w2,w3,w4,w1R,w2b,w3p],0x10000000000000000000000000000),
([w3E,w3B,w1,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w3B,w4T,w1,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w3B,w1,w2,w3,w4,w1R,w2b,w2o],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w1R,w4U,w2b],0x10000000000000000000000000000),
([w4k,w1,w2,w3,w4,w1R,w2b,w2l],0x10000000000000000000000000000),
([w4I,w1,w2,w3,w4,w1R,w2b,w2l],0x10000000000000000000000000000),
([w3E,w0,w1,w2,w3,w4,w2b,w2o],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w4V,w1R,w2b],0x10000000000000000000000000000),
([w4P,w1,w2,w3,w4,w1R,w2b,w2l],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w3I,w2b,w2o],0x10000000000000000000000000000),
([w3A,w1,w2,w3,w4,w1R,w2b,w2l],0x10000000000000000000000000000),
([w3E,w0,w1,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w2n,w4S,w0,w1,w2,w3,w1R],0x1000000000000000001b1a905000),
([w4W,w0,w1,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w1,w4X,w2,w3,w4,w1R,w2b],0x1000000000000000000000),
([w2C,w0,w1,w2,w3,w4,w1R,w2o],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w4Y,w1R,w2b],0x10000000000000000000000000000),
([w4t,w1,w2,w3,w4,w1R,w2b,w2o],0x10000000000000000000000000000),
([w4P,w1,w2,w3,w4,w1R,w2b,w2o],0x10000000000000000000000000000),
([w3q,w0,w1,w2,w3,w4,w1R,w2o],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w1R,w3u,w2o],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w3T,w2b,w2o],0x10000000000000000000000000000),
([w1,w4Z,w2,w3,w4,w1R,w2b],0x1000000000000000000000),
([w50,w1,w2,w3,w4,w3T,w1R,w2b],0x10000000000000000000000000000),
([w51,w1,w2,w3,w4,w3T,w1R,w2b],0x10000000000000000000000000000),
([w51,w1,w2,w3,w4,w1R,w2b],0x1000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b12_P b12_d 900 p.2 b12_d)
noncomputable def b12_D6 : List StD := ([
([w0,w2,w3,w4,w34,w1R,w2L],0x1000000000000000000000),
([w52,w0,w2,w3,w4,w1R,w2L],0x1000000000000000000000),
([w37,w2,w3,w4,w1R,w2S,w2b],0x1000000000000000000000),
([w37,w2,w3,w4,w2Y,w1R,w2b],0x1000000000000000000000),
([w3q,w3E,w0,w1,w2,w3,w4],0x1000000000000000000000),
([w53,w0,w1,w2,w3,w4,w1R],0x1000000000000000000000),
([w3q,w4Q,w1,w2,w3,w4,w1R],0x1000000000000000000000),
([w3q,w3A,w1,w2,w3,w4,w1R],0x1000000000000000000000),
([w54,w1,w2,w3,w4,w1R,w2b],0x1000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b12_P b12_d 900 p.2 b12_d)
def b12_D5 : List StD := []
theorem b12_I5 : LevelN true b12_T 5 b12_D5 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b12_C6x0 : levelOK true b12_T b12_t 5 (b12_D5.map Prod.fst) ((b12_D6.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b12_I6 : LevelN true b12_T 6 b12_D6 := levelStep b12_B b12_W b12_I5 (chunks 16 b12_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b12_C6x0
  ))
set_option maxRecDepth 100000 in
theorem b12_C7x0 : levelOK true b12_T b12_t 6 (b12_D6.map Prod.fst) ((b12_D7.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b12_C7x1 : levelOK true b12_T b12_t 6 (b12_D6.map Prod.fst) ((b12_D7.drop (1*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b12_C7x2 : levelOK true b12_T b12_t 6 (b12_D6.map Prod.fst) ((b12_D7.drop (2*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b12_C7x3 : levelOK true b12_T b12_t 6 (b12_D6.map Prod.fst) ((b12_D7.drop (3*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b12_C7x4 : levelOK true b12_T b12_t 6 (b12_D6.map Prod.fst) ((b12_D7.drop (4*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b12_C7x5 : levelOK true b12_T b12_t 6 (b12_D6.map Prod.fst) ((b12_D7.drop (5*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b12_C7x6 : levelOK true b12_T b12_t 6 (b12_D6.map Prod.fst) ((b12_D7.drop (6*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b12_C7x7 : levelOK true b12_T b12_t 6 (b12_D6.map Prod.fst) ((b12_D7.drop (7*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b12_C7x8 : levelOK true b12_T b12_t 6 (b12_D6.map Prod.fst) ((b12_D7.drop (8*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b12_C7x9 : levelOK true b12_T b12_t 6 (b12_D6.map Prod.fst) ((b12_D7.drop (9*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b12_C7x10 : levelOK true b12_T b12_t 6 (b12_D6.map Prod.fst) ((b12_D7.drop (10*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b12_C7x11 : levelOK true b12_T b12_t 6 (b12_D6.map Prod.fst) ((b12_D7.drop (11*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b12_I7 : LevelN true b12_T 7 b12_D7 := levelStep b12_B b12_W b12_I6 (chunks 16 b12_D7 12 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b12_C7x0
  · exact b12_C7x1
  · exact b12_C7x2
  · exact b12_C7x3
  · exact b12_C7x4
  · exact b12_C7x5
  · exact b12_C7x6
  · exact b12_C7x7
  · exact b12_C7x8
  · exact b12_C7x9
  · exact b12_C7x10
  · exact b12_C7x11
  ))
set_option maxRecDepth 100000 in
theorem b12_C8x0 : levelOK true b12_T b12_t 7 (b12_D7.map Prod.fst) ((b12_D8.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b12_C8x1 : levelOK true b12_T b12_t 7 (b12_D7.map Prod.fst) ((b12_D8.drop (1*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b12_C8x2 : levelOK true b12_T b12_t 7 (b12_D7.map Prod.fst) ((b12_D8.drop (2*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b12_C8x3 : levelOK true b12_T b12_t 7 (b12_D7.map Prod.fst) ((b12_D8.drop (3*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b12_C8x4 : levelOK true b12_T b12_t 7 (b12_D7.map Prod.fst) ((b12_D8.drop (4*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b12_C8x5 : levelOK true b12_T b12_t 7 (b12_D7.map Prod.fst) ((b12_D8.drop (5*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b12_C8x6 : levelOK true b12_T b12_t 7 (b12_D7.map Prod.fst) ((b12_D8.drop (6*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b12_C8x7 : levelOK true b12_T b12_t 7 (b12_D7.map Prod.fst) ((b12_D8.drop (7*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b12_C8x8 : levelOK true b12_T b12_t 7 (b12_D7.map Prod.fst) ((b12_D8.drop (8*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b12_C8x9 : levelOK true b12_T b12_t 7 (b12_D7.map Prod.fst) ((b12_D8.drop (9*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b12_C8x10 : levelOK true b12_T b12_t 7 (b12_D7.map Prod.fst) ((b12_D8.drop (10*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b12_C8x11 : levelOK true b12_T b12_t 7 (b12_D7.map Prod.fst) ((b12_D8.drop (11*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b12_C8x12 : levelOK true b12_T b12_t 7 (b12_D7.map Prod.fst) ((b12_D8.drop (12*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b12_I8 : LevelN true b12_T 8 b12_D8 := levelStep b12_B b12_W b12_I7 (chunks 16 b12_D8 13 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b12_C8x0
  · exact b12_C8x1
  · exact b12_C8x2
  · exact b12_C8x3
  · exact b12_C8x4
  · exact b12_C8x5
  · exact b12_C8x6
  · exact b12_C8x7
  · exact b12_C8x8
  · exact b12_C8x9
  · exact b12_C8x10
  · exact b12_C8x11
  · exact b12_C8x12
  ))
set_option maxRecDepth 100000 in
theorem b12_C9x0 : levelOK true b12_T b12_t 8 (b12_D8.map Prod.fst) ((b12_D9.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b12_C9x1 : levelOK true b12_T b12_t 8 (b12_D8.map Prod.fst) ((b12_D9.drop (1*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b12_I9 : LevelN true b12_T 9 b12_D9 := levelStep b12_B b12_W b12_I8 (chunks 16 b12_D9 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b12_C9x0
  · exact b12_C9x1
  ))
set_option maxRecDepth 100000 in
theorem b12_C10x0 : levelOK true b12_T b12_t 9 (b12_D9.map Prod.fst) ((b12_D10.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b12_I10 : LevelN true b12_T 10 b12_D10 := levelStep b12_B b12_W b12_I9 (chunks 16 b12_D10 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b12_C10x0
  ))
theorem b12_L : LowN true b12_R b12_T 11 := lowSearch b12_B b12_I10 (by decide +kernel)
def b13_T : Nat := 0xffffffaafcccf080ffffffaafcccf080
def b13_R : List Nat := [0, 1, 2, 3, 4, 5]
def b13_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,4,12),(4,2,18),(5,1,33)]
theorem b13_B : baseOK b13_T b13_R b13_E = true := by decide +kernel
theorem b13_S0 : SliceN true b13_R b13_T (0xff00ff00ff00ff,5,[2, 0, 1, 4, 5]) := mkSlice (w:=0) b13_B b7_B b7_L (by decide +kernel)
theorem b13_S1 : SliceN true b13_R b13_T (0xffff0000ffff,5,[1, 0, 2, 3, 5]) := mkSlice (w:=0) b13_B b7_B b7_L (by decide +kernel)
theorem b13_S2 : SliceN true b13_R b13_T (0xffffffff,5,[0, 3, 4, 1, 2]) := mkSlice (w:=0) b13_B b8_B b8_L (by decide +kernel)
def b13_Z : List SliceD := [(0xff00ff00ff00ff,5,[2, 0, 1, 4, 5]),(0xffff0000ffff,5,[1, 0, 2, 3, 5]),(0xffffffff,5,[0, 3, 4, 1, 2])]
theorem b13_Y : ∀ s ∈ b13_Z, SliceN true b13_R b13_T s := by
  unfold b13_Z
  simp only [List.forall_mem_cons]
  exact ⟨b13_S0,b13_S1,b13_S2,by simp⟩
def b13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def b13_t : Tabs := (b13_C.map (mkCut true b13_Z),[],[],[(1,0xaa00000080000000aa00000080),(2,0xccc0080000000000ccc0080),(4,0x3000f080000000003000f080),(8,0x5500300070000000550030007000),(16,0x5500000c4c0000005500000c4c0000),(32,0x3330f2a0000000003330f2a00000000)])
theorem b13_W : TabsP true b13_R b13_T b13_t := ⟨cutsGood b13_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b13_d : List Nat := []
def b13_P : List Nat := [2,0,1]
noncomputable def b13_D6 : List StD := ([
([w0,w1,w2,w3,w4,w1R],0x10000100010000030200)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P b13_d 900 p.2 b13_d)
def b13_D5 : List StD := []
theorem b13_I5 : LevelN true b13_T 5 b13_D5 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b13_C6x0 : levelOK true b13_T b13_t 5 (b13_D5.map Prod.fst) ((b13_D6.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b13_I6 : LevelN true b13_T 6 b13_D6 := levelStep b13_B b13_W b13_I5 (chunks 16 b13_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b13_C6x0
  ))
theorem b13_L : LowN true b13_R b13_T 7 := lowSearch b13_B b13_I6 (by decide +kernel)
def b14_T : Nat := 0xfffefefeffccf080fffefefeffccf080
def b14_R : List Nat := [0, 1, 2, 3, 4, 5]
def b14_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,4,12),(4,2,18),(5,1,33)]
theorem b14_B : baseOK b14_T b14_R b14_E = true := by decide +kernel
theorem b14_S0 : SliceN false b14_R b14_T (0x5555555555555555,7,[1, 2, 3, 4, 5]) := mkSlice (w:=0) b14_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b14_S1 : SliceN false b14_R b14_T (0xff00ff00ff00ff,7,[0, 2, 4, 1, 5]) := mkSlice (w:=0) b14_B b10_B (lower_down b10_L) (by decide +kernel)
theorem b14_S2 : SliceN false b14_R b14_T (0xffff0000ffff,7,[0, 1, 3, 2, 5]) := mkSlice (w:=0) b14_B b10_B (lower_down b10_L) (by decide +kernel)
theorem b14_S3 : SliceN false b14_R b14_T (0xffffffff,5,[0, 1, 2, 3, 4]) := mkSlice (w:=0) b14_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b14_S4 : SliceN false b14_R b14_T (0x1111111111111111,4,[4, 5, 2, 3]) := mkSlice (w:=0) b14_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b14_S5 : SliceN false b14_R b14_T (0x505050505050505,4,[3, 5, 1, 4]) := mkSlice (w:=0) b14_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b14_S6 : SliceN false b14_R b14_T (0x333300003333,4,[0, 3, 2, 5]) := mkSlice (w:=0) b14_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b14_S7 : SliceN false b14_R b14_T (0xf000f000f000f,4,[0, 4, 1, 5]) := mkSlice (w:=0) b14_B b3_B (lower_down b3_L) (by decide +kernel)
def b14_Z : List SliceD := [(0x5555555555555555,7,[1, 2, 3, 4, 5]),(0xff00ff00ff00ff,7,[0, 2, 4, 1, 5]),(0xffff0000ffff,7,[0, 1, 3, 2, 5]),(0xffffffff,5,[0, 1, 2, 3, 4]),(0x1111111111111111,4,[4, 5, 2, 3]),(0x505050505050505,4,[3, 5, 1, 4]),(0x333300003333,4,[0, 3, 2, 5]),(0xf000f000f000f,4,[0, 4, 1, 5])]
theorem b14_Y : ∀ s ∈ b14_Z, SliceN false b14_R b14_T s := by
  unfold b14_Z
  simp only [List.forall_mem_cons]
  exact ⟨b14_S0,b14_S1,b14_S2,b14_S3,b14_S4,b14_S5,b14_S6,b14_S7,by simp⟩
def b14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(4,[]),(1,[]),(2,[]),(3,[]),(7,[]),(5,[]),(6,[]),(0,[(1,0,1)]),(1,[(0,3,4)]),(0,[(1,0,4)]),(1,[(0,3,4),(1,0,5)]),(1,[(0,3,4),(1,2,5)])]
def b14_t : Tabs := (b14_C.map (mkCut false b14_Z),[(18,48),(12,40),(12,11)],[(18,40,21,34,6,24),(33,6,40,7,11,34),(33,6,40,7,21,34)],[(1,0x20202000000800002020200000080),(2,0x4040400cc00800004040400cc0080),(4,0x1010100000f080001010100000f080),(8,0x1000000330070000100000033007000),(16,0x10000000f4c0000010000000f4c0000),(32,0x320e7e0000000000320e7e00000000)])
theorem b14_W : TabsP false b14_R b14_T b14_t := ⟨cutsGood b14_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b14_d : List Nat := [0,1,2,3,4,5,217,218,186,6,187,7,238]
def b14_P : List Nat := [188,219,11,12,8,9,10]
noncomputable def b14_D8 : List StD := ([
([w0,w1,w2,w3,w4,w1R],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b14_P b14_d 900 p.2 b14_d)
noncomputable def b14_D7 : List StD := ([
([w0,wl,w1,w2,w3,w4,w1R],0x10000000000100000000000),
([w0,w1,w2,wm,w3,w4,w1R],0x1000000020000000010000500),
([w0,w55,w1,w2,w3,w4,w1R],0x10000000006000000000000),
([w0,w1,w2,w3,w4,w1R,w1U],0x10000000000000000000007),
([w0,w1,w56,w2,w3,w4,w1R],0x1000000000000000000000),
([w0,w1,w2,w3,w4,w1R,w1W],0x10000000000000002000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b14_P b14_d 900 p.2 b14_d)
noncomputable def b14_D6 : List StD := ([
([w1,w57,w2,w3,w4,w1R],0x10000000000000300),
([w0,w1,w58,w3,w4,w1R],0x1000000000000000),
([w0,w1,w2,w59,w4,w1R],0x1000000000000000),
([w0,w1,w2,w3,w5a,w1R],0x10000000004000000),
([w1,w2,w5b,w3,w4,w1R],0x1000000000000000),
([w0,w2,w5c,w3,w4,w1R],0x1000000000000000),
([w0,w1,w2,w5d,w4,w1R],0x1000000000000000),
([w0,w1,w2,w3,w5e,w1R],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b14_P b14_d 900 p.2 b14_d)
def b14_D5 : List StD := []
theorem b14_I5 : LevelN false b14_T 5 b14_D5 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b14_C6x0 : levelOK false b14_T b14_t 5 (b14_D5.map Prod.fst) ((b14_D6.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b14_I6 : LevelN false b14_T 6 b14_D6 := levelStep b14_B b14_W b14_I5 (chunks 16 b14_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b14_C6x0
  ))
set_option maxRecDepth 100000 in
theorem b14_C7x0 : levelOK false b14_T b14_t 6 (b14_D6.map Prod.fst) ((b14_D7.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b14_I7 : LevelN false b14_T 7 b14_D7 := levelStep b14_B b14_W b14_I6 (chunks 16 b14_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b14_C7x0
  ))
set_option maxRecDepth 100000 in
theorem b14_C8x0 : levelOK false b14_T b14_t 7 (b14_D7.map Prod.fst) ((b14_D8.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b14_I8 : LevelN false b14_T 8 b14_D8 := levelStep b14_B b14_W b14_I7 (chunks 16 b14_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b14_C8x0
  ))
theorem b14_L : LowN false b14_R b14_T 9 := lowSearch b14_B b14_I8 (by decide +kernel)
def b15_T : Nat := 0xfe80fe80fe80fe80fe80fe80fe80fe80
def b15_R : List Nat := [0, 1, 2, 3]
def b15_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9)]
theorem b15_B : baseOK b15_T b15_R b15_E = true := by decide +kernel
def b15_Z : List SliceD := []
theorem b15_Y : ∀ s ∈ b15_Z, SliceN false b15_R b15_T s := by
  intro s h; cases h
def b15_C : List (Nat × List (Nat × Nat × Nat)) := []
def b15_t : Tabs := (b15_C.map (mkCut false b15_Z),[],[(12,3,8,7,5,9),(10,5,8,7,3,9),(7,8,5,10,3,12),(9,6,8,7,3,10),(7,8,6,9,5,10)],[(1,0x2800280028002800280028002800280),(2,0x4800480048004800480048004800480),(4,0x10801080108010801080108010801080),(8,0x7e007e007e007e007e007e007e007e00)])
theorem b15_W : TabsP false b15_R b15_T b15_t := ⟨cutsGood b15_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b15_d : List Nat := []
def b15_P : List Nat := [217,218,220,219,221]
noncomputable def b15_D5 : List StD := ([
([w0,w1,w2,w3],0x1025013030140201)] : List (List Nat × Nat)).map fun p => (p.1, rdS b15_P b15_d 900 p.2 b15_d)
def b15_D4 : List StD := []
theorem b15_I4 : LevelN false b15_T 4 b15_D4 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b15_C5x0 : levelOK false b15_T b15_t 4 (b15_D4.map Prod.fst) ((b15_D5.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b15_I5 : LevelN false b15_T 5 b15_D5 := levelStep b15_B b15_W b15_I4 (chunks 16 b15_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b15_C5x0
  ))
theorem b15_L : LowN false b15_R b15_T 6 := lowSearch b15_B b15_I5 (by decide +kernel)
def b16_T : Nat := 0xfffff0c0ec00a000fffff0c0ec00a000
def b16_R : List Nat := [0, 1, 2, 3, 4, 5]
def b16_E : List (Nat × Nat × Nat) := [(0,12,13),(1,24,26),(2,9,13),(3,5,13),(4,10,26),(5,6,38)]
theorem b16_B : baseOK b16_T b16_R b16_E = true := by decide +kernel
theorem b16_S0 : SliceN false b16_R b16_T (0xaaaaaaaaaaaaaaaa,7,[1, 2, 4, 5, 3]) := mkSlice (w:=1) b16_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b16_S1 : SliceN false b16_R b16_T (0xf0f0f0f0f0f0f0f0,7,[1, 4, 0, 3, 5]) := mkSlice (w:=4) b16_B b10_B (lower_down b10_L) (by decide +kernel)
theorem b16_S2 : SliceN false b16_R b16_T (0xffff0000ffff,5,[0, 1, 5, 3, 2]) := mkSlice (w:=0) b16_B b11_B (lower_down b11_L) (by decide +kernel)
theorem b16_S3 : SliceN false b16_R b16_T (0x4444444444444444,4,[2, 3, 4, 5]) := mkSlice (w:=2) b16_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b16_S4 : SliceN false b16_R b16_T (0x5050505050505050,6,[1, 3, 4, 5]) := mkSlice (w:=4) b16_B b15_B b15_L (by decide +kernel)
theorem b16_S5 : SliceN false b16_R b16_T (0x5500550055005500,4,[1, 2, 5, 4]) := mkSlice (w:=8) b16_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b16_S6 : SliceN false b16_R b16_T (0x3030303030303030,4,[0, 4, 5, 3]) := mkSlice (w:=4) b16_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b16_S7 : SliceN false b16_R b16_T (0x3300330033003300,4,[0, 4, 5, 2]) := mkSlice (w:=8) b16_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b16_S8 : SliceN false b16_R b16_T (0xf0f00000f0f0,4,[0, 1, 5, 3]) := mkSlice (w:=4) b16_B b3_B (lower_down b3_L) (by decide +kernel)
def b16_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,7,[1, 2, 4, 5, 3]),(0xf0f0f0f0f0f0f0f0,7,[1, 4, 0, 3, 5]),(0xffff0000ffff,5,[0, 1, 5, 3, 2]),(0x4444444444444444,4,[2, 3, 4, 5]),(0x5050505050505050,6,[1, 3, 4, 5]),(0x5500550055005500,4,[1, 2, 5, 4]),(0x3030303030303030,4,[0, 4, 5, 3]),(0x3300330033003300,4,[0, 4, 5, 2]),(0xf0f00000f0f0,4,[0, 1, 5, 3])]
theorem b16_Y : ∀ s ∈ b16_Z, SliceN false b16_R b16_T s := by
  unfold b16_Z
  simp only [List.forall_mem_cons]
  exact ⟨b16_S0,b16_S1,b16_S2,b16_S3,b16_S4,b16_S5,b16_S6,b16_S7,b16_S8,by simp⟩
def b16_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(5,[]),(2,[]),(6,[]),(7,[]),(0,[]),(1,[]),(4,[]),(0,[(0,0,4)]),(0,[(1,0,4)]),(1,[(1,0,3)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(8,[]),(1,[(1,1,3)]),(1,[(1,3,4)]),(1,[(1,1,4)]),(0,[(0,0,4),(1,3,5)]),(0,[(1,0,4),(0,1,5)]),(0,[(1,0,2),(0,3,5)])]
def b16_t : Tabs := (b16_C.map (mkCut false b16_Z),[(13,23),(48,43),(44,14),(13,37),(26,43)],[(38,25,37,26,43,13),(26,37,23,13,14,48),(38,25,43,13,14,48),(26,37,23,13,43,48),(38,25,43,13,23,48)],[(1,0x2000a000000000002000a000),(2,0xc04c000000000000c04c000000),(4,0xf0c02000a0000000f0c02000a000),(8,0x3000ec00a00000003000ec00a000),(16,0xf3f00004c0000000f3f00004c000000),(32,0x13ff50c00000000013ff50c000000000)])
theorem b16_W : TabsP false b16_R b16_T b16_t := ⟨cutsGood b16_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b16_d : List Nat := [0,1,2,3,4,5,6,217,186,7,218,187,238]
def b16_P : List Nat := [13,219,188,189,190,17,18,19,8,9,10,11,220,12,221,14,15,16]
noncomputable def b16_D8 : List StD := ([
([w0,w1,w2,w3,w4,w1R],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b16_P b16_d 900 p.2 b16_d)
noncomputable def b16_D7 : List StD := ([
([w0,wp,w1,w2,w3,w4,w1R],0x1000000002000000001900000),
([w0,w1,w2,w3,wq,w4,w1R],0x10000000001b00000001a00000),
([w0,wt,w1,w2,w3,w4,w1R],0x1000000000001d000001c00000),
([w0,w1,w2,w3,w4,wu,w1R],0x1000000000000002001e00000),
([w0,w55,w1,w2,w3,w4,w1R],0x100000003000001f000000000),
([w0,w1,w2,w3,w4,w1R,w1U],0x100002000000003000000000),
([w0,w1,w2,wF,w3,w4,w1R],0x100000000010000000000010),
([w0,w1,w2,w3,w4,wG,w1R],0x100000000280000000000000),
([w0,w1,w2,w5f,w3,w4,w1R],0x10040000000000000000000),
([w0,w1,w2,w3,w4,w1R,w5g],0x1000004000002900000000000),
([w0,w1,w2,w3,w5h,w4,w1R],0x1050000001000000000000010),
([w0,w1,w2,w3,w4,w1R,w2i],0x10005000000000000000002a0)] : List (List Nat × Nat)).map fun p => (p.1, rdS b16_P b16_d 900 p.2 b16_d)
noncomputable def b16_D6 : List StD := ([
([w0,w1,w2,w3,w4,w1R,w5i],0x10000000000000000060000),
([w0,w1,w5j,w3,w4,w1R],0x10000000000070000),
([w0,w1,w2,w3,w4,w5k,w1R],0x100000000000000001800000),
([w0,w1,w2,w59,w4,w1R],0x1000000000000000),
([w0,w1,w2,w3,w5l,w1R],0x1000000000000000),
([w0,w2,w3,w5m,w4,w1R],0x1000000000000000),
([w0,w5n,w2,w3,w4,w1R],0x1000000000000000),
([w0,w1,w5o,w3,w4,w1R],0x1000000000000000),
([w0,w1,w2,w3,w5p,w1R],0x10000001000000000),
([w0,w2,w3,w4,w5q,w1R],0x1000000000000000),
([w0,w1,w2,w4,w5r,w1R],0x1000000000000000),
([w0,w3n,w2,w3,w4,w1R],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b16_P b16_d 900 p.2 b16_d)
def b16_D5 : List StD := []
theorem b16_I5 : LevelN false b16_T 5 b16_D5 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b16_C6x0 : levelOK false b16_T b16_t 5 (b16_D5.map Prod.fst) ((b16_D6.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_I6 : LevelN false b16_T 6 b16_D6 := levelStep b16_B b16_W b16_I5 (chunks 16 b16_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b16_C6x0
  ))
set_option maxRecDepth 100000 in
theorem b16_C7x0 : levelOK false b16_T b16_t 6 (b16_D6.map Prod.fst) ((b16_D7.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_I7 : LevelN false b16_T 7 b16_D7 := levelStep b16_B b16_W b16_I6 (chunks 16 b16_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b16_C7x0
  ))
set_option maxRecDepth 100000 in
theorem b16_C8x0 : levelOK false b16_T b16_t 7 (b16_D7.map Prod.fst) ((b16_D8.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_I8 : LevelN false b16_T 8 b16_D8 := levelStep b16_B b16_W b16_I7 (chunks 16 b16_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b16_C8x0
  ))
theorem b16_L : LowN false b16_R b16_T 9 := lowSearch b16_B b16_I8 (by decide +kernel)
def b17_T : Nat := 0xffecff00e0e00000ffecff00e0e00000
def b17_R : List Nat := [0, 1, 2, 3, 4, 5]
def b17_E : List (Nat × Nat × Nat) := [(0,20,21),(1,20,22),(2,17,21),(3,32,40),(4,5,21),(5,8,40)]
theorem b17_B : baseOK b17_T b17_R b17_E = true := by decide +kernel
theorem b17_S0 : SliceN true b17_R b17_T (0xaaaaaaaaaaaaaaaa,5,[1, 2, 3, 5, 4]) := mkSlice (w:=1) b17_B b8_B b8_L (by decide +kernel)
theorem b17_S1 : SliceN true b17_R b17_T (0x4444444444444444,4,[2, 3, 5, 4]) := mkSlice (w:=2) b17_B b3_B b3_L (by decide +kernel)
theorem b17_S2 : SliceN true b17_R b17_T (0xff00ff00ff00ff,5,[0, 5, 1, 2, 4]) := mkSlice (w:=0) b17_B b11_B b11_L (by decide +kernel)
theorem b17_S3 : SliceN true b17_R b17_T (0xffff0000ffff0000,5,[0, 3, 1, 5, 2]) := mkSlice (w:=16) b17_B b5_B b5_L (by decide +kernel)
def b17_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,5,[1, 2, 3, 5, 4]),(0x4444444444444444,4,[2, 3, 5, 4]),(0xff00ff00ff00ff,5,[0, 5, 1, 2, 4]),(0xffff0000ffff0000,5,[0, 3, 1, 5, 2])]
theorem b17_Y : ∀ s ∈ b17_Z, SliceN true b17_R b17_T s := by
  unfold b17_Z
  simp only [List.forall_mem_cons]
  exact ⟨b17_S0,b17_S1,b17_S2,b17_S3,by simp⟩
def b17_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(3,[]),(2,[])]
def b17_t : Tabs := (b17_C.map (mkCut true b17_Z),[],[],[(1,0x200000202000000020000020200000),(2,0x4c000040400000004c000040400000),(4,0x200000e0e0000000200000e0e00000),(8,0x1300ff00000000001300ff0000000000),(16,0xec0000e0e0000000ec0000e0e00000),(32,0x1f0cff00000000001f0cff0000000000)])
theorem b17_W : TabsP true b17_R b17_T b17_t := ⟨cutsGood b17_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b17_d : List Nat := []
def b17_P : List Nat := [0,1,2,3,238]
noncomputable def b17_D6 : List StD := ([
([w0,w1,w2,w3,w4,w1R],0x10045000300013000021001201)] : List (List Nat × Nat)).map fun p => (p.1, rdS b17_P b17_d 900 p.2 b17_d)
noncomputable def b17_D5 : List StD := ([
([w5s,w0,w1,w2,w4,w1R],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b17_P b17_d 900 p.2 b17_d)
def b17_D4 : List StD := []
theorem b17_I4 : LevelN true b17_T 4 b17_D4 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b17_C5x0 : levelOK true b17_T b17_t 4 (b17_D4.map Prod.fst) ((b17_D5.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b17_I5 : LevelN true b17_T 5 b17_D5 := levelStep b17_B b17_W b17_I4 (chunks 16 b17_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b17_C5x0
  ))
set_option maxRecDepth 100000 in
theorem b17_C6x0 : levelOK true b17_T b17_t 5 (b17_D5.map Prod.fst) ((b17_D6.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b17_I6 : LevelN true b17_T 6 b17_D6 := levelStep b17_B b17_W b17_I5 (chunks 16 b17_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b17_C6x0
  ))
theorem b17_L : LowN true b17_R b17_T 7 := lowSearch b17_B b17_I6 (by decide +kernel)
def b18_T : Nat := 0xffa8c000ffa8c000ffa8c000ffa8c000
def b18_R : List Nat := [0, 1, 2, 3, 4]
def b18_E : List (Nat × Nat × Nat) := [(0,18,19),(1,12,14),(2,10,14),(3,6,14),(4,3,19)]
theorem b18_B : baseOK b18_T b18_R b18_E = true := by decide +kernel
theorem b18_S0 : SliceN true b18_R b18_T (0xaaaaaaaa,5,[1, 2, 3, 4]) := mkSlice (w:=1) b18_B b9_B b9_L (by decide +kernel)
theorem b18_S1 : SliceN true b18_R b18_T (0xcccccccc,4,[0, 2, 3, 4]) := mkSlice (w:=2) b18_B b3_B b3_L (by decide +kernel)
theorem b18_S2 : SliceN true b18_R b18_T (0xf0f0f0f0,4,[0, 1, 3, 4]) := mkSlice (w:=4) b18_B b3_B b3_L (by decide +kernel)
def b18_Z : List SliceD := [(0xaaaaaaaa,5,[1, 2, 3, 4]),(0xcccccccc,4,[0, 2, 3, 4]),(0xf0f0f0f0,4,[0, 1, 3, 4])]
theorem b18_Y : ∀ s ∈ b18_Z, SliceN true b18_R b18_T s := by
  unfold b18_Z
  simp only [List.forall_mem_cons]
  exact ⟨b18_S0,b18_S1,b18_S2,by simp⟩
def b18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def b18_t : Tabs := (b18_C.map (mkCut true b18_Z),[(14,22),(19,11)],[],[(1,0xa8000000a8000000a8000000a80000),(2,0x8c0000008c0000008c0000008c000),(4,0x20c0000020c0000020c0000020c000),(8,0x5700c0005700c0005700c0005700c000),(16,0x3fa800003fa800003fa800003fa80000)])
theorem b18_W : TabsP true b18_R b18_T b18_t := ⟨cutsGood b18_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b18_d : List Nat := [0,1,2,186,187,238]
def b18_P : List Nat := []
noncomputable def b18_D6 : List StD := ([
([w0,w1,w2,w3,w4],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b18_P b18_d 900 p.2 b18_d)
noncomputable def b18_D5 : List StD := ([
([wf,w1,w2,w3,w4],0x10000000000),
([wh,w1,w2,w3,w4],0x10000000000),
([w0,wl,w1,w2,w3,w4],0x1000000000000000),
([w0,wp,w1,w2,w3,w4],0x1000000000000000),
([wr,w0,w1,w2,w3,w4],0x1000000000000000),
([w0,wt,w1,w2,w3,w4],0x1000000000000000),
([wv,w0,w1,w2,w3,w4],0x1000000000000000),
([w0,w1,wx,w2,w3,w4],0x1000000000000000),
([wz,w0,w1,w2,w3,w4],0x1000000000000000),
([w0,w1,wB,w2,w3,w4],0x1000000000000000),
([wD,w0,w1,w2,w3,w4],0x1000000000000000),
([w0,w1,w2,wF,w3,w4],0x1000000000000000),
([w0,w1,w2,w3,w4,wG],0x1000000000000000),
([wH,w0,w1,w2,w3,w4],0x1000000000000000),
([wI,w0,w1,w2,w3,w4],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b18_P b18_d 900 p.2 b18_d)
noncomputable def b18_D4 : List StD := ([
([w5t,w1,w2,w3,w4],0x10000000000),
([w1,w2,w3,w5u,w4],0x10000000000),
([w1,w2,w3,wV,w4],0x10000000000),
([wh,w1,w2,wF,w3],0x10000000000),
([wH,wh,w1,w2,w3],0x10000000000),
([w5v,w1,w2,w3,w4],0x10000000000),
([w0,w1,w1a,w3,w4],0x10000000000),
([w1i,w0,w1,w3,w4],0x10000000000),
([w5w,w1,w2,w3,w4],0x10000000000),
([w1o,w1,w2,w3,w4],0x10000000000),
([w0,w5x,w2,w3,w4],0x10000000000),
([w3b,w0,w2,w3,w4],0x10000000000),
([w1w,w1,w2,w3,w4],0x10000000000),
([w1E,w1,w2,w3,w4],0x10000000000),
([w5y,w0,w2,w3,w4],0x10000000000),
([w5z,w0,w1,w3,w4],0x10000000000),
([w1F,w1,w2,w3,w4],0x10000000000),
([w0,w1H,w2,w3,w4],0x10000000000),
([w0,w1,w1J,w3,w4],0x10000000000),
([w5A,w1,w2,w3,w4],0x10000000000),
([wH,wI,w0,w1,w2],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b18_P b18_d 900 p.2 b18_d)
def b18_D3 : List StD := []
theorem b18_I3 : LevelN true b18_T 3 b18_D3 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b18_C4x0 : levelOK true b18_T b18_t 3 (b18_D3.map Prod.fst) ((b18_D4.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b18_C4x1 : levelOK true b18_T b18_t 3 (b18_D3.map Prod.fst) ((b18_D4.drop (1*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b18_I4 : LevelN true b18_T 4 b18_D4 := levelStep b18_B b18_W b18_I3 (chunks 16 b18_D4 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b18_C4x0
  · exact b18_C4x1
  ))
set_option maxRecDepth 100000 in
theorem b18_C5x0 : levelOK true b18_T b18_t 4 (b18_D4.map Prod.fst) ((b18_D5.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b18_I5 : LevelN true b18_T 5 b18_D5 := levelStep b18_B b18_W b18_I4 (chunks 16 b18_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b18_C5x0
  ))
set_option maxRecDepth 100000 in
theorem b18_C6x0 : levelOK true b18_T b18_t 5 (b18_D5.map Prod.fst) ((b18_D6.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b18_I6 : LevelN true b18_T 6 b18_D6 := levelStep b18_B b18_W b18_I5 (chunks 16 b18_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b18_C6x0
  ))
theorem b18_L : LowN true b18_R b18_T 7 := lowSearch b18_B b18_I6 (by decide +kernel)
def b19_T : Nat := 0xffffffffffffc888ffe0ff00e0e0c000
def b19_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b19_E : List (Nat × Nat × Nat) := [(0,20,21),(1,12,14),(2,10,14),(3,6,14),(4,5,21),(5,8,40),(6,3,67)]
theorem b19_B : baseOK b19_T b19_R b19_E = true := by decide +kernel
theorem b19_S0 : SliceN false b19_R b19_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7,[1, 2, 3, 5, 4, 6]) := mkSlice (w:=1) b19_B b13_B (lower_down b13_L) (by decide +kernel)
theorem b19_S1 : SliceN false b19_R b19_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,9,[0, 1, 6, 5, 3, 4]) := mkSlice (w:=4) b19_B b14_B b14_L (by decide +kernel)
theorem b19_S2 : SliceN false b19_R b19_T (0xff00ff00ff00ff00ff00ff00ff00ff00,8,[0, 1, 4, 6, 2, 5]) := mkSlice (w:=8) b19_B b1_B (lower_down b1_L) (by decide +kernel)
theorem b19_S3 : SliceN false b19_R b19_T (0xffff0000ffff0000ffff0000ffff,7,[0, 2, 1, 3, 6, 5]) := mkSlice (w:=0) b19_B b2_B (lower_down b2_L) (by decide +kernel)
theorem b19_S4 : SliceN false b19_R b19_T (0xffffffff00000000ffffffff,9,[3, 0, 2, 1, 6, 4]) := mkSlice (w:=0) b19_B b16_B b16_L (by decide +kernel)
theorem b19_S5 : SliceN false b19_R b19_T (0xffffffffffffffff,7,[0, 1, 4, 5, 2, 3]) := mkSlice (w:=0) b19_B b17_B (lower_down b17_L) (by decide +kernel)
theorem b19_S6 : SliceN false b19_R b19_T (0x1010101010101010101010101010101,4,[3, 4, 6, 5]) := mkSlice (w:=0) b19_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b19_S7 : SliceN false b19_R b19_T (0x44444444444444444444444444444444,7,[2, 5, 6, 4, 3]) := mkSlice (w:=2) b19_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b19_S8 : SliceN false b19_R b19_T (0x22222222222222222222222222222222,5,[2, 3, 6, 5, 4]) := mkSlice (w:=1) b19_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b19_S9 : SliceN false b19_R b19_T (0x50505050505050505050505050505050,7,[1, 5, 6, 4, 3]) := mkSlice (w:=4) b19_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b19_S10 : SliceN false b19_R b19_T (0x550055005500550055005500550055,5,[1, 2, 5, 4, 6]) := mkSlice (w:=0) b19_B b6_B (lower_down b6_L) (by decide +kernel)
theorem b19_S11 : SliceN false b19_R b19_T (0x5555000055550000555500005555,5,[1, 2, 6, 3, 5]) := mkSlice (w:=0) b19_B b6_B (lower_down b6_L) (by decide +kernel)
theorem b19_S12 : SliceN false b19_R b19_T (0xaaaa0000aaaa0000aaaa0000aaaa,5,[2, 1, 3, 5, 6]) := mkSlice (w:=1) b19_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b19_S13 : SliceN false b19_R b19_T (0xaaaaaaaa00000000aaaaaaaa,5,[3, 1, 2, 4, 6]) := mkSlice (w:=1) b19_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b19_S14 : SliceN false b19_R b19_T (0xaaaaaaaaaaaaaaaa,5,[1, 4, 5, 3, 2]) := mkSlice (w:=1) b19_B b8_B (lower_down b8_L) (by decide +kernel)
theorem b19_S15 : SliceN false b19_R b19_T (0x30303030303030303030303030303030,5,[0, 3, 6, 5, 4]) := mkSlice (w:=4) b19_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b19_S16 : SliceN false b19_R b19_T (0x330033003300330033003300330033,5,[0, 2, 5, 4, 6]) := mkSlice (w:=0) b19_B b6_B (lower_down b6_L) (by decide +kernel)
theorem b19_S17 : SliceN false b19_R b19_T (0x4444444444444444,4,[4, 5, 3, 2]) := mkSlice (w:=2) b19_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b19_S18 : SliceN false b19_R b19_T (0xf000f000f000f000f000f000f000f0,7,[0, 1, 5, 6, 4]) := mkSlice (w:=4) b19_B b10_B (lower_down b10_L) (by decide +kernel)
theorem b19_S19 : SliceN false b19_R b19_T (0xf0f00000f0f00000f0f00000f0f0,5,[0, 1, 6, 5, 3]) := mkSlice (w:=4) b19_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b19_S20 : SliceN false b19_R b19_T (0xf0f0f0f000000000f0f0f0f0,7,[0, 6, 3, 1, 4]) := mkSlice (w:=4) b19_B b10_B (lower_down b10_L) (by decide +kernel)
theorem b19_S21 : SliceN false b19_R b19_T (0xff00ff0000000000ff00ff,7,[2, 0, 1, 6, 4]) := mkSlice (w:=0) b19_B b18_B (lower_down b18_L) (by decide +kernel)
theorem b19_S22 : SliceN false b19_R b19_T (0xff00ff0000000000ff00ff00,7,[0, 1, 4, 6, 2]) := mkSlice (w:=8) b19_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b19_S23 : SliceN false b19_R b19_T (0xffffffff,5,[0, 3, 1, 4, 2]) := mkSlice (w:=0) b19_B b11_B (lower_down b11_L) (by decide +kernel)
def b19_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7,[1, 2, 3, 5, 4, 6]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,9,[0, 1, 6, 5, 3, 4]),(0xff00ff00ff00ff00ff00ff00ff00ff00,8,[0, 1, 4, 6, 2, 5]),(0xffff0000ffff0000ffff0000ffff,7,[0, 2, 1, 3, 6, 5]),(0xffffffff00000000ffffffff,9,[3, 0, 2, 1, 6, 4]),(0xffffffffffffffff,7,[0, 1, 4, 5, 2, 3]),(0x1010101010101010101010101010101,4,[3, 4, 6, 5]),(0x44444444444444444444444444444444,7,[2, 5, 6, 4, 3]),(0x22222222222222222222222222222222,5,[2, 3, 6, 5, 4]),(0x50505050505050505050505050505050,7,[1, 5, 6, 4, 3]),(0x550055005500550055005500550055,5,[1, 2, 5, 4, 6]),(0x5555000055550000555500005555,5,[1, 2, 6, 3, 5]),(0xaaaa0000aaaa0000aaaa0000aaaa,5,[2, 1, 3, 5, 6]),(0xaaaaaaaa00000000aaaaaaaa,5,[3, 1, 2, 4, 6]),(0xaaaaaaaaaaaaaaaa,5,[1, 4, 5, 3, 2]),(0x30303030303030303030303030303030,5,[0, 3, 6, 5, 4]),(0x330033003300330033003300330033,5,[0, 2, 5, 4, 6]),(0x4444444444444444,4,[4, 5, 3, 2]),(0xf000f000f000f000f000f000f000f0,7,[0, 1, 5, 6, 4]),(0xf0f00000f0f00000f0f00000f0f0,5,[0, 1, 6, 5, 3]),(0xf0f0f0f000000000f0f0f0f0,7,[0, 6, 3, 1, 4]),(0xff00ff0000000000ff00ff,7,[2, 0, 1, 6, 4]),(0xff00ff0000000000ff00ff00,7,[0, 1, 4, 6, 2]),(0xffffffff,5,[0, 3, 1, 4, 2])]
theorem b19_Y : ∀ s ∈ b19_Z, SliceN false b19_R b19_T s := by
  unfold b19_Z
  simp only [List.forall_mem_cons]
  exact ⟨b19_S0,b19_S1,b19_S2,b19_S3,b19_S4,b19_S5,b19_S6,b19_S7,b19_S8,b19_S9,b19_S10,b19_S11,b19_S12,b19_S13,b19_S14,b19_S15,b19_S16,b19_S17,b19_S18,b19_S19,b19_S20,b19_S21,b19_S22,b19_S23,by simp⟩
def b19_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(7,[]),(3,[]),(0,[]),(5,[]),(18,[]),(17,[]),(9,[]),(12,[]),(2,[]),(1,[]),(4,[]),(4,[(0,1,3)]),(4,[(1,1,3)]),(20,[]),(21,[]),(22,[]),(4,[(0,1,5)]),(4,[(1,1,5)]),(4,[(0,1,4)]),(4,[(1,1,4)]),(1,[(0,1,5)]),(4,[(0,3,5)]),(1,[(1,1,5)]),(4,[(1,3,5)]),(1,[(0,1,2)]),(4,[(0,3,4)]),(1,[(1,1,2)]),(4,[(1,3,4)]),(1,[(0,2,5)]),(4,[(0,4,5)]),(1,[(1,2,5)]),(4,[(1,4,5)]),(4,[(0,1,3),(1,5,6)]),(22,[(0,0,1)]),(21,[(0,1,2)]),(4,[(0,1,3),(1,4,6)]),(4,[(0,1,3),(1,1,4)]),(7,[(1,3,4)]),(7,[(1,1,4)]),(7,[(1,2,4)]),(9,[(1,2,4)]),(7,[(1,1,3)]),(2,[(1,2,3)]),(7,[(1,2,3)]),(7,[(1,1,2)]),(13,[]),(21,[(1,1,2)]),(14,[]),(22,[(1,0,1)]),(4,[(1,1,3),(0,2,6)]),(19,[]),(4,[(1,1,3),(0,5,6)]),(23,[]),(7,[(0,3,4)]),(18,[(1,3,4)]),(18,[(1,0,4)]),(22,[(0,0,4)]),(18,[(1,0,2)]),(18,[(1,0,3)]),(8,[]),(22,[(0,1,4)]),(15,[]),(22,[(0,1,2)]),(22,[(0,1,3)]),(22,[(0,2,4)]),(22,[(0,3,4)]),(22,[(0,2,3)]),(22,[(1,2,3)]),(4,[(0,1,5),(1,3,6)]),(22,[(0,0,2)]),(21,[(0,1,4)]),(4,[(0,1,5),(1,4,6)]),(4,[(0,1,5),(1,1,5)]),(21,[(1,1,4)]),(11,[]),(16,[]),(22,[(1,0,2)]),(21,[(1,1,3)]),(22,[(1,0,3)]),(21,[(0,0,4)]),(21,[(0,1,3)]),(22,[(0,0,3)]),(4,[(0,1,4),(1,5,6)]),(4,[(1,1,4),(0,5,6)]),(18,[(1,1,4)]),(9,[(1,0,1)]),(7,[(1,0,1)]),(18,[(1,1,2)]),(9,[(1,0,2)]),(7,[(1,0,2)]),(18,[(1,1,3)]),(20,[(1,1,3)]),(21,[(0,0,2)]),(21,[(0,2,4)]),(21,[(0,2,3)]),(21,[(0,3,4)]),(21,[(1,3,4)]),(9,[(0,0,3)]),(1,[(0,1,5),(1,0,6)]),(4,[(0,3,5),(1,1,6)]),(1,[(0,1,5),(1,3,6)]),(1,[(0,1,5),(1,2,6)]),(4,[(0,3,5),(1,4,6)]),(20,[(0,3,4)]),(4,[(1,3,5),(0,1,6)]),(4,[(1,3,5),(0,2,6)]),(22,[(1,1,2)]),(18,[(0,1,3)]),(4,[(0,3,4),(1,5,6)]),(21,[(1,2,3)]),(22,[(1,1,3)]),(1,[(1,1,2),(1,2,5)]),(9,[(1,3,4)]),(18,[(0,3,4)]),(18,[(1,2,3)]),(4,[(0,4,5),(1,1,6)]),(1,[(0,2,5),(1,0,6)]),(1,[(0,2,5),(1,1,6)]),(4,[(0,4,5),(1,3,6)]),(1,[(0,2,5),(1,4,6)]),(1,[(0,2,5),(1,3,6)]),(4,[(1,4,5),(0,1,6)]),(4,[(1,4,5),(0,3,6)]),(22,[(0,0,1),(1,2,5)]),(21,[(1,1,2),(0,0,5)]),(22,[(1,0,1),(0,4,5)]),(7,[(1,0,4)]),(7,[(1,0,3)]),(22,[(0,0,4),(1,3,5)]),(4,[(0,1,5),(1,3,6),(1,1,5)]),(22,[(0,0,2),(1,1,5)]),(21,[(0,1,4),(1,2,5)]),(21,[(1,1,4),(0,2,5)]),(2,[(1,0,2),(0,3,6)]),(22,[(1,0,2),(0,3,5)]),(4,[(1,1,5),(0,4,6)]),(21,[(1,1,4),(0,3,5)]),(22,[(1,0,3),(0,2,5)]),(22,[(1,2,3),(0,0,5)]),(2,[(0,1,4),(1,2,6)]),(22,[(0,1,4),(1,3,5)]),(21,[(0,2,4),(1,1,5)]),(21,[(0,3,4),(1,1,5)]),(21,[(1,3,4),(0,2,5)]),(2,[(0,1,2),(1,0,6)]),(20,[(0,3,4),(1,0,5)]),(22,[(0,1,2),(1,0,5)]),(20,[(0,3,4),(1,1,5)]),(18,[(0,1,4)]),(22,[(1,1,2),(0,0,5)]),(10,[]),(22,[(1,1,2),(0,4,5)]),(2,[(1,1,2),(0,3,6)]),(22,[(1,1,2),(0,3,5)]),(4,[(1,3,5),(0,4,6)]),(18,[(1,2,4)]),(7,[(0,0,3),(1,2,5)]),(4,[(1,3,4),(0,5,6)]),(2,[(1,2,4)]),(21,[(0,0,4),(1,3,5)]),(21,[(0,0,4),(0,3,4)]),(18,[(0,3,4),(1,1,5)]),(21,[(1,3,4),(0,0,5)]),(20,[(1,1,4)]),(20,[(0,1,4)]),(18,[(0,3,4),(1,2,5)]),(2,[(1,3,4)]),(22,[(1,3,4)]),(22,[(1,0,4)]),(22,[(1,1,4)]),(22,[(0,2,3),(1,0,5)]),(22,[(0,2,3),(1,1,5)]),(22,[(1,2,4)]),(18,[(0,3,4),(1,0,5)]),(20,[(1,0,3)]),(16,[(0,0,1)]),(7,[(1,0,1),(0,4,5)]),(7,[(1,0,2),(0,3,5)]),(22,[(0,0,3),(1,4,5)]),(22,[(1,0,4),(0,1,5)]),(22,[(0,1,4),(1,0,5)]),(22,[(1,1,4),(0,0,5)]),(22,[(0,3,4),(1,0,5)]),(22,[(1,3,4),(0,0,5)]),(22,[(1,3,4),(0,1,5)])]
def b19_t : Tabs := (b19_C.map (mkCut false b19_Z),[(14,77),(14,39),(22,39),(80,27),(22,28),(14,28),(40,51),(14,70),(21,77),(67,27),(80,77),(96,39),(96,51),(22,70),(21,39),(80,70),(14,27),(80,74),(40,52),(67,39),(21,52),(80,51),(21,27),(22,52),(22,51),(96,70),(14,74),(21,51),(80,28),(40,74),(96,77)],[(14,52,28,22,39,40),(96,27,70,40,39,67),(67,28,70,21,77,14),(22,77,28,14,39,21),(14,51,27,21,39,40),(40,70,39,14,77,96),(80,39,70,21,27,67),(67,28,77,14,27,80),(21,74,28,67,27,14),(67,28,74,21,77,14),(21,74,27,14,77,80),(22,77,52,67,39,21),(96,27,77,40,39,67),(21,70,28,67,39,22),(67,28,70,21,27,80),(21,74,28,67,77,80),(96,27,70,40,39,80),(80,70,77,21,27,67),(96,28,70,40,52,80),(96,74,77,40,39,67),(67,51,27,21,39,40)],[(1,0x8880020000020200000),(2,0xc888004000004040c000),(4,0x400000e00000e0e0c000),(8,0x40001f00ff000000c000),(16,0x3777000000e0000020e00000),(32,0x3777000000001f003f0000000000),(64,0x1f00ff1f1f08880000000000000000)])
theorem b19_W : TabsP false b19_R b19_T b19_t := ⟨cutsGood b19_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b19_d : List Nat := [0,1,217,2,218,3,4,5,6,7,8,9,238]
def b19_P : List Nat := [219,222,221,14,16,15,194,186,40,11,220,44,60,200,191,225,61,189,202,42,63,67,65,231,76,48,80,45,223,64,196,43,22,193,126,188,49,55,230,100,197,31,50,66,57,111,62,70,30,32,68,139,27,228,34,90,82,79,195,107,13,10,227,77,96,131,232,208,212,224,205,88,23,125,145,171,39,26,166,129,150,172,41,53,46,38,99,201,28,141,116,21,152,85,25,199,147,87,187,92,121,18,138,91,97,190,122,29,20,124,198,114,192,17,229,102,106,94,12,51,19,24,47,56,117,95,119,115,156,52,69,209,118,120,105,81,237,86,135,215,234,174,98,75,206,78,143,154,213,204,162,168,59,110,236,151,134,161,163,89,71,210,84,211,203,142,169,58,74,207,177,179,235,180,181,182,183,184,185,33,54,136,93,112,35,159,160,164,167,170,103,216,175,113,130,37,132,137,83,101,144,155,109,157,214,158,165,73,226,233,123,176,178,127,128,133,140,146,148,149,153,173,36,72,104,108]
noncomputable def b19_D11 : List StD := ([
([w0,w1,w2,w3,w4,w1R,w2b],0x101a001a001a007e07e1a07e07e001a0007e001a0007e0)] : List (List Nat × Nat)).map fun p => (p.1, rdS b19_P b19_d 900 p.2 b19_d)
noncomputable def b19_D10 : List StD := ([
([w5,w0,w1,w2,w3,w4,w1R,w2b],0x101ef001ef001ef0000000000000000180000000),
([w0,w1,w6,w2,w3,w4,w1R,w2b],0x107d007d007d0007d00001a000000000000000018),
([w9,w0,w1,w2,w3,w4,w1R,w2b],0x104004000000000000000007e00000000),
([wd,w0,w1,w2,w3,w4,w1R,w2b],0x10600600000000000000001cb0000600000),
([w0,w1,w2,w3,we,w4,w1R,w2b],0x105005001a0000000600000600000050001cb00),
([wh,w0,w1,w2,w3,w4,w1R,w2b],0x101ea00001ea00000000000004c0000000000),
([w0,w1,w2,w3,w4,wi,w1R,w2b],0x101ce001ce001ce0001ce00001ce000001ce000000004c000),
([w0,w1,w2,w3,w4,w1R,w1S,w2b],0x1001a00001a0650601a0650001a0060001a00600001a00500),
([w5B,w0,w1,w2,w3,w4,w1R,w2b],0x10001f9001f9000000000002a00000000007e00),
([w0,w1,w2,w3,w4,w1R,w2b,w2c],0x1001dd01dd0001dd0001dd00001dd000001dd000002a00000),
([w0,wl,w1,w2,w3,w4,w1R,w2b],0x10400400007e07e07e00040007e00400000000000),
([w0,wp,w1,w2,w3,w4,w1R,w2b],0x1060060000000006001da0006000000600000),
([w0,w1,w2,w3,wq,w4,w1R,w2b],0x105005001a00000006000000001da00000000),
([w0,wt,w1,w2,w3,w4,w1R,w2b],0x1049000049001bc01bc4901bc01bc004901f00001a0001bc0000001bc00),
([w0,w1,w2,w3,w4,wu,w1R,w2b],0x101fa001a001fa0001fa00019901991fa00199019900001f000000000),
([w0,w1,w2,w3,w4,w1R,w1U,w2b],0x1001a00001a065001a06504001a040460001a0000000000),
([w0,w2e,w1,w2,w3,w4,w1R,w2b],0x100019e0019e001bf01bf19e01bf01bf018019e000001a0001bf0000001bf00),
([w0,w1,w2,w3,w4,w1R,w2b,w5C],0x1001a01b90001b90001b90006d06d1b906d06d001800000000000),
([w0,w1,wx,w2,w3,w4,w1R,w2b],0x10600600000007e006000006000000600000),
([w0,w1,wB,w2,w3,w4,w1R,w2b],0x1040000007e07e07e0001a0000040007e00000000),
([w0,w1,w2g,w2,w3,w4,w1R,w2b],0x1000400007e07e07e0001a0000040007e00000000),
([w0,w1,w2,wF,w3,w4,w1R,w2b],0x1060060001e90060000000006000000600000),
([w0,w1,w2,w3,w4,wG,w1R,w2b],0x105001a0050005001e9006000005000000500000),
([w0,w1,w2,w3,w4,w1R,w5g,w2b],0x10601a000601a0001cb000601a0000601a0000001a0000),
([w0,w1,w2,w5D,w3,w4,w1R,w2b],0x10600604a000060000000006000000600000),
([w0,w1,w2,w3,w4,w1R,w2b,w5E],0x1001a050005004a00000600000500000050000),
([w0,w1,w2,w3,w4,w1R,w2i,w2b],0x1001a00001a06506501a056040401a040460001a0065040001a0065040),
([w0,w1,w2,w3,w2k,w4,w1R,w2b],0x10077b0001a000690001dc01dc6901dc07e1dc01dc006900001dc006900001dc0),
([w0,w1,w2,w3,w4,w1R,w2b,w2l],0x1006a06a0077b06a0006a005a05a05a6a05a05a0006a0005a0006a0005a0),
([w0,w1,w2,w3,w4,w1R,w2b,w2o],0x10001a0001a06505601a065040401a040460001a0065040001a0065040)] : List (List Nat × Nat)).map fun p => (p.1, rdS b19_P b19_d 900 p.2 b19_d)
noncomputable def b19_D9 : List StD := ([
([w0,w1,w2,w3,w4,w5F,w1R,w2b],0x10001a000002ec0000000000000000000018),
([w0,w1,w2,w3,w4,w1R,w5G,w2b],0x100000006f02f901ef06f00000000000000000018),
([w0,w1,w2,w3,w4,w1R,w2b,w5H],0x1001a000000103bf0000000000000000000),
([w5,w1,w2,w3,w4,w1R,w2b,w2c],0x1000000001b038c0000000000000000000),
([w5,w0,w1,w2,wF,w3,w4,w1R,w2b],0x1000000700000000000000000000001800000000),
([w5,w0,w1,w2,w3,w4,wG,w1R,w2b],0x1006f0006f006f06f0070000000000000000001801ae06f000000),
([w5,w0,w1,w2,w3,w4,w1R,w5g,w2b],0x10000000001ef00000000000000000001819d00000000),
([w5,w0,w1,w2,w5D,w3,w4,w1R,w2b],0x100004a0000000000000000000000001800000000),
([w5,w0,w1,w2,w3,w4,w1R,w2b,w5E],0x1001ef6f06f06f00004a006f000001ab000001901ab001b0019019019018190190106f01901901900),
([w5,w0,w1,w2,w3,w4,w1R,w2i,w2b],0x10000004c0001ef06f000000000000000000182c000005000),
([w5,w0,w1,w2,w3,w2k,w4,w1R,w2b],0x1007000000000000000000000000001800000000),
([w5,w0,w1,w2,w3,w4,w1R,w2b,w2l],0x1000007006f000000000000000000000181c0000048000),
([w5,w0,w1,w2,w3,w4,w1R,w2b,w2o],0x10001ef00002f906f00000000000000000000183c000005000),
([w1,w6,w2,w3,w4,wi,w1R,w2b],0x1030003030001ad3000000000003f00000180000),
([w1,w6,w2,w3,w4,w1R,w1S,w2b],0x1007d003007d03a4d007d04d03a007d001fb001a01a000001800000),
([w0,w1,w5I,w2,w3,w4,w1R,w2b],0x105b2020005b3d0005b000201a20000000000000000),
([w0,w1,w5I,w3,w4,w1R,w2b],0x105b005b005b0005b000000000000018),
([w0,w1,wL,w2,w3,w4,w1R,w2b],0x10300018e0328a001f801f800000000000000003f0000),
([w0,w1,w5J,w2,w3,w4,w1R,w2b],0x1000001ac010000000000000000000000),
([w0,w1,w6,wx,w2,w3,w4,w1R,w2b],0x1000001fb000000201fb0000000000000000001fb000000),
([w0,w1,w6,wB,w2,w3,w4,w1R,w2b],0x100000000000203000000000000000000000000),
([w0,w1,w6,w2g,w2,w3,w4,w1R,w2b],0x100000000000030000000000000000003a000000),
([w0,w1,w6,w2,wF,w3,w4,w1R,w2b],0x100000070301fb0000000000000000000002ed000000018),
([w0,w1,w6,w2,w3,w4,wG,w1R,w2b],0x1004d04d004d004d04d007000000100000000000001ae04d00000018),
([w0,w1,w6,w2,w3,w4,w1R,w5g,w2b],0x1000004d004d007d000000019d0607d03003d0007d0000019d007d0300001819d),
([w0,w1,w6,w2,w5D,w3,w4,w1R,w2b],0x100004a00001fb00000000000000000000003a00000018),
([w0,w1,w6,w2,w3,w4,w1R,w2b,w5E],0x1007d4d04d04d00004a04d04d0000004d01904d018e01901904d00190190190001901904d00190001819),
([w0,w1,w6,w2,w3,w4,w1R,w2i,w2b],0x1003003004c004d07d04d0000002c0307d02c02c602c0007d000002c0307d030000182c),
([w0,w1,w6,w2,w3,w2k,w4,w1R,w2b],0x10070003000000000000000000000000000000018),
([w0,w1,w6,w2,w3,w4,w1R,w2b,w2l],0x1007d00070304d000000000301c01c00484e020001c000001c01c03030000181c),
([w0,w1,w6,w2,w3,w4,w1R,w2b,w2o],0x10007d000301fb04d000000003c03c07d0303c6020007d000003c03c07d030000183c),
([w0,w1,w2,w3,w4,w5K,w1R,w2b],0x10001a0000101fc00000000000000000000),
([w0,w1,w2,w3,w4,w1R,w5L,w2b],0x100000005d02d80405d000000000000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w5M],0x1001a000001b01b02b90000000000000000000),
([w9,w1,w2,w3,w4,wi,w1R,w2b],0x100000001b01fc00000000000000000000),
([w9,w1,w2,w3,w4,w1R,w1S,w2b],0x100000005d02d802d805d0000000000000000500),
([w9,w0,w1,w2,w3,w4,wG,w1R,w2b],0x1005d0005d005d0000000000000001ae05d00000005d000000),
([w9,w0,w1,w2,w3,w4,w1R,w5g,w2b],0x100000000000000000000019d0000000000000019d0),
([w9,w0,w1,w2,w3,w4,w1R,w2b,w5E],0x10045d05d05d0000005d000000000001901901905d01b019001901901b05d019101900190),
([w9,w0,w1,w2,w3,w4,w1R,w2i,w2b],0x10000004c000405d000000000002c00000040000005002c0),
([w9,w0,w1,w2,w3,w2k,w4,w1R,w2b],0x100700000000000000000000000001dc000000000),
([w9,w0,w1,w2,w3,w4,w1R,w2b,w2l],0x1000007005d000000000000001c0000005a00000048001c0),
([w9,w0,w1,w2,w3,w4,w1R,w2b,w2o],0x10004000005d00000000000003c00000040000005003c0),
([w0,w1,w2,w3,w4,wR,w1R,w2b],0x1000600600000000000000000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w5N],0x1006060000000000000000000000000),
([wd,w0,w1,w2,w3,w2k,w4,w1R,w2b],0x10070000000000000000000000001cb0000000000),
([wd,w0,w1,w2,w3,w4,w1R,w2b,w2l],0x10000070000000000000000000001cb480000000001c0),
([w0,wl,w1,w2,w3,we,w4,w1R,w2b],0x10000202900290000000001d0000002802900000001d000000),
([w0,w5O,w1,w2,w3,w4,w1R,w2b],0x105030500005f05000000000500000000000),
([w0,wt,w1,w2,w3,we,w4,w1R,w2b],0x100003049002d000000000000000302d0000000000000),
([w0,w2e,w1,w2,w3,we,w4,w1R,w2b],0x100001d019e003a000000000000001d003e001d01d00001d000000),
([w0,w1,wT,w2,w3,w4,w1R,w2b],0x1000000000000500000000000500000),
([w0,w1,wB,w2,w3,we,w4,w1R,w2b],0x10002f004002f0000000003a902f0000000000000000000),
([w0,w1,w2g,w2,w3,we,w4,w1R,w2b],0x1000004003a00000000005c00000000000003a000000),
([w0,w1,w2,w3,w5P,w4,w1R,w2b],0x1000005000000000000000000500000),
([w0,w1,w2,w3,w5Q,w4,w1R,w2b],0x10000050000000000000300020000000),
([w0,w1,w2,w3,we,w2k,w4,w1R,w2b],0x10070002e000690003a000000000000000000000001cb00),
([w0,w1,w2,w3,we,w4,w1R,w2b,w2l],0x1001ad000706b004806a000480000000000000030003006b0001cb4800),
([w0,w5R,w2,w3,w4,w1R,w2b],0x1028b000028b0000000000000000),
([w0,w1,w2,w3,w4,w1R,w5S,w2b],0x1000001a006802c901ea068000000000000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w5T],0x1001a000001b01b03c807f000000000000000000),
([wh,w1,w2,w3,w4,wi,w1R,w2b],0x100003f04c0018e03a8003f000000000000000000),
([wh,w1,w2,w3,w4,w1R,w1S,w2b],0x100000006802c901ea0680000000000000000500),
([wh,w0,w1,w2,w3,w4,wG,w1R,w2b],0x10068000680068068000000000000001ae068003f00007f068000000),
([wh,w0,w1,w2,w3,w4,w1R,w5g,w2b],0x10000000001ea00000000000000004c000000000019d0),
([wh,w0,w1,w2,w5D,w3,w4,w1R,w2b],0x100004a000000000000000000004c000000000000),
([wh,w0,w1,w2,w3,w4,w1R,w2b,w5E],0x1001ea6806806800004a0068000001ab0000019001901906804c18e019001901901b06800190190190),
([wh,w0,w1,w2,w3,w4,w1R,w2i,w2b],0x10000000001ea0680000000000000004c000000005002c0),
([wh,w0,w1,w2,w3,w4,w1R,w2b,w2l],0x10000000680000000000000000003f0000000048001c0),
([wh,w0,w1,w2,w3,w4,w1R,w2b,w2o],0x10001ea00002c9068000000000000000004c000000005003c0),
([w1,w2,w3,w4,wi,w1R,w2b,w2c],0x10000059004c000001b01ad000000000000000),
([w0,wl,w1,w2,w3,w4,wi,w1R,w2b],0x100201d0000000000000000000206e0000000000000),
([w0,wp,w1,w2,w3,w4,wi,w1R,w2b],0x1006e01d00006e01fc000000000000001b02d90000000000000),
([w0,wt,w1,w2,w3,w4,wi,w1R,w2b],0x1002a800000000000000000000300000000000000),
([w0,wX,w1,w2,w3,w4,wi,w1R,w2b],0x1002a80000000000000000000000000000000000),
([w0,wX,w1,w2,w3,w4,w1R,w2b],0x103030307f0339005f05f0000000001a30000000000180),
([w0,w2e,w1,w2,w3,w4,wi,w1R,w2b],0x1000000000000000000000000000000000000),
([w0,w1,wx,w2,w3,w4,wi,w1R,w2b],0x1001b02d900001b01fc000000001b00000000000000000000),
([w0,w1,wB,w2,w3,w4,wi,w1R,w2b],0x1000000000000000000000000000000000000),
([w0,w1,w5U,w2,w3,w4,wi,w1R,w2b],0x1000000000000000000000000000000000000),
([w0,w1,w5U,w2,w3,w4,w1R,w2b],0x10000101fc00000001a0000000000000000),
([w0,w1,w2g,w2,w3,w4,wi,w1R,w2b],0x1000000000000000000000000000000000000),
([w0,w1,w2,wF,w3,w4,wi,w1R,w2b],0x10000000000700000000000000000000000000),
([w0,w1,w2,w3,w4,wi,wG,w1R,w2b],0x100188000188000188000188018800070000000000000000003f000),
([w0,w1,w2,w5V,w3,w4,wi,w1R,w2b],0x1000000000000000000000000000000004c0000),
([w0,w1,w2,w3,w4,wi,w1R,w5g,w2b],0x1000006000000001ce0000000000003000000004c0003),
([w0,w1,w2,w5D,w3,w4,wi,w1R,w2b],0x100000004a00000000000000000000000004c0000),
([w0,w1,w2,w3,w4,wi,w1R,w2b,w5E],0x1001ce1880188018801b01880188000004a00018800001001b00007f006e0001b0004c18e03a01b0),
([w0,w1,w2,w3,w4,wi,w1R,w2i,w2b],0x10000001a0004c00001ce0018800000000003000000004c0003),
([w0,w1,w2,w3,w2k,w4,wi,w1R,w2b],0x10000700000000000000000000000000000000),
([w0,w1,w2,w3,w4,wi,w1R,w2b,w2l],0x1000001df0007000188000000000000003000000003f0003),
([w0,w1,w2,w3,w4,w1R,w2q,w2b],0x10000000188001ce0188000002d902c001ce002c1d01d0000000),
([w0,w1,w2,w3,w4,w2s,wi,w1R,w2b],0x1000000000001b00000000000002a80000000004c000),
([w0,w1,w2,w3,w4,w2s,w1R,w2b],0x100001df00001ac00000001b00002a806e02059000000),
([w0,w1,w2,w3,w4,w1R,w2b,w2t],0x1001a000000101ad0000000000000000000),
([w0,w1,w2,w3,w4,wi,w1R,w2b,w2o],0x10001ce000000001fc018800000000000003000000004c0003),
([w1,w2,w3,w4,w1R,w1S,w2b,w2c],0x1001a02a01a000000007a001dd07a0000002aa0000001d01d),
([w0,wl,w1,w2,w3,w4,w1R,w1S,w2b],0x1000001d0001d00001d001eb000000007f001d4001d50001d00001d0001d),
([w0,wt,w1,w2,w3,w4,w1R,w1S,w2b],0x1030000000000000000000003000050000000000),
([w0,w5W,w1,w2,w3,w4,w1R,w1S,w2b],0x10000000000000000000000000050000000000),
([w0,w5W,w1,w2,w3,w4,w1R,w2b],0x100006f01ef00000000000000000000001801ef),
([w0,w2e,w1,w2,w3,w4,w1R,w1S,w2b],0x10000000039000000000000000000500000001d000),
([w0,w1,wB,w2,w3,w4,w1R,w1S,w2b],0x10000000000000003b00000500000001eb000000000),
([w0,w1,w5X,w2,w3,w4,w1R,w1S,w2b],0x10000000000000000000000000001d000000000),
([w0,w1,w5X,w2,w3,w4,w1R,w2b],0x100005d02d800000000000000000000000),
([w0,w1,w2g,w2,w3,w4,w1R,w1S,w2b],0x100000000000000000000500000000000003a0003a),
([w0,w1,w2,w3,w1Y,w4,w1R,w1S,w2b],0x1000000000000000500000000000000001ea00000),
([w0,w1,w2,w3,w1Y,w4,w1R,w2b],0x10004c00006801ea00000000000000000000),
([w0,w1,w2,w3,w2k,w4,w1R,w1S,w2b],0x10000700000000000500000000000000006900000),
([w0,w1,w2,w3,w4,w1R,w1S,w2b,w2l],0x10000000070005004e0000000001d001c000000006a006b003),
([w0,w1,w2,w3,w4,w1R,w2A,w1S,w2b],0x10000000000002980500000000000000000001f90000),
([w0,w1,w2,w3,w4,w1R,w2A,w2b],0x1001f900000001f907900000298000030298002a01a00000),
([w0,w1,w2,w3,w4,w1R,w2b,w2B],0x1000000007a01dd0000000000000000000),
([w0,w1,w2,w5Y,w4,w1R,w2b],0x105005000000000000000000),
([w0,w1,w2,w3,w4,w5Z,w1R,w2b],0x10001a000018e038f00000000000000000000),
([w0,w1,w2,w3,w4,w1R,w60,w2b],0x101a00000079029801f9079000000000000000000),
([w5B,w1,w2,w3,w4,w1R,w2b,w2c],0x100059002a0002a01ac07f000000000000000000),
([w5B,w0,w1,w2,wF,w3,w4,w1R,w2b],0x1000000700000000000000002a0000002ed00000000),
([w5B,w0,w1,w2,w3,w4,wG,w1R,w2b],0x10079000790079079007000790000000002a7f001ae01ae001ae01ae007901ae001ae01ae01ae0),
([w5B,w0,w1,w2,w3,w4,w1R,w5g,w2b],0x10000000001f900000000000002a00000019d000000019d0),
([w5B,w0,w1,w2,w3,w4,w1R,w2b,w5E],0x1001f97907907900000079000001ab00000190002a001901901901900079018e000190),
([w5B,w0,w1,w2,w3,w4,w1R,w2i,w2b],0x10000004c0029801f90790000000000002a0000002c0000050402c0),
([w5B,w0,w1,w2,w3,w4,w1R,w2b,w2l],0x100000007900000000000000002a000001c000004805a01c0),
([w5B,w0,w1,w2,w3,w4,w1R,w2b,w2o],0x1000000029807900000000000000059000003c0000050403c0),
([w0,wl,w1,w2,w3,w4,w1R,w2b,w2c],0x1004000000000000000000000203d00000001d00000),
([w0,wp,w1,w2,w3,w4,w1R,w2b,w2c],0x10060000007f02b9000000000000001b02aa00000001d00000),
([w0,wt,w1,w2,w3,w4,w1R,w2b,w2c],0x1004900000000000000000000030000000000000),
([w0,w2e,w1,w2,w3,w4,w1R,w2b,w2c],0x100000001d00000000000000000000000000000),
([w0,w61,w1,w2,w3,w4,w1R,w2b,w2c],0x1000000000000000000000000000000000000),
([w0,w61,w1,w2,w3,w4,w1R,w2b],0x100001b0390000000000001a00000000000),
([w0,w1,wx,w2,w3,w4,w1R,w2b,w2c],0x10040000001b02b9000000001b000000000000002aa00000),
([w0,w1,wB,w2,w3,w4,w1R,w2b,w2c],0x1000000000000000000000000000000000000),
([w0,w1,w2g,w2,w3,w4,w1R,w2b,w2c],0x1000000000000000000000000000000000000),
([w0,w1,w62,w2,w3,w4,w1R,w2b,w2c],0x1000000000000000000000000000000000000),
([w0,w1,w62,w2,w3,w4,w1R,w2b],0x100001b02b900000001a0000000000000000),
([w0,w1,w2,wF,w3,w4,w1R,w2b,w2c],0x100000000007000000000000000000002a000000),
([w0,w1,w2,w3,w4,wG,w1R,w2b,w2c],0x10060007a00007a0007a07a0070000000000000002a7f07a00000),
([w0,w1,w2,w3,w4,w1R,w5g,w2b,w2c],0x10060000000000001dd0000000019d000000002a000000),
([w0,w1,w2,w5D,w3,w4,w1R,w2b,w2c],0x1000000004a0000000000000000000000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w2c,w5E],0x100001dd7a07a07a07a01000004a007a001b01ab0001b00191b00007f007a002a07a01b03a001b),
([w0,w1,w2,w63,w3,w4,w1R,w2b,w2c],0x10000000000000000000000000000002a000000),
([w0,w1,w2,w3,w4,w1R,w2i,w2b,w2c],0x100000000004c050001dd07a00000002c000000002a000000),
([w0,w1,w2,w3,w2k,w4,w1R,w2b,w2c],0x10000070000000000000000000000000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w2c,w2l],0x1000000001c807007a048000000000001c000000002a00000),
([w0,w1,w2,w3,w64,w4,w1R,w2b,w2c],0x10000000000000000000000000000002a000000),
([w0,w1,w2,w3,w64,w4,w1R,w2b],0x1001c80000002cb00000000000000004c0000),
([w0,w1,w2,w3,w4,w1R,w2b,w2c,w2o],0x1000001a01dd000002b90507a00000000003c000000005900000),
([w0,wl,w1,wZ,w2,w3,w4,w1R,w2b],0x10000000000000000000000203d00000001d000000),
([w0,w1,wZ,w2,w3,w4,w1R,w2b],0x1030303001ad300000001a0000000000000000),
([w0,wl,w1,w2,w3,w65,w4,w1R,w2b],0x10000039000000000003900000020290000000000000),
([w0,w66,wl,w1,w2,w3,w4,w1R,w2b],0x100000001bc000000001bc0203d01e0000203d0000000000000),
([w0,w66,w1,w2,w3,w4,w1R,w2b],0x101000101001bc01bc00000000000000000000),
([w0,wl,w1,w2,w3,w4,w2I,w1R,w2b],0x1000000000001990001b800000001990203d001e00000000000),
([w0,w1,w2,w3,w4,w2I,w1R,w2b],0x10001a0000101be0001990001b82b000001e000000000),
([w0,wl,w1,w2,w3,w4,w1R,w67,w2b],0x10204000038003d03d00400038004f040403d00403d4f00403d029198000001d0001ca029a03d),
([w0,w1,w2,w3,w4,w1R,w67,w2b],0x106e04006e3803d040198290198290401982904040404019804f040403d01ca1980401ca3d03d0401ca6e01ca29029a01ca),
([w0,w2K,wl,w1,w2,w3,w4,w1R,w2b],0x100000001bf000000001bf059203d0000003d0000000000000),
([w0,w2K,w1,w2,w3,w4,w1R,w2b],0x1000003900000000000000000000000),
([w0,wl,w1,w2,w3,w4,w1R,w2b,w2L],0x1004200020004f0006d06d002006d059204f02006d0059204f02021d8000000007802c802),
([w0,w1,w2,w3,w4,w1R,w2b,w2L],0x1001cc201cc2020202801d8202802802806d06d06d06d06d06d0182590781cc020781d806d020207f0202806d078),
([w0,wl,wt,w1,w2,w3,w4,w1R,w2b],0x100000001bc000000000203d00000203d01e000000000000),
([w0,wl,w2,w3,w4,wu,w1R,w2b],0x100000004f01be00019900000203d00000000000),
([w0,wl,w2,w3,w4,w1R,w1U,w2b],0x100400380040290040040029a0004f00400500000000),
([w0,wl,w2e,w1,w2,w3,w4,w1R,w2b],0x100000001bf00000000003d0000059204f003900000000000),
([w0,wl,w2e,w2,w3,w4,w1R,w2b],0x100001b039018b01bf00000003901bf01859204f0039001bf00001d000),
([w0,wl,w1,wB,w3,w4,w1R,w2b],0x10420203803801eb00203800000000203802b1b8000001eb00000),
([w0,wl,w1,w2,w3,w4,wG,w1R,w2b],0x100290290029002900000000018b000000280290000000000000),
([w0,wl,w1,w2,w3,w4,w1R,w5g,w2b],0x102ef000029002900000001eb000040000280603d01000001d000019d003),
([w0,wl,w1,w2,w3,w4,w1R,w2b,w5E],0x1004290290290000029029000038002901b02904f0002904f02901000000002901901ab019),
([w0,wl,w1,w2,w3,w4,w1R,w2i,w2b],0x104f020038001e00290402904038003800004000402801038006500001d00002c003),
([w0,wl,w1,w2,w3,w2k,w4,w1R,w2b],0x10070004f0000001dc00000000001dc0206e0000000000000),
([w0,wl,w1,w2,w3,w4,w1R,w2b,w2l],0x100400070380290000205a00200200380005a010203800484e0002000001c003),
([w0,wl,w1,w2,w3,w4,w1R,w2b,w2o],0x10004000200290000400200004000402020401065000000003c003),
([w0,w1,w68,w2,w3,w4,w1R,w2b],0x10603060000000001a0000000000000000),
([w0,w1,w2,w3,w4,w69,w1R,w2b],0x1060106010600000000000280002cd0001ae0600000),
([w0,w1,w2,w3,w4,w1R,w2b,w6a],0x1006060202060000000000202a191b06020001b01b060191b00019),
([w0,wp,wt,w1,w2,w3,w4,w1R,w2b],0x1000028039000000000002801ee00000201ee02cd000000000000),
([w0,wp,w2e,w1,w2,w3,w4,w1R,w2b],0x10000280390000000000001fe000002a1b01fe028000000000000),
([w0,wp,w1,w2,w4,w1R,w2b,w5E],0x100606002806000000280602800006000007f060196e00190),
([w0,wp,w1,w2,w3,w2k,w4,w1R,w2b],0x1007000189002801890000000000001da001b01890000000000000),
([w0,wp,w1,w2,w3,w4,w1R,w2b,w2l],0x1006000701d9002804e00000002800001da1e9004e10201d901004e002800000003),
([w0,w1,w5j,w2,w3,w4,w1R,w2b],0x1050105000000001050000000000000000),
([w0,w1,wB,w2,w3,wq,w4,w1R,w2b],0x10002f00400000000000102f0000000000000000000),
([w0,w1,w2g,w2,w3,wq,w4,w1R,w2b],0x10000040000000000005c0000000000000000000),
([w0,w1,w2,w3,w6b,w4,w1R,w2b],0x105000050000001f801f80000000000000000),
([w0,w1,w2,w3,w6c,w4,w1R,w2b],0x100000500000000000000000000000),
([w0,w1,w2,w3,wq,w2k,w4,w1R,w2b],0x10070002e0006900000000000000000001da000000000),
([w0,w1,w2,w3,wq,w4,w1R,w2b,w2l],0x1006000706b0104806a00000000000100001c0001da1e9001c000048000),
([w0,wt,w1,w1f,w2,w3,w4,w1R,w2b],0x100000000000000000000003030000000000000),
([w0,w1,w1f,w2,w3,w4,w1R,w2b],0x1030303018e01ad30029f029f00001a0000000000000000),
([wt,w1,w1f,w2,w3,w4,w1R,w2b],0x101000101001af01af00000000001f000000001af00),
([w1,w1f,w2,w3,w4,w1R,w2b],0x1058000058001af01af5801af01af0058000005801f000),
([w0,wt,w1,w2,w3,w1j,w4,w1R,w2b],0x100002d02d002d03900000000001f0000102d0000000000000),
([w0,wt,w1,w2,w3,w4,w1R,w2O,w2b],0x101010000002d04900005f00004904901e000100002d00000000003),
([w0,w1,w2,w3,w4,w1R,w2O,w2b],0x1000001a002d01ee04902d000398001ee02c049049002c1ee03d000002d002c),
([w0,w6d,w1,w2,w3,w4,w1R,w2b],0x1000003900000000000000000000000),
([w0,wt,w1,w2,w3,w4,w1R,w2b,w2P],0x10049000002d000001ec000000101e00000100101ec0000000003),
([w0,w1,w2,w3,w4,w1R,w2b,w2P],0x1002ff101010101010101010101ec101ec2ff01ec0103032a01c2ff01f1c02802030303030301ec1c01c),
([w0,wt,w2,w3,w4,w1R,w1U,w2b],0x10049001004902d0049003c900490001004900500000000),
([w0,wt,w2e,w1,w2,w3,w4,w1R,w2b],0x100000000000000000301b800002a30003900000000000),
([w0,wt,w1,wx,w2,w3,w4,w1R,w2b],0x100001039001bc0001bc0101ee0000001f0000101ee0000000000000),
([w0,wt,w1,w2g,w2,w3,w4,w1R,w2b],0x100000001bc0000010000001f0000100000000000000),
([w0,wt,w1,w2,w3,w4,wG,w1R,w2b],0x1002d02d002d002d02d000000000001f000102d0000000000000),
([w0,wt,w1,w2,w3,w4,w1R,w5g,w2b],0x101ee00002d002d00490000000004901f1e000102d000010000000003),
([w0,wt,w1,w2,w5D,w3,w4,w1R,w2b],0x100004a00001ee00000000001f0000100000000000000),
([w0,wt,w1,w2,w3,w4,w1R,w2b,w5E],0x100492d02d02d00004a02d02d00000102d002d01f1e028002d0102d002d010000002d00018e),
([w0,wt,w1,w2,w3,w4,w1R,w2i,w2b],0x1010100100002d04902d00000001f04901e00010000500000000003),
([w0,wt,w1,w2,w3,w4,w1R,w2b,w2l],0x100490000102d00000000000101b80000100048000100000003),
([w0,wt,w1,w2,w3,w4,w1R,w2b,w2o],0x100049000103902d0001bc00000004901f1e0000101005010000000003),
([w1l,w1,w2,w3,w4,w1R,w2b],0x1028f0028f0028f0000000000000000),
([w0,w1,wx,w2,w3,w4,wu,w1R,w2b],0x1001b000004f01be0001990000199020000000001f00000000000),
([w0,w1,wB,w2,w3,w4,wu,w1R,w2b],0x1000000000000002b0000000000000000000000),
([w0,w1,w6e,w2,w3,w4,w1R,w2b],0x10000101ed0019901991ed01990199001a0199000000000000000),
([w0,w1,w6e,w3,w4,w1R,w2b],0x101ed001ed001ed0001ed0000000000000),
([w0,w1,w2g,w2,w3,w4,wu,w1R,w2b],0x10000000000059000000000000001f00000000000),
([w0,w1,w2,wF,w3,w4,wu,w1R,w2b],0x100000000001e900000000000000000000000000),
([w0,w1,w2,w3,w4,wu,wG,w1R,w2b],0x1007c002800007c0007c07c0001e9000000000001f0000000000),
([w0,w1,w2,w3,w4,wu,w1R,w5g,w2b],0x1000006000000001fa00000000000001f1e0000000000),
([w0,w1,w2,w5D,w3,w4,wu,w1R,w2b],0x100000004a0000000000000000001f00000000000),
([w0,w1,w2,w3,w4,wu,w1R,w2b,w5E],0x1001fa7c07c07c01907c07c000004a001907c0000191004f00190001f1e01904f00001900190019),
([w0,w1,w2,w3,w4,wu,w1R,w2i,w2b],0x1000001a01a0001e00001fa0607c000000001f0001e0000000000),
([w0,w1,w2,w3,w2k,w4,wu,w1R,w2b],0x100001c800000000000000001990000000000000000),
([w0,w1,w2,w3,w4,wu,w1R,w2b,w2l],0x1000001df0001c80007c0004e000000001f00001b80000000000),
([w0,w1,w2,w3,w4,w6f,w1R,w2b],0x100001df00001ac0028000001b0000000000000),
([w0,w1,w2,w3,w4,wu,w1R,w2b,w2o],0x10001fa000000001be07c0060000000000001f1e0000000000),
([w0,w1,wB,w2,w3,w4,w1R,w1U,w2b],0x100000040000000402b0018b0040000004000000000000),
([w0,w1,w6g,w2,w3,w4,w1R,w2b],0x104020402904004040002040000000000000000),
([w0,w1,w2g,w2,w3,w4,w1R,w1U,w2b],0x10000000000059000000040000004000000000000),
([w0,w1,w2,w1Z,w4,w1R,w2b],0x106006000000000000000000),
([w0,w1,w2,w3,w5l,w4,w1R,w2b],0x10001e0049002d04900000000000000000000),
([w0,w1,w2,w3,w2k,w4,w1R,w1U,w2b],0x10000700000690000005000004000069000000000000),
([w0,w1,w2,w3,w4,w1R,w1U,w2b,w2l],0x1001c01c01a00007006a05001c4e0000020000301c006a0101c03801c001c000001c),
([w0,w1,w2,w3,w4,w1R,w6h,w2b],0x10019e019e00000019e03e000001fe0000000000000),
([w0,w2e,w1,w6i,w2,w3,w4,w1R,w2b],0x1000000000000001d0000000000000000000000),
([w0,w1,w6i,w2,w3,w4,w1R,w2b],0x100001b01ad00000001a0000000000000000),
([w0,w2e,w1,w2,w3,w6j,w4,w1R,w2b],0x10000019e03e0003e00000002a0000039003e00003ca000001d01d000),
([w0,w2e,w1,w2,w3,w4,w34,w1R,w2b],0x10000000003e00000002a00000000000000000000),
([w0,w1,w2,w3,w4,w34,w1R,w2b],0x10001a000028039b00000000180001b8000000000),
([w0,w2e,w1,w2,w3,w4,w1R,w36,w2b],0x10000000039000000002a00000000003e0000000000),
([w0,w1,w2,w3,w4,w1R,w36,w2b],0x101a0000003e01fe019e03e000001fe0183c019e019e0303c1fe03d000003e003c),
([w0,w2e,w1,wx,w2,w3,w4,w1R,w2b],0x100001b039001bf0001bf01b003aa0001800000001fe0000000000000),
([w0,w2e,w1,wB,w2,w3,w4,w1R,w2b],0x10000000002b000003e001800000000000000000000),
([w0,w2e,w1,w2,wF,w3,w4,w1R,w2b],0x1000000700000000002a00000000000000000000),
([w0,w2e,w1,w2,w3,w4,wG,w1R,w2b],0x1003e0003e003e03e0070003e000182a003e00018b003e03e003e00000000001ae),
([w0,w2e,w1,w2,w3,w4,w1R,w5g,w2b],0x100000000019e00000002a00000000000000000000),
([w0,w2e,w1,w2,w3,w4,w1R,w2b,w5E],0x10019e3e03e03e0000003e000001b002a0002801b0003e02800001d00003a0001b),
([w0,w2e,w1,w2,w3,w4,w1R,w2i,w2b],0x10000001e0039019e03e0000002a000000000050000000000),
([w0,w2e,w1,w2,w3,w4,w1R,w2b,w2l],0x100000003e00000000002a000000000480000000000),
([w0,w2e,w1,w2,w3,w4,w1R,w2b,w2o],0x100000003903e0000000005900000000050000000000),
([w0,w1,wx,w2,w3,w4,w1R,w2b,w5C],0x10040000004f01d80006d0006d00202ba00000180000000000000),
([w0,w1,wB,w2,w3,w4,w1R,w2b,w5C],0x100000000000006d02b00020300000180000000000000),
([w0,w1,w2g,w2,w3,w4,w1R,w2b,w5C],0x1000000000000590000003000000000000000000),
([w0,w1,w6k,w2,w3,w4,w1R,w2b],0x101cc20203804f03d006d06d0006d01a2000018000000000000),
([w0,w1,w2,wF,w3,w4,w1R,w2b,w5C],0x10000000000700302ba00000000002a0000000000000),
([w0,w1,w2,w3,w4,wG,w1R,w2b,w5C],0x10060005e05e0005e0005e05e00700000000182a0000000000000),
([w0,w1,w2,w3,w4,w1R,w5g,w2b,w5C],0x1002ba001b90001005e0005e001b9003d00000002a001b9000019d0019d00000),
([w0,w1,w2,w5D,w3,w4,w1R,w2b,w5C],0x1000000004a000002ba00000000000000000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w5C,w5E],0x10190001b95e05e05e05e0100001904a05e05e004f01d80004f05e002a0190190190001900001900),
([w0,w1,w2,w3,w4,w1R,w2i,w2b,w5C],0x1002c1001b9030003001e02c6005e01b905e03800000002a001b900002c002c00000),
([w0,w1,w2,w3,w2k,w4,w1R,w2b,w5C],0x100000700003000000000006d0000000000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w5C,w2l],0x101c10001b901c0007070305e0484e00000202f8000018002a01c00001c01c000000),
([w0,w1,w2,w3,w6l,w4,w1R,w2b],0x10107000001010001f801f80000000000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w5C,w2o],0x101b900001b901b900100301d803c605e0006d0200000183c005901b9000003c000000),
([w0,w1,w2,w1n,w3,w4,w1R,w2b],0x1000000001a00000000000000000000),
([w0,w1,w2,w3,w4,w1r,w1R,w2b],0x106010601060000000002b003aa00000038a0600000),
([w0,w1,w2,w3,w4,w1R,w2b,w6m],0x100606010106000000000020206020001ab101b0601ab1b0002),
([w0,w1,wx,wB,w3,w4,w1R,w2b],0x103b0103b0000103b002ae003b02b00000000003b00000),
([w0,w1,wx,w2,w4,w1R,w2b,w5E],0x100406001060000000600004f06014f00001b0601ab1b0001ab),
([w0,w1,wx,w2,w3,w2k,w4,w1R,w2b],0x100700018900101890001dc00002ae0100000000000000000000),
([w0,w1,wx,w2,w3,w4,w1R,w2b,w2l],0x1004000701d900104e00105a00105a01010010000000001c4e010000000),
([w0,w1,wB,w2,w6n,w3,w4,w1R,w2b],0x1000000000000000000000000000000000000),
([w0,w1,w2,w6n,w3,w4,w1R,w2b],0x100001b01ad0001a00000000000000000000),
([w0,w1,wB,w2,w6o,w3,w4,w1R,w2b],0x100000000000002b00000000000000000000000),
([w0,w1,wB,w2,w3,w6p,w4,w1R,w2b],0x10002f02f0002f000000002ae0102f0000000000000000000),
([w0,w1,wB,w2,w3,w4,w1R,w6q,w2b],0x100000400004000002b03b000002f000000038000000000),
([w0,w1,w2,w3,w4,w1R,w6q,w2b],0x1000001a002f03b0402f00404004030104003b2f04000002f003),
([w0,w1,w6r,w2,w3,w4,w1R,w2b],0x1000001ac00000000000000000000000),
([w0,w1,wB,w2,w3,w4,w1R,w2b,w3c],0x100000002f00000002b0100000100000002000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w3c],0x1001a005a070010104e0105a05a05a02b05a0202018b004e105a000003a9002),
([w0,w1,wB,w2,w3,w4,wG,w1R,w2b],0x1002f0002f002f000000000102f0000000000000000000),
([w0,w1,wB,w2,w3,w4,w1R,w5g,w2b],0x10000000000003b0000000000000001eb0100000000),
([w0,w1,wB,w2,w3,w4,w1R,w2b,w5E],0x10042f02f02f0102f00002f02f000002f0102f002f0000000380191000002f00191b0),
([w0,w1,wB,w2,w3,w4,w1R,w2i,w2b],0x1000000000402f00002b03b000005000000038000000000),
([w0,w1,wB,w2,w3,w1R,w2i,w2b],0x100002f03b04002b0403b0001e02f00010403b2f04000002f000),
([w0,w1,wB,w2,w3,w2k,w1R,w2b],0x10000101e80001dc000700000000000000000),
([w0,w1,wB,w2,w3,w4,w1R,w2b,w2l],0x100000002f00000002b01000004800000002000000000),
([w0,w1,wB,w2,w3,w4,w1R,w2b,w2o],0x10004000002f0000002b03b000005000000020100000000),
([w0,w1,w2g,w2,w6s,w3,w4,w1R,w2b],0x1000000000000000000000000000000000000),
([w0,w1,w2,w6s,w3,w4,w1R,w2b],0x100001b01ad0001a00000000000000000000),
([w0,w1,w2g,w2,w6t,w3,w4,w1R,w2b],0x1000000000005900000030000000000000000000),
([w0,w1,w2g,w2,w3,w6u,w4,w1R,w2b],0x10000040000000000005c0000000000000000000),
([w0,w1,w2g,w2,w3,w4,w3j,w1R,w2b],0x100000000000590000000000000000000000000),
([w0,w1,w2,w3,w4,w3j,w1R,w2b],0x10001a0000104e0005a005a01b800000000000000),
([w0,w1,w2g,w2,w3,w4,w1R,w6v,w2b],0x100000000000590000000005c00000000300000000),
([w0,w1,w2,w3,w4,w1R,w6v,w2b],0x101a0000005c0288028805c040404002880303040105c28804000005c003),
([w0,w1,w2g,w2,w3,w4,wG,w1R,w2b],0x1005c0005c005c00000000005c0000000000000000000),
([w0,w1,w2g,w2,w3,w4,w1R,w5g,w2b],0x1000000000000000000000000000019d00000000),
([w0,w1,w2g,w2,w3,w4,w1R,w2b,w5E],0x10045c05c05c0000005c000000005c0100000000019000003a001b0),
([w0,w1,w2g,w2,w3,w4,w1R,w2i,w2b],0x10000001e000405c0590000000005000000002c00000000),
([w0,w1,w2g,w2,w3,w4,w1R,w2b,w2l],0x100000005c000005a0000000048000000001c00000000),
([w0,w1,w2g,w2,w3,w4,w1R,w2b,w2o],0x1000000005c000059000000005000000003c00000000),
([w0,w1,w2,w3,w1D,w4,w1R,w2b],0x1000001a00000000000000000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w6w],0x10060600000001e90000001030600000000003),
([w0,w1,w2,wF,w3,w4,w1R,w2b,w2l],0x100000000007000000000000000001c000000000),
([w0,w1H,w1,w2,w3,w4,w1R,w2b],0x10502805005005f05f00005000028050000001d00000),
([w0,w1,w1J,w2,w3,w4,w1R,w2b],0x1050105000003b00010500000000000500000),
([w0,w1,w1J,w3,w4,w1R,w2b],0x1050050050005000050000050000),
([w0,w1,w2,w3,w2k,w4,wG,w1R,w2b],0x1002e00702e0002e0002e02e000000000000000000000000),
([w0,w1,w2,w3,w4,wG,w1R,w2b,w2l],0x1006004807b48000706b0004806b0070000100000028000010000000),
([w0,w1,w2,w3,w4,w6x,w1R,w2b],0x1000507b000000000000000000000000),
([w0,w1,w2,w3,w2k,w4,w1R,w5g,w2b],0x10000700000000069000000000000019d0000000000),
([w0,w1,w2,w3,w4,w1R,w5g,w2b,w2l],0x100600000070000006a000000003001d9000000000000),
([w0,w1,w2,w3,w6y,w4,w1R,w2b],0x1000001a004a000000000000000000000),
([w0,w1,w2,w3,w4,w6z,w1R,w2b],0x10006006004a000000000000000000000),
([w0,w1,w2,w5D,w3,w4,w1R,w2b,w2l],0x1000000007b00000000000000000001c000000000),
([w0,w6A,w1,w2,w3,w4,w1R,w2b],0x105020500005f05f000000002050000001d00000),
([w0,w1,w6B,w2,w3,w4,w1R,w2b],0x1050105000000000500000000000500000),
([w0,w1,w2,w3,w2k,w4,w1R,w2b,w5E],0x100692e02e02e07b00002e000002e0001e800100100000190280000001b03a00),
([w0,w1,w2,w3,w4,w1R,w2b,w5E,w2l],0x10480006b06a4806b0074807b06b0007b0048010100001028020000280011904800004800),
([w0,w1,w2,w3,w6C,w4,w1R,w2b],0x1007000500000000000000000000000),
([w6D,w0,w1,w2,w3,w4,w1R,w2i,w2b],0x10000001e0001ea068000000000000000000000005002c0),
([w0,w1,w2,w3,w4,w1R,w2i,w2q,w2b],0x100000000001e00602d901ce018800000000301d0000000000003),
([w0,w3n,w1,w2,w3,w4,w1R,w2i,w2b],0x10101001001e002d04902d000010001f04901f000100005010001d0000003),
([w0,w3n,w1,w2,w3,w4,w1R,w2b],0x10490104902d049005f04900004901f00004901a000004900000),
([w0,w1,w2,w3,w4,w1R,w2i,w6E,w2b],0x100000000001e006001fa07c0000000001f001f0000000000),
([w0,w1,w6F,w2,w3,w4,w1R,w2i,w2b],0x10000001e000402f002b0003b0000400000000380100000000),
([w0,w1,w6F,w2,w3,w4,w1R,w2b],0x100002f04000402b03b00401a000000000000000),
([w0,w1,w2,w3,w2k,w4,w1R,w2i,w2b],0x100007b0000000006902e050000040000002c0000000000),
([w0,w1,w2,w3,w4,w1R,w2i,w2b,w2l],0x1006a07b01a00007b006a05004e06a06b000000030010010000000000),
([w0,w1,w2,w3,w1R,w2i,w2b,w2l],0x1006a07b06a0006b06b01d906a000001d903030106a01d96b038000006b003),
([w0,w1,w2,w3,w4,w2i,w2b,w2o],0x100018f01e00060506050000060303010106502000005003),
([w0,w1,w2,w3,w4,w1R,w3o,w2i,w2b],0x107b00018f0007b001a01e001890506902e000400000102c000000000000),
([w0,w1,w2,w3,w4,w1R,w3o,w2b],0x10018f06907b01a00006902e0000018900001018904f000003a00),
([w0,w1,w2,w3,w4,w1R,w2i,w2b,w3p],0x10007b00000001e060006a06b0000000300000000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w3p],0x1000000006b06a0000000000000000000),
([w0,w1,w2,w3,w2k,w4,w3w,w1R,w2b],0x10000700000000000000000000000000000000),
([w0,w1,w2,w3,w4,w3w,w1R,w2b],0x10001a00001b01bb0000000000000001bb00000),
([w1,w2,w3,w2k,w4,w3w,w1R,w2b],0x100007000000001bb000000001fd00000000),
([w1,w2,w3,w4,w3w,w1R,w2b],0x10001bb000001bb0001fd01fd1bb001fd01fd001bb00001fd),
([w0,w1,w2,w3,w2k,w4,w6G,w1R,w2b],0x100007000030000000000000000000000000000),
([w0,w2,w3,w2k,w4,w6G,w1R,w2b],0x100007000000001ac0000000028d00000000),
([w0,w2,w3,w4,w6G,w1R,w2b],0x1000000001ff00028d028d1ff0028d028d000000),
([w0,w1,w3,w2k,w4,w6H,w1R,w2b],0x100007000000001e80000000000000000),
([w0,w1,w2,w3,w2k,w4,w6I,w1R,w2b],0x1000690700002e00002e000000000000000000000000),
([w0,w1,w2,w2k,w4,w6I,w1R,w2b],0x10002e070000000000028e0000000000000),
([w0,w1,w2,w4,w6I,w1R,w2b],0x105000050028e050028e00500028e00500028e0),
([w0,w1,w2,w3,w2k,w4,w1R,w3z,w2b],0x100007000000001e8069002e0000000000030000000000),
([w0,w1,w2,w3,w2k,w4,w3z,w2b],0x10070000001ac0000001cd00000000000000),
([w0,w1,w2,w3,w4,w1R,w3z,w2b],0x101a000701a002e018906902e0001cd69001890303069001892e04f00069002e003),
([w0,w1,w2,w3,w4,w3z,w2b],0x1007000001cd01cd01cd01cd000001cd000001cd0),
([w0,w1,w2,w3,w2k,w4,w1R,w2b,w2l],0x1000000000002e07b007048000005a0000001c0000000000),
([w0,w1,w2,w3,w2k,w4,w1R,w2b,w2o],0x10000070000001e802e00050000040000003c0000000000),
([w3A,w0,w1,w2,w3,w4,w1R,w2b,w2l],0x10000070018e00000000000000000003001c0000048001c0),
([w3A,w1,w2,w3,w4,w1R,w2b,w2l],0x1001db00077b0010101db010000010301c01c01028020000018e001c),
([w3A,w1,w2,w3,w4,w1R,w2b],0x101db001db001db0000000000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w2l,w2t],0x1000000000700010000000000300000000000000),
([w0,w3C,w1,w2,w3,w4,w1R,w2b,w2l],0x1003ab0007030280000000001f0180301f02802001000480100300000003),
([w0,w3C,w1,w2,w3,w4,w1R,w2b],0x103030302803ab3005f05f00018001f000301a0000001d00000),
([w0,w1,w2,w3,w4,w1R,w2b,w2l,w6J],0x10000000007004e01000000000001f0000000000000),
([w0,w1,w3D,w2,w3,w4,w1R,w2b,w2l],0x100000700100002b000010000048000000020100000000),
([w0,w1,w3D,w2,w3,w4,w1R,w2b],0x100700104e005a05a02b005a01a05a000000000000000),
([w0,w1,w2,w6K,w3,w4,w1R,w2b,w2l],0x1000007004a48000000000000000000001c000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w2l,w6L],0x10000486a06b000077b06b004a4800001010000048202800000048018e000000),
([w0,w1,w2,w3,w4,w1R,w2b,w2l,w2o],0x106a00001a06a07007004e0506b0000000001c030000000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w2l,w3p],0x1000006a00007004e06b0000000000300000000000000),
([w6M,w0,w1,w2,w3,w4,w1R,w2b,w2o],0x100018f0000298079000000000000002a90000003c000005003c0),
([w0,w1,w2,w3,w4,w1R,w2b,w2o,w2B],0x100000018f0000028802aa07a0000000003c000000002a9000000),
([w0,w3O,w1,w2,w3,w4,w1R,w2b,w2o],0x100018f00003903e00000000183c000000000050000000000),
([w0,w3O,w1,w2,w3,w4,w1R,w2b],0x100003e019e03e00000183c019e003c001a019e00390000001d000),
([w0,w1,w2,w3,w4,w1R,w2b,w2o,w6N],0x100000018f00003063c02ba05e000201cc000000183c0000003c0000000),
([w0,w1,w6O,w2,w3,w4,w1R,w2b,w2o],0x100018f000028805c0004000000000000000003c00000000),
([w0,w1,w6O,w2,w3,w4,w1R,w2b],0x100005c0288004040001a040000000000000000),
([w0,w1,w2,w3,w6P,w4,w1R,w2b,w2o],0x100018f01e001e0000018902e0005000000000003c0000000000),
([w0,w1,w2,w3,w6P,w4,w1R,w2b],0x100701e01a069002e06900000000000000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w2o,w3p],0x100000018f001e00028801d906b000000000300000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b19_P b19_d 900 p.2 b19_d)
noncomputable def b19_D8 : List StD := ([
([w1,w2,w3,w4,w5F,w1R,w2b,w2c],0x100000004c000000000000000000000),
([w0,w1,w2,w3,w5F,wG,w1R,w2b],0x1001de0001de001de01de00000000001e000000000018),
([w0,w1,w2,w3,w4,w5F,w1R,w2b,w5E],0x1002ec000001de000000001de000000000000000001904c00018),
([w0,w1,w2,w3,w5F,w1R,w2b,w2l],0x100000001de000000000000000000000181c),
([w0,w1,w2,w3,w4,w1R,w6Q,w2b],0x10000000002ec01de000000000000000000182c),
([w0,w1,w2,w3,w4,w1R,w2b,w6R],0x10000000000000000000000000000),
([w1,w2,w3,w4,w1R,w5G,w2b,w2c],0x10000000000000038c00000000000000),
([w0,w1,w2,w3,w4,w5G,w2b,w2o],0x100000003906f00000000000000000000183c),
([w0,w1,w2,w3,w4,w1R,w2b,w6S],0x10000000000000000000000000000),
([w5,w1,w2,w3,w64,w4,w1R,w2b],0x10000000000000000000000004c0000),
([w0,w1,w2,w3,w6T,w4,w1R,w2b],0x1000000000000000000000000000018),
([w5,w0,w1H,w2,w3,w4,w1R,w2b],0x100006f0390000000000000000006f01e0000),
([w5,w0,w1,w1J,w3,w4,w1R,w2b],0x10006f06f06f000000000000000018006f00000),
([w0,w1,w2,w3,w6U,w4,w1R,w2b],0x10000000000000000000000000000),
([w5,w1,w2,w3,w6y,w4,w1R,w2b],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w6V,w1R,w2b],0x1000000000000000000000000000018),
([w5,w1,w2,w3,w4,w3w,w1R,w2b],0x10000000000000000000000000000),
([w5,w0,w1,w2,w4,w6I,w1R,w2b],0x1000000000000000000000180000000),
([w5,w0,w1,w2,w3,w4,w3z,w2b],0x1000000000000000000000180000000),
([w1,w5I,w2,w3,w4,wi,w1R,w2b],0x100200000000000000200000000180000),
([w1,w5I,w3,w4,wi,w1R,w2b],0x1030003030001ad300020200000018000),
([w1,w1f,w2,w3,w4,w1R,w2b],0x1010001010029f029f0000000000000),
([w1,w6,w2,w3,w4,wi,w1R,w2b,w5E],0x1001ad00029d00000000000000000000103f000000180000),
([w1,w6,w2,w3,w4,w2s,w1R,w2b],0x1000301df00029d0000000000003f2a80020000000),
([w1,w5I,w2,w3,w4,w1R,w1S,w2b],0x1000000000003a005b0019a0000050001800000),
([w1,w5I,w3,w4,w1R,w1S,w2b],0x1005b003005b03a4b005b04b03a005b03019a4b00180000),
([w1,wL,w2,w3,w4,w1R,w1S,w2b],0x1030000028a000000000030000500000000),
([w1,w6,w2,w3,w4,w1R,w2A,w2b],0x1002da0003000000000000003000000000),
([w0,w1,w2,w3,w4,w6W,w1R,w2b],0x1000000000000002b00000000000000),
([w0,w1,w2,w3,w4,w1R,w6X,w2b],0x10200000200200029a05b05b02029a0000000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w6Y],0x10020020200000078018f02c802c8002c80078000780780780020078078),
([w0,w1,w5I,wx,w3,w4,w1R,w2b],0x10000019a002019a00000000000000019a00000),
([w0,w1,w5I,wB,w3,w4,w1R,w2b],0x100000002030000202b000000000000000),
([w0,w1,w5I,w2g,w3,w4,w1R,w2b],0x100000000300018f0000000000003a00000),
([w0,w1,w5I,w2,w3,w4,w1R,w2b,w5E],0x1005b000000000000000000000000000000000018),
([w0,w1,w5I,w2,w3,w4,w1R,w2i,w2b],0x10000000000000000002000000000000000000),
([w0,w1,w6Z,w5I,w3,w4,w1R,w2b],0x10000019a0000018c02019a0000000000019a0000018),
([w0,w1,w5I,w3,w70,w4,w1R,w2b],0x1000005b00000004b00018c00000003ae04b0000018),
([w0,w1,w71,w5I,w3,w4,w1R,w2b],0x100000000202b00203000000000000000018),
([w0,w1,w5I,w3,w4,w6W,w1R,w2b],0x10000000000030002b000000003af030000018),
([w0,w1,w5I,w3,w4,w1R,w6X,w2b],0x1020000020019a20002005b0204b0005b01ca0001ca005b02000181ca),
([w0,w1,w72,w5I,w3,w4,w1R,w2b],0x1000000018f000003000000000003a0000018),
([w0,w1,w5I,w3,w4,w1R,w2b,w6Y],0x1005b200202000000018f020300200780780078078078002007801878),
([w0,w1,w5I,wF,w3,w4,w1R,w2b],0x1000000703019a000000000000002ed00000018),
([w0,w1,w5I,w3,w4,wG,w1R,w2b],0x1004b04b004b004b04b0070000000000001ae04b0000018),
([w0,w1,w5I,w3,w4,w1R,w5g,w2b],0x1000004b004b005b0000000005b000019d005b030001819d),
([w0,w1,w5I,w5D,w3,w4,w1R,w2b],0x100004a000019a0000000000000003a0000018),
([w0,w1,w5I,w3,w4,w1R,w2b,w5E],0x1005b4b04b04b00004a04b04b0000004b0019019019001901904b0019001819),
([w0,w1,w5I,w3,w4,w1R,w2i,w2b],0x1003003001e004b05b04b0002000005b00002c0305b03000182c),
([w0,w1,w5I,w3,w2k,w4,w1R,w2b],0x100700030000000000000000000000018),
([w0,w1,w5I,w3,w4,w1R,w2b,w2l],0x1005b00070304b0000020000001c00001c01c0303000181c),
([w0,w1,w5I,w3,w4,w1R,w2b,w2o],0x100018f0003019a04b000200000005b00003c03c05b03000183c),
([w0,w1,w2,w3,w4,w1R,w73,w2b],0x100000000028a0000000000000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w74],0x100000030000001f80000001c00001c01c0300001c),
([w0,w1,wL,w2,w3,w1R,w2i,w2b],0x1003000028a00000300050001f028a00002c03028a00002c),
([w0,w1,w2,w3,w4,w75,w1R,w2b],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w1R,w76,w2b],0x10000000000000000000000000000),
([w0,w1,w6,wx,w2,w4,w1R,w2b,w5E],0x1001fb000000000000000000000000000000003a0018),
([w0,w1,w6,wB,w2,w3,w1R,w2i,w2b],0x1000000000000000000000000000000000000),
([w0,w1,w77,w2,w3,w4,w1R,w2b],0x10004d04d04d000000204d000000000004d0000018),
([w0,w1,w6,w1J,w3,w4,w1R,w2b],0x10004d04d04d0000000000000000004d0000018),
([w0,w6A,w6,w2,w3,w4,w1R,w2b],0x1000000000000000000000001d00000),
([w0,w1,w78,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w0,w1,w79,w2,w3,w4,w1R,w2b],0x10000000000000000000000028a00000),
([w0,w1,w6,w2,w4,w6I,w1R,w2b],0x1000000000000000000000000000018),
([w0,w1,w6,w2,w3,w4,w3z,w2b],0x1000000000000000000000000000018),
([w0,w1,w7a,w2,w3,w4,w1R,w2b],0x1000300000000000000000000300000),
([w0,w1,w7b,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w1R,w7c,w2b],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w7d],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w5L,w2i,w2b],0x1000000000605d000000000000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w7e],0x1000000001a800000000000000000000),
([w1,w2,w3,w4,wi,w1R,w2b,w5M],0x1000005900000001b0000000000000000),
([w1,w2,w3,w4,w1R,w1S,w2b,w5M],0x1004000000000501a80000000000000000),
([w0,w1,w2,w3,w4,wG,w1R,w2b,w5M],0x1000001a800000001a800000000000000000059000000),
([w0,w1,w2,w3,w4,w1R,w5M,w5E],0x1001a801a801a80000001a8000001ab000001901901901901a801b01902b019),
([w0,w1,w2,w3,w4,w1R,w5M,w2l],0x100000001a8000000000000001c0000000),
([w9,w1,w2,w3,w4,w1R,w2q,w2b],0x10000000000000000000002c00000002c),
([w9,w1,w2,w3,w4,w2s,w1R,w2b],0x100000001b00000000000000059000000),
([w9,w1,w2,w3,w4,w1R,w2A,w2b],0x100000000000000000000000400000),
([w9,w0,w1,w1J,w3,w4,w1R,w2b],0x10005d05d00000000000005d0000005d00000),
([w0,w1,w2,w3,w4,w7f,w1R,w2b],0x10000000000000000000000000002b0),
([w9,w1,w2,w3,w4,w3w,w1R,w2b],0x10000000000000000000000000000),
([w9,w0,w1,w2,w4,w6I,w1R,w2b],0x1000000000000000000002b00000000),
([w9,w0,w1,w2,w3,w4,w3z,w2b],0x1000000000000000000002b00000000),
([w0,w1,w2,w3,w4,w1R,w2b,w7g],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w7h,w1R,w2b],0x1000000000000000000000000001cb00),
([wd,w1,w2,w3,w4,w3w,w1R,w2b],0x10000000000000000000000000000),
([wd,w0,w1,w2,w3,w4,w3z,w2b],0x100000000000000000001cb000000000),
([w0,w7i,w1,w2,w3,w4,w1R,w2b],0x10000290005f0000000001b02900000000000),
([w0,wl,w5O,w2,w3,w4,w1R,w2b],0x10000290005f0000029000028000000000000),
([w0,wl,w1,wT,w3,w4,w1R,w2b],0x100002900020000000002800000001d00000),
([w0,w1,w2,w3,w4,w7j,w1R,w2b],0x100000000000000000001f000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w7k],0x10000000000000000000000000000),
([w0,w5O,wt,w2,w3,w4,w1R,w2b],0x100002d000000030000002d01f0000000000),
([w0,w1,w2,w3,w4,w7l,w1R,w2b],0x1000000000000002b00000000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w7m],0x100000000000000000000020000000),
([w0,w1,wT,wB,w3,w4,w1R,w2b],0x100000000000002b000000000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w7n],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w7o,w1R,w2b],0x10000000000000000000000000000),
([w0,w1,w2,w3,we,w4,w3z,w2b],0x10070001ac003a00000000000000000001cb00),
([w0,w1,w2,w3,w7p,w4,w1R,w2b],0x10000000000000000000000000000),
([w5R,w2,w3,w4,wi,w1R,w2b],0x100003f00018e038b003f00000000000),
([w5R,w2,w3,w4,w1R,w1S,w2b],0x1000000018a038d028b018a00000000000),
([w0,w5R,w2,w3,w4,wG,w1R,w2b],0x10018a00018a0018a018a000000000000001ae018a003f000),
([w0,w5R,w2,w3,w4,w1R,w5g,w2b],0x100000000028b00000000000019d0000000),
([w0,w5R,w2,w5D,w3,w4,w1R,w2b],0x100004a000000000000000000000000),
([w0,w5R,w2,w3,w4,w1R,w2b,w5E],0x10028b18a018a018a00004a0018a000001ab0000019019019019018a018e0190019),
([w0,w5R,w2,w3,w4,w1R,w2i,w2b],0x100000000028b018a000000000002c0000000),
([w0,w5R,w2,w3,w4,w1R,w2b,w2l],0x1000000018a000000000000001c00003f000),
([w0,w5R,w2,w3,w4,w1R,w2b,w2o],0x100018f000038d018a00000000000003c0000000),
([w0,w1,w2,w3,w4,w5S,w2b,w2o],0x100000002c906800000000000000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w7q],0x10000000000000000000000000000),
([w1,w2,w3,w4,wi,w1R,w2b,w5T],0x1000001df00000000000000000000000),
([w1,w2,w3,w4,w1R,w1S,w2b,w5T],0x10002a00000000500000000000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w2l],0x10000000000000000000000000000),
([wh,w1,w2,w3,w4,w1R,w2q,w2b],0x100000000003f0000000000000000002c),
([wh,w1,w2,w3,w4,w2s,w1R,w2b],0x100001c800018e0003f0000000000001df000000),
([wh,w1,w2,w3,w4,w1R,w2A,w2b],0x1000003f000000000000000002a000000),
([wh,w0,w1,w1J,w3,w4,w1R,w2b],0x1000680680680000000000006803f00007f06800000),
([w0,w1,w2,w3,w7r,w4,w1R,w2b],0x10000000000000000000000000000),
([wX,w1,w2,w3,w4,w1R,w2b,w2c],0x100004c000000000000000000000000),
([w1,w62,w2,w3,w4,wi,w1R,w2b],0x10000000000000000000000000000),
([w1,w2,w3,w4,w3w,w1R,w2b],0x1000000001ad0000000000000),
([w0,w7s,w1,w2,w3,w4,w1R,w2b],0x100000000000000001000000000000),
([w0,wl,wX,w2,w3,w4,w1R,w2b],0x1000000029f00000000003d00000000000),
([w0,wl,w1,w5U,w3,w4,w1R,w2b],0x10000000200000000003d00000000000),
([w0,w1,w2,w3,wi,w69,w1R,w2b],0x100006e01d0018e01fc000000000001f000000000),
([w0,wp,wX,w2,w3,w4,w1R,w2b],0x100007f0390000000000003b801f0000000000),
([wX,w1,w1f,w2,w3,w4,w1R,w2b],0x100000000000000000000000300000),
([w0,w1,w2,w3,w4,w1R,w7t,w2b],0x1000000000390000000000000000000182c),
([w0,w1,w2,w3,w4,w1R,w2b,w7u],0x10000000000000000000000000000),
([w0,w1,w2,w3,wi,w34,w1R,w2b],0x10000000000000000000000000000),
([w0,w1,wx,w5U,w3,w4,w1R,w2b],0x10000101fc001000000000000000000000),
([w0,w1,w2,w3,w4,w1R,w7v,w2b],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w7w],0x1000000000000000100000020000000),
([w0,w1,w1J,w3,w4,wi,w1R,w2b],0x100018800188001880188000000000000000003f000),
([w0,w1,w2,w3,w4,w2s,wG,w1R,w2b],0x1001df0000000002bd0000000000000000005900003f000),
([w0,w1,w2,w3,w4,w2s,w1R,w5E],0x1029b2ee0029b01df0000002bd000001b000006e0000018e02bd01b029d),
([w0,w1,w2,w3,w4,w7x,w1R,w2b],0x10000000000000000000000000000),
([w0,w1,w2,w4,wi,w6I,w1R,w2b],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,wi,w3z,w2b],0x10000000000000000000000000000),
([w0,w7y,w1,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w0,w1,w7z,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w1R,w3V],0x1000002ee029b000038e00001d01d000000),
([w0,w1,w2,w4,wi,w7A,w1R,w2b],0x1000000000000000000000000004c00),
([w0,w1,w2,w3,w4,w1R,w7B,w2b],0x1000000029b0000000000000000000003),
([w0,w7C,w1,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w0,w1,w7D,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w7E,w1R,w2b],0x1000000029b0000000000000000000003),
([w5W,w1,w2,w3,w4,w1R,w2b,w2c],0x10000000000000000000000000000),
([w1,w62,w2,w3,w4,w1R,w1S,w2b],0x100000000000000000000500000001d0),
([w1,w2,w3,w64,w4,w1R,w1S,w2b],0x102a00000000000001cf050000000000000),
([w0,w1,w2,w3,w4,w1S,w67,w2b],0x1006e01ca0001d003d01d0029a002ca01eb000028c00001d02a9001ca01d01ca01ca),
([w0,w7F,w1,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w0,wl,w5W,w2,w3,w4,w1R,w2b],0x10000000000000000028c00000000000),
([w0,wl,w1,w5X,w3,w4,w1R,w2b],0x10000000200000000002ca00000000000),
([w0,wl,w1,w2,w3,w4,w1R,w2A,w2b],0x10000000029000000000000007f0206e000002a01d000000),
([w0,w1,w2,w3,w4,w7G,w1R,w2b],0x1000000000000000000000000000018),
([w0,w1,w2,w3,w4,w1R,w2b,w7H],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w1S,w36,w2b],0x1000000000000000000000000001d003c),
([w0,w1,w2,w3,w4,w1S,w6q,w2b],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w7I,w1R,w2b],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w7J],0x1000000001a8000000000000020000000),
([w0,w1,w2,w3,w4,w1R,w2b,w7K],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w1S,w3z,w2b],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w1R,w40,w2b],0x1000000000000000000000000006c003),
([w0,w1,w2,w3,w4,w1R,w42,w2b],0x100000000000000000000000003f0003),
([w0,w7L,w1,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w0,w1,w7M,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w0,w1,w2,w5Y,w4,w1R,w2b,w2l],0x10000000000000000000000000000),
([w1,w2,w3,w4,w5Z,w1R,w2b,w2c],0x10000000000000000000000000000),
([w0,w1,w2,w3,w5Z,w1R,w2i,w2b],0x10000001e00038f050000000000000000002c),
([w0,w1,w2,w3,w4,w1R,w7N,w2b],0x100000000000000000000000000002c),
([w1,w2,w3,w4,w1R,w60,w2b,w2c],0x10000000000002a0000000000000000),
([w0,w1,w2,w3,w4,w60,w2i,w2b],0x100000000060790000000000000000002c),
([w5B,w1,w2,w3,w64,w4,w1R,w2b],0x1001c8000002a007f0000000000000000000),
([w0,w1,w2,w3,w7O,w4,w1R,w2b],0x10000000000000000000000000000),
([w5B,w0,w1,w1J,w3,w4,w1R,w2b],0x100079079079000000000002a7f00000007900000),
([w0,w7P,w1,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w0,wl,w61,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w0,wl,w1,w62,w3,w4,w1R,w2b],0x1000000000000000000000001d00000),
([w0,w1,w2,w3,w4,w7Q,w1R,w2b],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w1R,w7R,w2b],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w1R,w2c,w6m],0x100000000000000000000001ab002aa0000),
([w0,w1,w2,w3,w4,w1R,w2c,w3c],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w7S,w1R,w2b],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w1R,w7T,w2b],0x10000000000000000000000000000),
([w0,w1,w1J,w3,w4,w1R,w2b,w2c],0x1003b00007a007a07a000000000000002a7f07a0000),
([w0,w1,w2,w3,w64,wG,w1R,w2b],0x1001c80001cf001cf01cf000000000000007f01cf00000),
([w0,w1,w2,w3,w4,w7U,w1R,w2b],0x10000000000000000000000000000),
([w0,w1,w2,w3,w64,w4,w1R,w2b,w5E],0x1002cb001c800000000001cf0000000000001900002a004c0000),
([w0,w1,w2,w3,w4,w1R,w7V,w2b],0x10000000002cb01cf0000000000002a000000),
([w0,w1,w2,w4,w6I,w1R,w2b,w2c],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w3z,w2b,w2c],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w1R,w7W,w2b],0x10000000002cb01cf000000000000000000),
([w0,w1,wZ,w2,w3,w4,w1R,w2b,w5E],0x1001ad0000000000000000000190000000000003a02b0018),
([wl,w1,w7X,w2,w3,w4,w1R,w2b],0x100000001af000000000000018c00203d00000),
([w0,wl,w1,w2,w7Y,w4,w1R,w2b],0x100000005f0000000018c0202901e0000000000),
([w0,wl,w1,w2,w3,w4,w7Z,w2b],0x100000003980000000018c0203d00000000000),
([w0,wl,w1,w2,w3,w4,w1R,w80],0x100000001ec0000000018c0203d00000000000),
([w1,w7X,w2,w3,w4,w1R,w2b],0x101000101001af01af0000000000000),
([w0,w1,w2,w3,w4,w1R,w7Z,w2b],0x1000000000390000000000000000000),
([w0,w1,w2,w3,w4,w7Z,w2b],0x1000010390000000000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w80],0x1000100000100001ec00000010000000000),
([w0,w1,w2,w3,w4,w1R,w80],0x101000101001ec01ec0000000000000),
([w0,w66,w2,w3,w4,w1R,w1U,w2b],0x1000000000000000010000500000000),
([w0,w1,w6e,w3,w4,w2I,w1R,w2b],0x1000000000000002b00000000000000),
([w0,w1,w2,w3,w2I,wG,w1R,w2b],0x100000003b901be0001be001b8000000000000000),
([w0,w1,w2,w3,w4,w1R,w81,w2b],0x1000000000000002b00000000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w45],0x10000000000000000000000000000),
([w0,w1,wB,w3,w4,w1R,w67,w2b],0x1004006e01b8038003801eb0018b0038000000000001eb0000),
([w0,w1,w2,w3,w4,w67,w5g,w2b],0x102ef001980029002900198001980001eb0000000001d00000),
([w0,w1,w2,w82,w4,w1R,w67,w2b],0x106e02ef0003d0380198001980198019801980198038019800198039001980003d03d0019800),
([w0,w1,w2,w3,w4,w67,w2i,w2b],0x106e0203d038001e00290638029040382cc00380000000001d00000),
([w0,w1,w2,w3,w4,w1R,w2b,w83],0x10001cc00020201ba000000001cc000000000000),
([w0,w1,w2,w3,w4,w84,w1R,w2b],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w1R,w85,w2b],0x10000000000000000000000000000),
([w0,w2,w3,w4,wu,w1R,w2b,w2L],0x100002018001e00000280000000000000000),
([w0,w2,w3,w4,w1R,w1U,w2b,w2L],0x1001cc01878000002800001ba078000018f00000000000),
([w0,w1,w2,w3,w4,w1R,w2L,w5E],0x101d801ba01ba01ba00001d801ba01ba000001d80591ba01d801ba02801d80000001ba00),
([w0,w1,w2,w3,w4,w1R,w2L,w2l],0x1020000702801ba000018d000001802f802800002000000),
([wl,w1,w1f,w2,w3,w4,w1R,w2b],0x100000001af000000000000000203d00000),
([w0,wl,wB,w3,w4,wu,w1R,w2b],0x10000000000000000000000000000),
([w0,wl,w2,w3,w4,w6f,w1R,w2b],0x100000001b000000000590020000000000),
([w0,wl,wB,w3,w4,w1R,w1U,w2b],0x100000040000018b00000000000000000),
([w0,wl,w2,w3,w4,w1R,w6h,w2b],0x100000000000000001820400000000000),
([w0,wl,w2,w3,w4,w34,w1R,w2b],0x1000000000000000059000000000000),
([w0,wl,w2,w3,w4,w1R,w36,w2b],0x100000000000000000400000000000),
([w0,wl,w2e,wB,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w0,w1,wB,w6e,w3,w4,w1R,w2b],0x10000000002b0000000000000000000),
([w0,wl,wB,w6o,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w0,wl,w1,w3,w4,w1R,w2b,w3c],0x100005a07018b0000020018b000202018b004e002000000),
([w0,wl,w1,wB,w3,w1R,w2i,w2b],0x104f0200004018b000000400002b03803b000000000),
([w0,wl,w1,wB,w3,w2k,w1R,w2b],0x10004f0000700000000006e01b80000000000),
([w0,w86,w1,w2,w3,w4,w1R,w2b],0x1000029039005f000000000202900000000000),
([w0,wl,w1,w1J,w3,w4,w1R,w2b],0x10002902900020000000002802901b80000000000),
([w0,w87,w1,w2,w3,w4,w1R,w2b],0x100000005f00000000002900000000000),
([w0,wl,w6A,w2,w3,w4,w1R,w2b],0x100000005f000000000592000000000000),
([w0,w88,w1,w2,w3,w4,w1R,w2b],0x100000000000000001000000000000),
([w0,wl,w1,w6F,w3,w4,w1R,w2b],0x10000000200000000002cc400000000000),
([wl,w1,w2,w3,w4,w3w,w1R,w2b],0x1000000000001fd000000000018c0206e00000),
([w0,w1,w2,w3,w4,w89,w1R,w2b],0x100206e0000000028d0001b8000000018c0000000),
([w0,wl,w1,w2,w4,w6I,w1R,w2b],0x1000000028e0000000018c0202900000000000),
([w0,wl,w1,w2,w3,w4,w3z,w2b],0x1007000001cd0000000018c0206e00000000000),
([w0,w8a,w1,w2,w3,w4,w1R,w2b],0x1000000018d000000000000000000000),
([w0,wl,w3C,w2,w3,w4,w1R,w2b],0x100000005f0000000001804f00000000000),
([w0,wl,w1,w3D,w3,w4,w1R,w2b],0x10003800005a00000000018d03800000000000),
([w0,w8b,w1,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w0,wl,w3O,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w0,w1,w68,w2,w4,w1R,w2b,w5E],0x1006060000000019003a0000000001901903a03a00019),
([w0,w1,w8c,w3,w4,w69,w1R,w2b],0x100103b003b001000000000000000000000),
([w0,w1,w8c,w3,w4,w1R,w2b],0x103b0103b0000103b0000000003b0000),
([w0,w1,w2,w4,w69,w1R,w2b,w5E],0x10060607c0007c01060000010000002cd00000018e00),
([w0,w1,w2,w3,w2k,w69,w1R,w2b],0x100700018900101e800000000000000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w8d],0x100000701d90000010000010000001000000),
([wp,w1,w1f,w2,w3,w4,w1R,w2b],0x100002803900000000000000000202ce02cd0000),
([wp,w1,w2,w3,w4,w3w,w1R,w2b],0x100000002802ab0000000000001da001b02ab00000),
([w0,w1,w2,w3,w4,w8e,w1R,w2b],0x100018900002801e80000000000001da00000000),
([w0,wp,w1,w2,w3,w4,w3z,w2b],0x1007002801890000000001da001b0300000000000),
([w0,wp,w3C,w2,w3,w4,w1R,w2b],0x10000280390000000000018039900000000000),
([w0,w1,w2,w3,w4,w8f,w1R,w2b],0x1000000000000002b00000000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w8g],0x100000000000000001d800780000000000),
([w0,w1,w5j,wB,w3,w4,w1R,w2b],0x10002f000010000002b000000000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w8h],0x10000000000000000001c0000000000),
([w0,w1,w2,w3,w4,w8i,w1R,w2b],0x10000000000000000000000000000),
([w1,w2,w3,wq,w4,w3w,w1R,w2b],0x1000000001bb00000000000000000001da0),
([w0,w1,w2,w3,wq,w4,w3z,w2b],0x1000001ac0000000000000001da00000000),
([w0,w1,w2,w3,w8j,w4,w1R,w2b],0x10000000000000000000000000000),
([w0,w1,w8k,w2,w3,w4,w1R,w2b],0x1000000001af000200000000000000000),
([w1,w1f,w2,w3,w1j,w4,w1R,w2b],0x1000019b019b580019b03900000000000000001f0000),
([w1,w1f,w2,w3,w4,w1R,w2O,w2b],0x103a0100000019b05800005f0000000000580580000),
([w1,w1f,w2,w3,w4,w1R,w2b,w2P],0x100580000019b000005f000000000000101e000),
([wt,w1f,w2,w3,w4,w1R,w1U,w2b],0x10000000000000000000000100580000),
([w1f,w2,w3,w4,w1R,w1U,w2b],0x10058001005801c90058003ba005800030058000),
([w2e,w1,w1f,w2,w3,w4,w1R,w2b],0x100000000000000000000000301b80000),
([w1,w8k,w1f,w2,w3,w4,w1R,w2b],0x1000000001af0000000020300000000000),
([w1,w8l,w1f,w2,w3,w4,w1R,w2b],0x10000000000000000102ce00000000000),
([w1,w8m,w1f,w2,w3,w4,w1R,w2b],0x10000000000000000030001af000301f0000),
([w1,w1f,wx,w2,w3,w4,w1R,w2b],0x100001039001af00018c0102ce0000000000000000),
([w1,w1f,w2g,w2,w3,w4,w1R,w2b],0x1000000018d0000010000000000000000),
([w1,w1f,w2,w3,w4,wG,w1R,w2b],0x10019b01c9001c90019b01c9000000000000000001f000),
([w1,w1f,w2,w3,w4,w1R,w5g,w2b],0x103a000019b0019b00580000000000000005801f000),
([w1,w1f,w2,w5D,w3,w4,w1R,w2b],0x100004a00002ce00000000000000000000),
([w1,w1f,w2,w3,w4,w1R,w2b,w5E],0x1005819b01c9019b00004a019b019b0000010000019b0019b001c901f02800),
([w1,w1f,w2,w3,w4,w1R,w2i,w2b],0x103a01001000019b05801c900000000000001f0580000),
([w1,w1f,w2,w3,w4,w1R,w2b,w2l],0x1005800001019b000000000100000000101b8000),
([w1,w1f,w2,w3,w4,w1R,w2b,w2o],0x100058000103901c90001af00000000000005801f000),
([w0,w1,w8n,w2,w3,w4,w1R,w2b],0x1000000002cc00000000000000000000),
([w0,w1,w2,w3,w4,w2O,w2b,w2o],0x100000003902d00000000000000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w4d],0x10000000000000000000000000000),
([w1,w8o,w2,w3,w4,w1R,w2b],0x1000001ad0000000000000000),
([w0,w1,w2,w3,w4,w1R,w8p,w2b],0x1000000000390000000000000000000),
([w0,w1,w2,w3,w4,w8p,w2b],0x100000390000000000000000),
([w0,w2,w3,w4,w1R,w1U,w2b,w2P],0x1001c02a0000001f005001c00003bb00000000000),
([w0,w3C,w1,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w0,w1,w8q,w2,w3,w4,w1R,w2b],0x1000000018d000000000000000000000),
([w0,w1,w2,w8r,w3,w4,w1R,w2b],0x10000103900100003bc00000000000000000),
([w0,w1,w2,w8s,w3,w4,w1R,w2b],0x10000000000018d00000000000000000),
([w0,wt,w1,w1J,w3,w4,w1R,w2b],0x10002d02d02d000000001f000102d00000000000),
([w0,w1,w2,w3,w8t,w4,w1R,w2b],0x100000004a000000000000000000000),
([w0,wt,w6A,w2,w3,w4,w1R,w2b],0x100000000000001f0001000000000000),
([w1l,w1,w2,wF,w3,w4,w1R,w2b],0x10000001e90000000000000000000000),
([w1l,w1,w2,w3,w4,wG,w1R,w2b],0x1001a90001a9001a901a9001e9000000000000000000),
([w1l,w1,w2,w3,w4,w1R,w5g,w2b],0x100000000028f0000000000000000000),
([w1l,w1,w2,w5D,w3,w4,w1R,w2b],0x100004a000000000000000000000000),
([w1l,w1,w2,w3,w4,w1R,w2b,w5E],0x10028f1a901a901a900004a001a9000001ab000001901ab00000190019),
([w1l,w1,w2,w3,w4,w1R,w2i,w2b],0x10000001e00028f01a90000000001e000000000),
([w1l,w1,w2,w3,w2k,w4,w1R,w2b],0x1001c800000000000000000000000000),
([w1l,w1,w2,w3,w4,w1R,w2b,w2l],0x1000001c8001a9000000000000000000000),
([w1l,w1,w2,w3,w4,w1R,w2b,w2o],0x100018f00002bc01a900000000000000000000),
([w0,w1,w2,w3,wu,w1r,w1R,w2b],0x100000004f01be0001be0003f00001e0000000000),
([w0,w1,wx,w6e,w3,w4,w1R,w2b],0x10000101be00100001003f000000000000000),
([w0,w1,w2,w3,w4,w1R,w8u,w2b],0x100000000000002ca000000000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w8v],0x100000000000018d0001000000780000000),
([w0,w1,w6e,w2g,w3,w4,w1R,w2b],0x10000000000018d00000000000000000),
([w0,w1,w8w,w6e,w3,w4,w1R,w2b],0x10000101be00100018c0100000000000000000),
([w0,w1,w6e,w3,w8x,w4,w1R,w2b],0x100000000000000018c0000000000000),
([w0,w1,w6e,w3,w4,w1R,w8u,w2b],0x1000000001be000002ca000000000000000),
([w0,w1,w8y,w6e,w3,w4,w1R,w2b],0x1000000018d000000000000000000000),
([w0,w1,w6e,w3,w4,w1R,w2b,w8v],0x100001990000000018d0001019900000780000000),
([w0,w1,w6e,wF,w3,w4,w1R,w2b],0x10000001e90000000000000000000000),
([w0,w1,w6e,w3,w4,wG,w1R,w2b],0x1001bd0001bd001bd01bd001e9000000000000000000),
([w0,w1,w6e,w3,w4,w1R,w5g,w2b],0x10000000001ed0000000000000000000),
([w0,w1,w6e,w5D,w3,w4,w1R,w2b],0x100004a000000000000000000000000),
([w0,w1,w6e,w3,w4,w1R,w2b,w5E],0x1001ed1bd01bd01bd00004a001bd00000100000190000001900),
([w0,w1,w6e,w3,w4,w1R,w2i,w2b],0x10000001e0001ed01bd0000000001e000000000),
([w0,w1,w6e,w3,w2k,w4,w1R,w2b],0x1001c800000000000019900000000000000),
([w0,w1,w6e,w3,w4,w1R,w2b,w2l],0x1000001c8001bd0000000001f000000000000),
([w0,w1,w6e,w3,w4,w1R,w2b,w2o],0x100018f00001be01bd00000000000000000000),
([w0,w1H,w2,w3,w4,wu,w1R,w2b],0x100280001e007c07c000000002000000000000),
([w0,w1,w1J,w3,w4,wu,w1R,w2b],0x100280007c007c07c000000000001f000000000),
([w0,w1,w2,w3,w4,w6f,w1R,w5E],0x102ac39a002ac01df0000003bd000001b000001901b000001900),
([w0,w1,w2,w3,w4,w8z,w1R,w2b],0x10000000000000000000000000000),
([w1,w2,w3,w4,w3w,wu,w1R,w2b],0x10000000000000000000000000000),
([w0,w1,w2,w4,wu,w6I,w1R,w2b],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,wu,w3z,w2b],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w34,w1R,w2b],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w1R,w8A,w2b],0x100000002ac000000000000000000000),
([w0,w1,w2,w3,w4,w8B,w1R,w2b],0x100000002ac000000000000000000000),
([w0,w1,w2,w3,w4,w1U,w6q,w2b],0x100000000028900002ad00002cc00000000000),
([w0,w1,wB,w6g,w3,w4,w1R,w2b],0x1000400000402b00202ad0000000000000000),
([w0,w1,w2,w3,w4,w8C,w1R,w2b],0x1000000000000002b00000000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w8D],0x1001cc0000001ba000002ad0001cc000000000000),
([w0,w1,w2,w1Z,w2k,w4,w1R,w2b],0x100700018900000000000000000000000),
([w0,w1,w2,w1Z,w4,w1R,w2b,w2l],0x1006000701d904e000000000300001c001c000000),
([w0,w1,w2,w3,w4,w1R,w2b,w8E],0x10000000000000000000000000000),
([w1,w2,w3,w4,w3w,w1R,w1U,w2b],0x100000000000000000000000028c0000),
([w0,w1,w2,w3,w4,w1U,w3z,w2b],0x10000000000000000028c00000000000),
([w0,w3C,w2,w3,w4,w1R,w1U,w2b],0x100000000000000001c000000000000),
([w0,w1,w2,w3,w4,w1R,w8F,w2b],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w1R,w8G,w2b],0x100000000000000000001b8000000000),
([w0,w1,w8H,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w8I,w1,w2,w3,w4,w34,w1R,w2b],0x10000000000000000000000000000),
([w0,w1,w8J,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w0,w1,w2,w3,w34,w1R,w2i,w2b],0x10000001e00039b05000000000000000000),
([w0,w1,w2,w3,w4,w1R,w4z,w2b],0x10000000000000000000000000000),
([w0,w1,w8K,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w36,w2i,w2b],0x100000000028903e000000000000000000),
([w0,w1,w2,w8L,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w0,w1,w2,w8M,w3,w4,w1R,w2b],0x1000000000000000018000000000000),
([w0,w1,w2,w3,w8N,w4,w1R,w2b],0x10000000000000000000000000000),
([w0,w1H,w2e,w2,w3,w4,w1R,w2b],0x100003e03900000003e000018000000000000),
([w0,w2e,w1,w1J,w3,w4,w1R,w2b],0x10003e03e03e000000180000003e00000000000),
([w0,w1,w2,w3,w4,w1R,w5C,w6m],0x100000000000000002a2000000000000),
([w0,w1,w2,w3,w4,w1R,w5C,w3c],0x100000018b00000039d02f80001800000039c000000),
([w0,w1,wB,w6k,w3,w4,w1R,w2b],0x10003800000202b0039d200000000000000000),
([w0,w1,wB,w2,w3,w1R,w2i,w2b,w5C],0x10010000000003800000018b0000000000000000000),
([w0,w1,w2,w3,w4,w8O,w1R,w2b],0x1000000000000002b00000000000000),
([w0,w1,w2,w3,w4,w1R,w8P,w2b],0x101cc01cc000020020001cc000200000000000000),
([w0,w1,w1J,w3,w4,w1R,w2b,w5C],0x1003b00005e005e05e000000001800000000000),
([w0,w1,w2,w3,w4,w8Q,w1R,w2b],0x1005e05e00005e05e0000000018000000000000),
([w0,w6A,w2,w3,w4,w1R,w2b,w5C],0x10002da000000000590000000000000000),
([w0,w1,w2,w3,w4,w1R,w8R,w2b],0x10029c0070000039e000001002a02c02c01f0000100000),
([w1,w2,w3,w4,w3w,w1R,w2b,w5C],0x10000000000000000000000000000),
([w0,w1,w2,w4,w6I,w1R,w2b,w5C],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w3z,w2b,w5C],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w2P],0x10000000000005f0000001c0000000000),
([w1,w2,w3,w4,w8S,w1R,w2b],0x1010000001010001f801f8000000000),
([w0,w1,w2,w3,w4,w1R,w8T,w2b],0x100000000039e0000000000000000000),
([w0,w8U,w1,w2,w3,w4,w1R,w2b],0x1000030005f00000000002f900000000000),
([w0,w1,w2,w1n,w4,w1R,w2b,w5E],0x1006000001ab00000000000003000000003a),
([w0,w8V,w1,w2,w3,w4,w1R,w2b],0x1000038039005f0000001e000201ee00000000000),
([w0,w1,w1J,w3,w4,w1r,w1R,w2b],0x100103b003b002fa0000100000000000000000),
([w0,w1,w2,w4,w1r,w1R,w2b,w5E],0x10060602fa0007006000002fa02b00003804f00000000),
([w0,w1,w2,w3,w4,w1R,w2b,w8W],0x10000001d90000010000010000001000000),
([w0,w8X,w1,w2,w3,w4,w1R,w2b],0x1000000000002a20001da0001fe00000000000),
([w0,w1,w2,w3,w2k,w4,w1R,w6m],0x10000018900000000000000000000000),
([w0,w1,wB,w1J,w3,w4,w1R,w2b],0x10003b02f0000000103b0000000000000000),
([w0,w1,wx,w3,w4,w1R,w2b,w3c],0x100005a0702fb02ae0104e004e0002b00000004e01000000),
([w0,w1,wx,wB,w4,w1R,w2b,w5E],0x1003b03b02f0103b02ae010000002b02f0000000000000),
([w0,w1,wx,wB,w3,w2k,w1R,w2b],0x10002be0101e80070000003f000000000000000),
([w1,wx,w2,w3,w4,w3w,w1R,w2b],0x10000000102ab0001fd000018c01000000000000),
([w0,wx,w2,w3,w4,w6G,w1R,w2b],0x10000000102af00028d000018c01000000000000),
([w0,w1,w2,w3,w4,w8Y,w1R,w2b],0x10000000101e800028e0003f018c0000000000000),
([w0,w1,wx,w2,w3,w4,w3z,w2b],0x10070010189001cd00018c0100000000000000000),
([w0,w1,wx,w3D,w3,w4,w1R,w2b],0x10002bf0104e005a000018d00000000000000000),
([w0,w8Z,w1,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w0,w90,w1,w2,w3,w4,w1R,w2b],0x100000000000029c00001000000000000),
([w0,w1,w2,w3,w4,w6q,w2b,w2o],0x1000000028902f00000000000000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w91],0x10000000000000000000000000000),
([w1,w2,w92,w3,w4,w1R,w2b],0x1000001ad0000000000000000),
([w0,w1,w2,w3,w4,w1R,w93,w2b],0x10000000001ac0000000000000000000),
([w0,w1,w2,w3,w4,w93,w2b],0x1000001ac0000000000000000),
([w94,w1,w2,w3,w4,w1R,w2b,w3c],0x10000070010000000010039c000020000000),
([w0,w95,w1,w2,w3,w4,w1R,w2b],0x100000000000180301f000000000000000),
([w0,w1,w2,w3,w1R,w2i,w2b,w3c],0x100407000050002fc000002fb0018b000018b0000000),
([w0,w1,wB,w6B,w3,w4,w1R,w2b],0x10002f0000002b00100000000000000000),
([w0,w1,wB,w2,w3,w2i,w2b,w2o],0x100029c028902f000003b00005000000200000000),
([w0,w1,wB,w2,w3,w1R,w3o,w2b],0x10029c000039f00002be0704000000004f00000000),
([w0,w1,wB,w2,w3,w1R,w3z,w2b],0x100000039f0001cd02be00000000004f00000000),
([w0,w1,wB,w2,w3,w3z,w2b],0x1001019f001cd00700000000000000),
([w0,w96,w1,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w0,w97,w1,w2,w3,w4,w1R,w2b],0x1000000018d000000000000000000000),
([w0,w1,w2,w3,w3j,w1R,w2i,w2b],0x10000001e0002fc05000000000000000000),
([w0,w1,w2,w3,w4,w1R,w98,w2b],0x10000000000000000000000000000),
([w0,w99,w1,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w6v,w2i,w2b],0x100000000028905c000000000000000000),
([w0,w1,w1J,w2g,w3,w4,w1R,w2b],0x10005c05c00005c00018d00000000000000000),
([w0,w9a,w1,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w0,w9b,w1,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w3A,w1,w2,wF,w3,w4,w1R,w2b],0x100000070000000000000000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w9c],0x100001000000005f00005e01805e02000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w9d],0x100004e002b8000002fd018d04e04e04e0100000201000004e0),
([w9e,w0,w1,w1J,w3,w4,w1R,w2b],0x10005d05d05d0000000000005d0002b0005d00000),
([w0,w1,w1J,w9f,w3,w4,w1R,w2b],0x10002cf02cf02cf0002cf0002dd00000000000000002b0),
([w0,w86,w1,w1J,w3,w4,w1R,w2b],0x1000290290290018b0000000018c02802900000000000),
([w0,w1,w1J,w9g,w3,w4,w1R,w2b],0x10002fe02fe02fe000000000000000018c0000000),
([w0,w1,w9h,w1J,w3,w4,w1R,w2b],0x10005c05c05c0018d000005c0000000000000000),
([w0,w1,w1J,w3,w4,w1R,w2b,w9d],0x1002b8001002b8002fd02b800018d02b80102fd010000018b01000002dd0),
([w0,w1,w1J,w3,w2k,w4,w1R,w2b],0x100702e002e002e02e00000000000000000000),
([w0,w1,w1J,w3,w4,w1R,w2b,w2l],0x1003b000706b004806b001000000000001000000),
([w1,w2,w3,w4,w3w,wG,w1R,w2b],0x10019c00000019c00019c019c0000000000000000),
([w0,w2,w3,w4,w6G,wG,w1R,w2b],0x1001aa0000001aa0001aa01aa0000000000000000),
([w0,w1,w2,w3,w4,wG,w3z,w2b],0x1002e00702e002e0100000000000000000000),
([w3A,w1,w2,w3,w4,wG,w1R,w2b],0x1006c0006c006c06c007000000000000000000),
([w1,w2,w3,w4,w3w,w1R,w5g,w2b],0x100000000000001bb000000000000000),
([w0,w2,w3,w4,w6G,w1R,w5g,w2b],0x100000000000001ff000000000000000),
([w0,w1,w2,w3,w4,w5g,w3z,w2b],0x1000000001cb00000000000000000000),
([w3A,w1,w2,w3,w4,w1R,w5g,w2b],0x10000000001db0000000000000000000),
([w0,w9i,w1,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w0,w9j,w1,w2,w3,w4,w1R,w2b],0x100004a000000000000000000000000),
([w3A,w1,w2,w5D,w3,w4,w1R,w2b],0x100004a000000000000000000000000),
([w0,w1,w2,w3,w4,w9k,w1R,w2b],0x10010007c000000000000001f000000000),
([w0,w1,w2,w3,w4,w9l,w1R,w2b],0x1004e0003be0000004e0002b00000000000000),
([w1,w2,w3,w4,w3w,w1R,w2b,w5E],0x1001bb19c019c000019c00000003a019c0029e00001000000280),
([w0,w2,w3,w4,w6G,w1R,w2b,w5E],0x1001ff1aa01aa00001aa00000001901aa002af00001000000190),
([w0,w1,w2,w3,w4,w3z,w2b,w5E],0x100692e02e02e07b000002e0019f0010100000280000003a00),
([w3A,w1,w2,w3,w4,w1R,w2b,w5E],0x1001db6c06c06c00004a006c000001ab0000019001900001900),
([w0,w9m,w2,w3,w4,w1R,w2i,w2b],0x10000001e00028b018a0000000002c002c0000000),
([w6D,w1,w2,w3,w4,w1R,w2q,w2b],0x10000001e0003a803f0000000000000000002c),
([w0,w1,w2,w3,w4,w1R,w2i,w3V],0x10000001e0038e02ee029b00000001d000000000003),
([w1,w4K,w2,w3,w4,w1R,w2i,w2b],0x103a01001001e001c905801c90000100000300001f05801f000),
([w3n,w1,w4K,w2,w3,w4,w1R,w2b],0x1000000000000000000000005800000),
([w1,w4K,w2,w3,w4,w1R,w2b],0x10580105801c9058005f0580000000005801f000),
([w0,w1,w2,w3,w4,w1R,w2b,w4L],0x10000000000000000000000000000),
([w9n,w1,w2,w3,w4,w1R,w2i,w2b],0x10000001e00028f01a9000000000000000000),
([w0,w1,w9o,w3,w4,w1R,w2i,w2b],0x10000001e0001ed01bd000000000000000000),
([w0,w1,w2,w3,w4,w1R,w2i,w9p],0x10000001e00039a02ac000000000000000000),
([w0,w1,w2,w3,w4,w1R,w2b,w9q],0x10000000000000002fb00000020000000),
([w1,w2,w3,w4,w3w,w1R,w2i,w2b],0x100000000000001bb0019c0000000000000),
([w0,w2,w3,w4,w6G,w1R,w2i,w2b],0x100000000000001ff001aa0000000000000),
([w0,w1,w2,w3,w4,w3z,w2i,w2b],0x100000000028902e000000000000000000),
([w3A,w1,w2,w3,w4,w1R,w2i,w2b],0x107b000004c0001db06c0000000002c000000000),
([w3A,w1,w2,w3,w1R,w2i,w2b,w2l],0x1001db0704c0006c0001db0000003000000000000),
([w0,w1,w3D,w2,w3,w1R,w2i,w2b],0x10000002fc00002bf000050000003800000000),
([w0,w1,w2,w3,w2i,w2b,w2l,w2o],0x101e0000001d90506b0000000000000000000),
([w0,w1,w2,w3,w4,w3z,w2b,w2o],0x1000000018902e00000000000000000000),
([w0,w1,w2,w3,w4,w3z,w2b],0x1000001890000000000000000),
([w1,w2,w3,w4,w1R,w2i,w4M,w2b],0x100000000001e0002ab01bb019c0000000001d0000),
([w0,w2,w3,w4,w1R,w2i,w9r,w2b],0x10002c00000001e00001ff01aa0000000000000),
([w1,w2,w3,w4,w1R,w4M,w2b],0x10000000001bb019c000002ab000001d01d),
([w4Q,w1,w2,w3,w4,w1R,w2i,w2b],0x107b000001e0001db06c000000000000000000),
([w4Q,w1,w2,w3,w4,w1R,w2b,w3p],0x10000000000000000000000000000),
([w0,w9s,w1,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w0,w1,w9t,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w0,w2,w3,w4,w3w,w6G,w1R,w2b],0x10000000000000000000000000000),
([w0,w1,w3,w4,w3w,w6H,w1R,w2b],0x10000000000000000000000000000),
([w0,w1,w2,w4,w3w,w6I,w1R,w2b],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w3w,w3z,w2b],0x10000000000000000000000000000),
([w0,w9u,w1,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w0,w1,w9v,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w1,w2,w3,w4,w3w,w6G,w1R,w2b],0x10000000000000000000000000000),
([w2,w3,w4,w3w,w6G,w1R,w2b],0x10000000000001ac000000000),
([w1,w3,w4,w3w,w6H,w1R,w2b],0x100000000000029e000000000),
([w1,w2,w3,w4,w3w,w6I,w1R,w2b],0x10001bb00000000019c0000000000000000),
([w1,w2,w4,w3w,w6I,w1R,w2b],0x100019c000000000000000000),
([w1,w2,w3,w4,w3w,w1R,w3z,w2b],0x100000000000029e01bb000000000000000),
([w1,w2,w3,w4,w3w,w3z,w2b],0x1000000001ac0000000000000),
([w9u,w1,w2,w3,w4,w3w,w1R,w2b],0x10000000000000000000000000000),
([w1,w9v,w2,w3,w4,w3w,w1R,w2b],0x10000000000000000000000000000),
([w1,w2,w9w,w3,w4,w3w,w1R,w2b],0x10000000000000000000000000000),
([w1,w2,w3,w4,w3w,w1R,w2b,w2l],0x10000000000019c00000000000000000),
([w1,w2,w3,w4,w3w,w1R,w2b,w2o],0x10000000000029e019c0000000000000000),
([w0,w1,w3,w4,w6G,w6H,w1R,w2b],0x10000000000000000000000000000),
([w0,w1,w2,w4,w6G,w6I,w1R,w2b],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w6G,w3z,w2b],0x10000000000000000000000000000),
([w0,w3,w4,w6G,w6H,w1R,w2b],0x10000000000002af000000000),
([w0,w2,w3,w4,w6G,w6I,w1R,w2b],0x10001ff0000000001aa0000000000000000),
([w0,w2,w4,w6G,w6I,w1R,w2b],0x10001aa000000000000000000),
([w0,w2,w3,w4,w6G,w1R,w3z,w2b],0x10000000000002af01ff000000000000000),
([w0,w2,w3,w4,w6G,w3z,w2b],0x1000000001ac0000000000000),
([w0,w2,w3,w4,w6G,w1R,w2b,w2l],0x1000000000001aa00000000000000000),
([w0,w2,w3,w4,w6G,w1R,w2b,w2o],0x1000000000002af01aa0000000000000000),
([w0,w1,w3,w4,w6H,w6I,w1R,w2b],0x100040000000001e80000000000000000),
([w0,w1,w4,w6H,w6I,w1R,w2b],0x10001ac000000000000000000),
([w0,w1,w3,w4,w6H,w1R,w3z,w2b],0x1000000000000019f000000000000000),
([w0,w1,w3,w4,w6H,w3z,w2b],0x10000000019f0000000000000),
([w0,w1,w2,w3,w4,w6I,w3z,w2b],0x1000690700001ac00000000000000000000),
([w0,w1,w2,w4,w6I,w1R,w3z,w2b],0x1000002e02e07000000000000000000000),
([w0,w1,w2,w4,w6I,w3z,w2b],0x10001ac0700000000000000000),
([w0,w1,w2,w4,w6I,w1R,w2b,w2l],0x10000000000000000000000000000),
([w0,w9x,w1,w2,w3,w4,w1R,w2b],0x100000000000028c0000000000000000),
([w0,w1,w9y,w2,w3,w4,w1R,w2b],0x1000000002ad00000000000000000000),
([w9z,w0,w1,w2,w3,w4,w3z,w2b],0x1000000000000000002a900000000000),
([w0,w1,w2,w3,w4,w3z,w9A,w2b],0x10000000000000000000000002a90000),
([w0,w9x,w1,w2,w3,w4,w3z,w2b],0x100000000000028c0000000000000000),
([w0,w1,w2,w3,w4,w3z,w9B,w2b],0x100000000000000000028c0000000000),
([w0,w1,w9y,w2,w3,w4,w3z,w2b],0x1000000002ad00000000000000000000),
([w0,w1,w2,w9C,w3,w4,w3z,w2b],0x101890706001cb19f0106919f006919f000019f019f01cd19f000019f019f00000019f00),
([w0,w1,w2,w3,w4,w3z,w9D,w2b],0x10000000001cb19f0000000000000000000),
([w0,w1,w2,w3,w4,w3z,w2b,w2l],0x100000002e07b007000000000000000000),
([w3A,w1,w2,w3,w2k,w4,w1R,w2b],0x100700000000000000000000000000),
([w3A,w1,w2,w3,w4,w1R,w2b,w2t],0x100000700000000000000000000000),
([w3A,w3C,w1,w2,w3,w4,w1R,w2b],0x1000300000000000001c000000000000),
([w3A,w1,w3D,w2,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w3A,w1,w2,w6K,w3,w4,w1R,w2b],0x10000000000000000000000000000),
([w3A,w1,w2,w3,w4,w1R,w2b,w6L],0x1001db6c000706c000006c000006c000000000000),
([w3A,w1,w2,w3,w4,w1R,w2b,w3p],0x10000000000000000000000000000),
([w3A,w1,w2,w3,w4,w1R,w2b,w2l],0x1000007006c000000000000000000000),
([w3A,w1,w2,w3,w4,w1R,w2b,w2o],0x100029c00002bc06c00000000000000000000),
([w0,w1,w2,w3,w4,w1R,w4U,w2b],0x10000000000000000000000000000),
([w9E,w1,w2,w3,w4,w1R,w2b,w2l],0x1000007001000000000000000000000),
([w0,w1,w9F,w3,w4,w1R,w2b,w2l],0x10000070010000000001f000000000000),
([w0,w1,w2,w3,w4,w1R,w9G,w2b],0x10000000000000000000000000000),
([w9H,w1,w2,w3,w4,w1R,w2b,w2l],0x100000700000000000000000000000),
([w0,w9I,w2,w3,w4,w1R,w2b,w2l],0x100399000706b000000000010000001000000),
([w0,w1,w9J,w3,w4,w1R,w2b,w2l],0x1002bf000706b000001000000000001000000),
([w4Q,w1,w2,w3,w4,w1R,w2b,w2l],0x1000007006c000000000000000000000),
([w0,w1,w2,w3,w4,w4Y,w1R,w2b],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w9K,w1R,w2b],0x10000000000000000000000000000),
([w4Q,w1,w2,w3,w4,w1R,w2b,w2o],0x100029c00002bc06c00000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b19_P b19_d 900 p.2 b19_d)
noncomputable def b19_D7 : List StD := ([
([w1,w2,w3,w4,w9L,w1R,w2b],0x1000000000000000000000),
([w0,w1,w1J,w3,w5F,w1R,w2b],0x10001de01de01de000000000000000018),
([w1,w5I,w3,w4,wi,w1R,w2b,w5E],0x1001ad00029d0000000000000000000018000),
([w1,w5I,w3,w4,w2s,w1R,w2b],0x1000301df00029d00000000000000),
([w1,w2,w3,w4,w1R,w1S,w2b,w6Y],0x10002bb0000000000000018d00000000000),
([w1,w5I,w2,w3,w4,w1R,w2A,w2b],0x100000000000000002bb000000000000),
([w1,w5I,w3,w4,w1R,w1S,w2b,w6Y],0x10038902bb0000000000000018d0000000180000),
([w1,w5I,w3,w4,w1R,w2A,w2b],0x1002da00030000002bb0000000000),
([w0,w1,wx,w3,w4,w1R,w2b,w6Y],0x10000000029900000000000000000003a0),
([w0,w1,w2,w3,w4,w1R,w6Y,w5E],0x10000000000000002990000000000000),
([w0,w1,w5I,wx,w4,w1R,w2b,w5E],0x1003890000000000299000000000000003a0018),
([w0,w1,w5I,wB,w3,w1R,w2i,w2b],0x100000000000002000000000000000),
([w0,w1,w5I,w3,w4,w1R,w9M],0x10000000000000000019a000018),
([w0,w1,w6Z,w3,w4,w1R,w2b,w6Y],0x10000000029900000000000000000003a018),
([w0,w1,w6Z,w5I,w4,w1R,w2b,w5E],0x10019a00000029900000000000000000003a018),
([w0,w1,w5I,w9N,w4,w1R,w2b],0x10004b000004b000000000000018),
([w0,w1,w5I,w3,w4,w9O,w2b],0x100000000000000000000018),
([w0,w1,w5I,w3,w4,w1R,w9P],0x1000000002000000000000018),
([w0,w1,w71,w5I,w3,w1R,w2i,w2b],0x10000000002000004b0000000000000018),
([w0,w1,w5I,w9Q,w4,w1R,w2b],0x10002019a0002002019a002db02db0002db019a02019a00183ac),
([w0,w1,w5I,w3,w4,w1R,w6Y,w5E],0x1000000000000000299000000000000018),
([w0,w1,w5I,w3,w9R,w1R,w2b],0x1000000002000000003ad0000018),
([w0,w1,w9S,w3,w4,w1R,w2b],0x10004b04b04b0000000000004b000018),
([w0,w6A,w5I,w3,w4,w1R,w2b],0x1000000000000000001d0000),
([w0,w1,w3,w4,w9T,w1R,w2b],0x100000000000000000000018),
([w0,w1,w5I,w4,w6I,w1R,w2b],0x100000000000000000000018),
([w0,w1,w5I,w3,w4,w3z,w2b],0x100000000000000000000018),
([w1,w2,w3,w4,w9U,w1R,w2b],0x10000000100000000000000),
([w1,w2,w3,w4,w1R,w2A,w5M],0x1000000000000000000000),
([w0,w1,w1J,w3,w4,w1R,w2b,w5M],0x1000000001a800000000000000000000),
([w9,w1,w2,w3,w4,w1R,w3V],0x1000000000000000000000),
([w0,w1,w2,w3,w4,w9V,w2b],0x100002902bc005f00000000000000),
([w0,w1,w9W,w3,w4,w1R,w2b],0x1000000000000000000000),
([w5R,w2,w3,w4,w1R,w2q,w2b],0x100000000003f000000000002c),
([w5R,w2,w3,w4,w2s,w1R,w2b],0x100001c800018e0003f00000000000),
([w5R,w2,w3,w4,w1R,w2A,w2b],0x1000003f0000000000000000),
([w0,w5R,w1J,w3,w4,w1R,w2b],0x100018a018a018a00000000000018a03f000),
([w1,w2,w3,w4,w9X,w1R,w2b],0x1000000000000000000000),
([w1,w2,w3,w4,w1R,w9Y,w2b],0x1000000000000000000000),
([wh,w1,w2,w3,w4,w1R,w3V],0x10000003f000000000000000),
([w0,w1,w2,w3,w4,w9Z,w2b],0x1000000000000000000000),
([w0,w1,w1J,w3,w4,w2s,w1R,w2b],0x100000002bd00000038a000000000590003f000),
([w1,w2,w3,w64,w5Z,w1R,w2b],0x1000000000000000000000),
([w0,w1,wa0,w3,w4,w1R,w2b],0x10002dc02dc02dc000000000002a7f00000),
([w0,w1,w1J,w3,w64,w1R,w2b],0x10001cf01cf01cf000000000007f01cf0000),
([w7X,w2,w3,w4,w1R,w1U,w2b],0x1000000000000000000000),
([w0,w2,w3,w4,w1R,w1U,w80],0x1000000000000000000000),
([w0,w1,wB,w3,w67,w2i,w2b],0x106e0000028938018b00000000000000),
([w0,w2,w3,w4,wa1,w1R,w2b],0x10000000100000000000000),
([w0,wl,w8M,w3,w4,w1R,w2b],0x1000000000000000000000),
([w0,wl,w1,wB,w3,w3z,w2b],0x100007000000006e000000000),
([w0,w1,w2,w3,w4,wa2,w2b],0x1000029039005f00000000000000),
([w0,w1,w2,w3,w4,w1R,wa3],0x1000000000000000000000),
([w0,w1,w8c,w4,w1R,w2b,w5E],0x1003b03b01bd0103b000000000000000),
([w0,w1,w8c,w3,w2k,w1R,w2b],0x10002be0101e80000000000000000),
([w1,w2,w3,w3w,w69,w1R,w2b],0x100000001029e0000000000000),
([w0,w1,w2,w3,w69,w3z,w2b],0x1007001019f0000000000000000),
([w0,w1,wa4,w3,w4,w1R,w2b],0x10002bf000000000000000000),
([w1,w1f,w2,wa5,w4,w1R,w2b],0x1000000000000000000000),
([w1,w1f,w1J,w3,w4,w1R,w2b],0x10001c9019b01c900000000000001f000),
([w6A,w1f,w2,w3,w4,w1R,w2b],0x10000000000000000001f000),
([w1l,w1H,w2,w3,w4,w1R,w2b],0x10001e01a901a90000000000000000),
([w1l,w1,w1J,w3,w4,w1R,w2b],0x10001a901a901a90000000000000000),
([w1l,w1,w2,w4,w6I,w1R,w2b],0x1000000000000000000000),
([w1l,w1,w2,w3,w4,w3z,w2b],0x1000000000000000000000),
([w0,w1,w6e,w3,wa6,w1R,w2b],0x10000101be00100000000000000),
([w0,w1,w6e,wa7,w4,w1R,w2b],0x10000001be000000000000000),
([w1,w6e,w3,w4,w3w,w1R,w2b],0x1000000000000000000000),
([w0,w1,w6e,w4,w6I,w1R,w2b],0x1000000000000000000000),
([w0,w1,w6e,w3,w4,w3z,w2b],0x1000000000000000000000),
([w1,w2,w1Z,w4,w3w,w1R,w2b],0x1000000000000000000000),
([w0,w1,w2,w4,wa8,w1R,w2b],0x1000000000000000000000),
([w0,w1,w2,w1Z,w4,w3z,w2b],0x1000000000000000000000),
([w0,w3C,w2,w1Z,w4,w1R,w2b],0x1000000000000000000000),
([w0,wa9,w2,w3,w4,w1R,w2b],0x1000000000000000000000),
([w1,w2,w3,w4,w3w,w1R,w6m],0x1000000000000000000000),
([w0,w2,w3,w4,w6G,w1R,w6m],0x1000000000000000000000),
([w0,w1,w2,w3,w4,w3z,w6m],0x1000000000000000000000),
([w0,w1,wx,wB,w3,w3z,w2b],0x1001019f0700000000000000000),
([w0,waa,w2,w3,w4,w1R,w2b],0x1000000000000000000000),
([w0,w1,w1J,w3,w4,w1R,w2b,wab],0x1000000001a800000000000000000000),
([w0,w1,w1J,w3,w4,w1R,wab],0x10001a801a801a80000000000001a80002b0),
([w0,wac,w1J,w3,w4,w1R,w2b],0x10002de02de02de002dd00000000000002b0),
([w1,wad,w1J,w3,w4,w1R,w2b],0x10002df02df02df0018b00000000000000),
([w0,w1,w1J,w3,w4,wa2,w2b],0x1000380290380018b00000000000000),
([w0,w1,w1J,w3,w4,w1R,wa3],0x10001ba01ba01ba0000000000000000),
([wae,w1,w1J,w3,w4,w1R,w2b],0x10002e802e802e8000000000018c000000),
([w1,w1J,waf,w3,w4,w1R,w2b],0x10002e902e902e900000018d0000000000),
([wag,w1,w1J,w3,w4,w1R,w2b],0x10002ea02ea02ea0000000000000000),
([w0,waa,w1J,w3,w4,w1R,w2b],0x10002eb02eb02eb0000000000000000),
([w1,w1J,w3,w4,w3w,w1R,w2b],0x10000019c0019c019c0000000000000),
([w0,w1J,w3,w4,w6G,w1R,w2b],0x1000001aa001aa01aa0000000000000),
([w0,w1,w1J,w3,w4,w3z,w2b],0x100702e02e010000000000000000),
([w3A,w1,w1J,w3,w4,w1R,w2b],0x10006c06c06c0000000000000000),
([w0,w1,wah,w3,w4,w1R,w2b],0x10001bd000000000000000000),
([w9m,w2,w3,w4,w1R,w2q,w2b],0x100000000038b03f0000000003f002c),
([w6D,w1,w2,w3,w4,w1R,w3V],0x10000038803f000000000000000),
([w3A,w1,w2,w4,w6I,w1R,w2b],0x1000000000000000000000),
([w0,wai,w2,w3,w4,w3z,w2b],0x1000000000000000000000),
([w1,waj,w2,w3,w4,w3z,w2b],0x1000000000000000000000),
([w0,w1,w2,wak,w4,w3z,w2b],0x1000000000000000000000),
([w1,w2,w3,wal,w4,w3z,w2b],0x10070000000000000000000),
([w0,w2,w3,wam,w4,w3z,w2b],0x1000000000000000000000),
([w3A,w1,w2,w3,w4,w3z,w2b],0x1000000000000000000000),
([w3A,w9I,w2,w3,w4,w1R,w2b],0x10006c000000000000000000),
([w3A,w1,w9J,w3,w4,w1R,w2b],0x10006c000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b19_P b19_d 900 p.2 b19_d)
noncomputable def b19_D6 : List StD := ([
([w0,w1,w5I,w3,w1R,w2i,w9P],0x1000000000200000000000018),
([w5R,w2,w3,w4,w1R,w3V],0x10000003f000000000),
([w0,w1,w8c,w3,w3z,w2b],0x1001019f000000000000),
([w9m,w2,w3,w4,w1R,w3V],0x10000038803f000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b19_P b19_d 900 p.2 b19_d)
def b19_D5 : List StD := []
theorem b19_I5 : LevelN false b19_T 5 b19_D5 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b19_C6x0 : levelOK false b19_T b19_t 5 (b19_D5.map Prod.fst) ((b19_D6.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_I6 : LevelN false b19_T 6 b19_D6 := levelStep b19_B b19_W b19_I5 (chunks 16 b19_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b19_C6x0
  ))
set_option maxRecDepth 100000 in
theorem b19_C7x0 : levelOK false b19_T b19_t 6 (b19_D6.map Prod.fst) ((b19_D7.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C7x1 : levelOK false b19_T b19_t 6 (b19_D6.map Prod.fst) ((b19_D7.drop (1*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C7x2 : levelOK false b19_T b19_t 6 (b19_D6.map Prod.fst) ((b19_D7.drop (2*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C7x3 : levelOK false b19_T b19_t 6 (b19_D6.map Prod.fst) ((b19_D7.drop (3*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C7x4 : levelOK false b19_T b19_t 6 (b19_D6.map Prod.fst) ((b19_D7.drop (4*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C7x5 : levelOK false b19_T b19_t 6 (b19_D6.map Prod.fst) ((b19_D7.drop (5*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C7x6 : levelOK false b19_T b19_t 6 (b19_D6.map Prod.fst) ((b19_D7.drop (6*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_I7 : LevelN false b19_T 7 b19_D7 := levelStep b19_B b19_W b19_I6 (chunks 16 b19_D7 7 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b19_C7x0
  · exact b19_C7x1
  · exact b19_C7x2
  · exact b19_C7x3
  · exact b19_C7x4
  · exact b19_C7x5
  · exact b19_C7x6
  ))
set_option maxRecDepth 100000 in
theorem b19_C8x0 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C8x1 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (1*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C8x2 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (2*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C8x3 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (3*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C8x4 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (4*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C8x5 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (5*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C8x6 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (6*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C8x7 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (7*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C8x8 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (8*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C8x9 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (9*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C8x10 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (10*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C8x11 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (11*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C8x12 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (12*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C8x13 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (13*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C8x14 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (14*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C8x15 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (15*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C8x16 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (16*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C8x17 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (17*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C8x18 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (18*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C8x19 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (19*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C8x20 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (20*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C8x21 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (21*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C8x22 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (22*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C8x23 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (23*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C8x24 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (24*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C8x25 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (25*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C8x26 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (26*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C8x27 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (27*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C8x28 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (28*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C8x29 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (29*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C8x30 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (30*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C8x31 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (31*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C8x32 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (32*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C8x33 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (33*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_I8 : LevelN false b19_T 8 b19_D8 := levelStep b19_B b19_W b19_I7 (chunks 16 b19_D8 34 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b19_C8x0
  · exact b19_C8x1
  · exact b19_C8x2
  · exact b19_C8x3
  · exact b19_C8x4
  · exact b19_C8x5
  · exact b19_C8x6
  · exact b19_C8x7
  · exact b19_C8x8
  · exact b19_C8x9
  · exact b19_C8x10
  · exact b19_C8x11
  · exact b19_C8x12
  · exact b19_C8x13
  · exact b19_C8x14
  · exact b19_C8x15
  · exact b19_C8x16
  · exact b19_C8x17
  · exact b19_C8x18
  · exact b19_C8x19
  · exact b19_C8x20
  · exact b19_C8x21
  · exact b19_C8x22
  · exact b19_C8x23
  · exact b19_C8x24
  · exact b19_C8x25
  · exact b19_C8x26
  · exact b19_C8x27
  · exact b19_C8x28
  · exact b19_C8x29
  · exact b19_C8x30
  · exact b19_C8x31
  · exact b19_C8x32
  · exact b19_C8x33
  ))
set_option maxRecDepth 100000 in
theorem b19_C9x0 : levelOK false b19_T b19_t 8 (b19_D8.map Prod.fst) ((b19_D9.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C9x1 : levelOK false b19_T b19_t 8 (b19_D8.map Prod.fst) ((b19_D9.drop (1*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C9x2 : levelOK false b19_T b19_t 8 (b19_D8.map Prod.fst) ((b19_D9.drop (2*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C9x3 : levelOK false b19_T b19_t 8 (b19_D8.map Prod.fst) ((b19_D9.drop (3*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C9x4 : levelOK false b19_T b19_t 8 (b19_D8.map Prod.fst) ((b19_D9.drop (4*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C9x5 : levelOK false b19_T b19_t 8 (b19_D8.map Prod.fst) ((b19_D9.drop (5*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C9x6 : levelOK false b19_T b19_t 8 (b19_D8.map Prod.fst) ((b19_D9.drop (6*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C9x7 : levelOK false b19_T b19_t 8 (b19_D8.map Prod.fst) ((b19_D9.drop (7*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C9x8 : levelOK false b19_T b19_t 8 (b19_D8.map Prod.fst) ((b19_D9.drop (8*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C9x9 : levelOK false b19_T b19_t 8 (b19_D8.map Prod.fst) ((b19_D9.drop (9*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C9x10 : levelOK false b19_T b19_t 8 (b19_D8.map Prod.fst) ((b19_D9.drop (10*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C9x11 : levelOK false b19_T b19_t 8 (b19_D8.map Prod.fst) ((b19_D9.drop (11*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C9x12 : levelOK false b19_T b19_t 8 (b19_D8.map Prod.fst) ((b19_D9.drop (12*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C9x13 : levelOK false b19_T b19_t 8 (b19_D8.map Prod.fst) ((b19_D9.drop (13*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C9x14 : levelOK false b19_T b19_t 8 (b19_D8.map Prod.fst) ((b19_D9.drop (14*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C9x15 : levelOK false b19_T b19_t 8 (b19_D8.map Prod.fst) ((b19_D9.drop (15*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C9x16 : levelOK false b19_T b19_t 8 (b19_D8.map Prod.fst) ((b19_D9.drop (16*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C9x17 : levelOK false b19_T b19_t 8 (b19_D8.map Prod.fst) ((b19_D9.drop (17*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C9x18 : levelOK false b19_T b19_t 8 (b19_D8.map Prod.fst) ((b19_D9.drop (18*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C9x19 : levelOK false b19_T b19_t 8 (b19_D8.map Prod.fst) ((b19_D9.drop (19*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C9x20 : levelOK false b19_T b19_t 8 (b19_D8.map Prod.fst) ((b19_D9.drop (20*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C9x21 : levelOK false b19_T b19_t 8 (b19_D8.map Prod.fst) ((b19_D9.drop (21*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C9x22 : levelOK false b19_T b19_t 8 (b19_D8.map Prod.fst) ((b19_D9.drop (22*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C9x23 : levelOK false b19_T b19_t 8 (b19_D8.map Prod.fst) ((b19_D9.drop (23*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_I9 : LevelN false b19_T 9 b19_D9 := levelStep b19_B b19_W b19_I8 (chunks 16 b19_D9 24 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b19_C9x0
  · exact b19_C9x1
  · exact b19_C9x2
  · exact b19_C9x3
  · exact b19_C9x4
  · exact b19_C9x5
  · exact b19_C9x6
  · exact b19_C9x7
  · exact b19_C9x8
  · exact b19_C9x9
  · exact b19_C9x10
  · exact b19_C9x11
  · exact b19_C9x12
  · exact b19_C9x13
  · exact b19_C9x14
  · exact b19_C9x15
  · exact b19_C9x16
  · exact b19_C9x17
  · exact b19_C9x18
  · exact b19_C9x19
  · exact b19_C9x20
  · exact b19_C9x21
  · exact b19_C9x22
  · exact b19_C9x23
  ))
set_option maxRecDepth 100000 in
theorem b19_C10x0 : levelOK false b19_T b19_t 9 (b19_D9.map Prod.fst) ((b19_D10.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C10x1 : levelOK false b19_T b19_t 9 (b19_D9.map Prod.fst) ((b19_D10.drop (1*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_I10 : LevelN false b19_T 10 b19_D10 := levelStep b19_B b19_W b19_I9 (chunks 16 b19_D10 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b19_C10x0
  · exact b19_C10x1
  ))
set_option maxRecDepth 100000 in
theorem b19_C11x0 : levelOK false b19_T b19_t 10 (b19_D10.map Prod.fst) ((b19_D11.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_I11 : LevelN false b19_T 11 b19_D11 := levelStep b19_B b19_W b19_I10 (chunks 16 b19_D11 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b19_C11x0
  ))
theorem b19_L : LowN false b19_R b19_T 12 := lowSearch b19_B b19_I11 (by decide +kernel)

open PEqualNP.MetaComplexity
def gfun (x : Fin 7 → Bool) : Bool := Nat.testBit b19_T (tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5,6]
def graph : Sig := W b19_T
theorem graph_proper : proper graph := (baseOK_ok b19_B).prop
def sample (r : Row) (i : Fin 7) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 7 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by
  rw [←theList,List.map_ofFn]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem theTable : ∀ r : Row, bit r graph = gfun (sample r) := by unfold gfun; decide +kernel
theorem theEval (C : Circuit) (h : FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates theInputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sampled]
  rfl
theorem fromOut (u : Bool) (C : Circuit) (legal : FanInTwo C)
    (mono : u=false → ∀ g ∈ C.gates, isNot g=false)
    (out : Repr u ((execute C.gates theInputs).map (nrm u)) graph) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u graph k theInputs.toFinset := by
  have b := baseOK_ok b19_B
  unfold Repr at out
  have pg : bit 0 graph = false := by
    change bit 0 (W b19_T) = false
    have := b.plain
    unfold plainWord at this
    simpa using this
  rw [nrm_id pg] at out
  obtain ⟨k,S,hk,run,sub⟩ := extract (u:=u) C.gates theInputs legal mono graph_proper
    (out.resolve_right (fun h => h graph_proper))
  have ns : theInputs.all plainWord = true := b.plainR
  rw [nrm_map ns] at sub
  have eq : S = theInputs.toFinset := by
    ext a
    constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r,s,hd,iso⟩ := b.ess a (List.mem_toFinset.mp ha)
      exact raw_required run theInputs a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem physical (u : Bool) (C : Circuit) (legal : FanInTwo C)
    (mono : u=false → ∀ g ∈ C.gates, isNot g=false)
    (computes : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x)=gfun x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u graph k theInputs.toFinset := by
  have goalEq : (execute C.gates theInputs).getD C.output zero = graph := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let r : Row := ⟨j,hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable r).symm)
  have out := get_rep (u:=u) (execute C.gates theInputs) C.output
  rw [goalEq] at out
  exact fromOut u C legal mono out
theorem physicalN (C : Circuit) (legal : FanInTwo C)
    (computes : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x)=!(gfun x)) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true graph k theInputs.toFinset := by
  have goalEq : (execute C.gates theInputs).getD C.output zero = neg graph := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let r : Row := ⟨j,hj⟩
    refine (theEval C legal C.output r).trans ((computes (sample r)).trans ?_)
    rw [←theTable r]
    exact (bit_neg r graph).symm
  have out := get_rep (u:=true) (execute C.gates theInputs) C.output
  rw [goalEq] at out
  refine fromOut true C legal (by simp) ?_
  unfold Repr at out ⊢
  rwa [nrm_neg] at out
theorem excludes {u : Bool} {L : Nat} (low : LowN u [0,1,2,3,4,5,6] b19_T L) : ∀ k, k < L → ¬Live u graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
def ffun (x : Fin 7 → Bool) : Bool := (340282366920938201538046778009827983360 : ℕ).testBit (tableIndex x)
def wg : List Gate := [⟨GateOp.and, [0, 1]⟩, ⟨GateOp.or, [7, 4]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.and, [1, 2]⟩, ⟨GateOp.or, [10, 5]⟩, ⟨GateOp.and, [9, 2]⟩, ⟨GateOp.and, [12, 4]⟩, ⟨GateOp.or, [13, 6]⟩, ⟨GateOp.and, [3, 11]⟩, ⟨GateOp.or, [8, 5]⟩, ⟨GateOp.and, [16, 14]⟩, ⟨GateOp.or, [15, 17]⟩]
theorem wfits : FanInTwo ⟨wg, 18⟩ := by
  intro g hg
  simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
set_option maxRecDepth 100000 in
theorem weval : ∀ x : Fin 7 → Bool, Circuit.eval ⟨wg, 18⟩ (List.ofFn x) = ffun x := by
  decide +kernel
theorem notmem (g : Gate) (h : isNot g = true) : g.op = GateOp.not := by
  obtain ⟨op, l⟩ := g
  cases op <;> simp_all [isNot]
theorem isNotOf (g : Gate) (h : g.op = GateOp.not) : isNot g = true := by
  simp [isNot, h]
theorem bc_lt (gs : List Gate) (h : ∃ g ∈ gs, g.op = GateOp.not) : gs.countP (fun q => !isNot q) < gs.length := by
  obtain ⟨g, mem, op⟩ := h
  rcases Nat.lt_or_ge (gs.countP (fun q => !isNot q)) gs.length with h | h
  · exact h
  · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length h) g mem
    simp [isNotOf g op] at eq
theorem no_nots (gs : List Gate) (o : ℕ) (hg : FanInTwo ⟨gs, o⟩) (h : ¬ ∃ g ∈ gs, g.op = GateOp.not) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g m
  have k := (hg g m).1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at k
  rcases k with k | k | k
  · exact Or.inl k
  · exact Or.inr k
  · exact absurd ⟨g, m, k⟩ h
theorem mono_low (gs : List Gate) (o : ℕ) (hg : FanInTwo ⟨gs, o⟩) (h : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = gfun x) : 12 ≤ gs.length := by
  obtain ⟨k,hk,run⟩ := physical false ⟨gs, o⟩ hg (fun _ g m => by
    rcases h g m with e | e <;> simp [isNot, e]) he
  have le := List.countP_le_length (p := fun g => !isNot g) (l := gs)
  by_contra! small
  exact excludes b19_L k (lt_of_le_of_lt (hk.trans le) small) run

theorem sameFn : ∀ x : Fin 7 → Bool, ffun x = gfun x := by decide +kernel
theorem lower (gs : List Gate) (o : ℕ) (hg : FanInTwo ⟨gs, o⟩)
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = ffun x) : 12 ≤ gs.length := by
  by_cases hn : ∃ g ∈ gs, g.op = GateOp.not
  · have hb : 11 ≤ gs.countP (fun q => !isNot q) := by
      obtain ⟨k,hk,run⟩ := physical true ⟨gs, o⟩ hg (by simp) (fun x => (he x).trans (sameFn x))
      by_contra! small
      exact excludes b12_L k (lt_of_le_of_lt hk small) run
    have := bc_lt gs hn
    omega
  · exact mono_low gs o hg (no_nots gs o hg hn) (fun x => (he x).trans (sameFn x))

end PEqualNP.Outside.V_meta_101054__k12

theorem PEqualNP.Outside.V_meta_101054__k12 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938201538046778009827983360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938201538046778009827983360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  constructor
  · exact ⟨⟨PEqualNP.Outside.V_meta_101054__k12.wg, 18⟩, PEqualNP.Outside.V_meta_101054__k12.wfits, by decide, fun x => PEqualNP.Outside.V_meta_101054__k12.weval x⟩
  · rintro t ⟨C, hfan, hsize, heval⟩
    have hb := PEqualNP.Outside.V_meta_101054__k12.lower C.gates C.output hfan heval
    have hsz : C.size = C.gates.length := rfl
    omega
