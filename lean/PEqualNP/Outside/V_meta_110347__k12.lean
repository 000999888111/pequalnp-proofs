import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_110347__k12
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
def frc {α : Type} (z : Nat) (k : Nat → α) : α := Nat.rec (k Nat.zero) (fun m _ => k (Nat.succ m)) z
theorem frc_eq {α : Type} (z : Nat) (k : Nat → α) : frc z k = k z := by cases z <;> rfl
def fL {α : Type} : List Nat → (List Nat → α) → α
  | [],k => k []
  | x::l,k => frc x fun x => fL l fun l => k (x::l)
theorem fL_eq {α : Type} (l : List Nat) (k : List Nat → α) : fL l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih => simp only [fL,frc_eq,ih]
def lane : List Nat → Nat
  | [] => 0
  | s::l => Nat.add (2^s) (Nat.mul (2^256) (lane l))
abbrev PK := List (Nat × Nat) × Nat
def kOf (p : PK) : Nat × Nat × Nat := (lane (p.1.map Prod.fst),lane (p.1.map Prod.snd),p.2)
def pk (u : Bool) (K : Nat × Nat × Nat) (v : Nat) : Nat :=
  bif u then Nat.land K.2.2 (Nat.xor (Nat.mul v K.1) (Nat.mul v K.2.1))
  else Nat.land K.2.2 (Nat.xor (Nat.mul v K.1) (Nat.land (Nat.mul v K.1) (Nat.mul v K.2.1)))
def pkr (u : Bool) (K : Nat × Nat × Nat) : List Nat → Nat
  | [] => 0
  | v::l => Nat.lor (pk u K v) (pkr u K l)
def pkKill (u : Bool) (K : Nat × Nat × Nat) (r a b z : Nat) (ka kb : Bool) : Bool :=
  !(Nat.beq (Nat.land r (Nat.lor (pk u K z) (Nat.lor (bif ka then pk u K a else 0) (bif kb then pk u K b else 0)))) r)
def pkOK (T : Nat) (p : PK) : Bool :=
  p.1.all (fun q => Nat.ble q.1 128 && Nat.ble q.2 128) &&
  Nat.beq (Nat.land p.2 (Nat.land (Nat.mul full (kOf p).2.1) (Nat.xor (Nat.mul T (kOf p).1) (Nat.land (Nat.mul T (kOf p).1) (Nat.mul T (kOf p).2.1))))) p.2
theorem mul_pow_bit (v s x : Nat) : (Nat.mul v (2^s)).testBit x = (decide (s ≤ x) && v.testBit (x-s)) := by
  change (v * 2^s).testBit x = _
  rw [← Nat.shiftLeft_eq,Nat.testBit_shiftLeft]
theorem lane_bit (l : List Nat) (hl : ∀ s ∈ l, s ≤ 128) (v : Nat) (hv : v < 2^128) (i x : Nat) (hx : x < 256) :
    (Nat.mul v (lane l)).testBit (256*i+x) = (match l[i]? with | some s => (Nat.mul v (2^s)).testBit x | none => false) := by
  induction l generalizing i with
  | nil =>
    change (v * 0).testBit _ = _
    simp
  | cons s l ih =>
    have e : Nat.mul v (lane (s::l)) = 2^256 * (Nat.mul v (lane l)) + Nat.mul v (2^s) := by
      change v * (2^s + 2^256 * lane l) = 2^256 * (v * lane l) + v * 2^s
      ring
    have lt : Nat.mul v (2^s) < 2^256 := by
      change v * 2^s < 2^256
      have h1 : 2^s ≤ 2^128 := Nat.pow_le_pow_right (by omega) (hl s (by simp))
      calc v * 2^s ≤ v * 2^128 := Nat.mul_le_mul_left _ h1
        _ < 2^128 * 2^128 := Nat.mul_lt_mul_of_pos_right hv (Nat.two_pow_pos 128)
        _ = 2^256 := by rw [← pow_add]
    rw [e,Nat.testBit_two_pow_mul_add _ lt]
    cases i with
    | zero =>
      rw [if_pos (by omega)]
      simp
    | succ i =>
      rw [if_neg (by omega),show 256 * (i+1) + x - 256 = 256 * i + x by omega,
        ih (fun s hs => hl s (List.mem_cons_of_mem _ hs)),List.getElem?_cons_succ]
theorem full_bit (x : Nat) : full.testBit x = decide (x < 128) := by
  rw [show full = 2^128 - 1 from rfl,Nat.testBit_two_pow_sub_one]
theorem pk_pair {T : Nat} {p : PK} (ltT : T < 2^128) (hT : pkOK T p = true) (j : Nat) (hj : p.2.testBit j = true) :
    ∃ q : Nat × Nat, sepOK T q = true ∧ ∀ (u : Bool) (v : Nat), v < 2^128 → (pk u (kOf p) v).testBit j = !(same u q v) := by
  simp only [pkOK,Bool.and_eq_true] at hT
  obtain ⟨hall,hm⟩ := hT
  have hm := Nat.eq_of_beq_eq_true hm
  have hle : ∀ q ∈ p.1, q.1 ≤ 128 ∧ q.2 ≤ 128 := by
    intro q hq
    have := List.all_eq_true.mp hall q hq
    simp only [Bool.and_eq_true] at this
    exact ⟨Nat.le_of_ble_eq_true this.1,Nat.le_of_ble_eq_true this.2⟩
  have h1 : ∀ s ∈ p.1.map Prod.fst, s ≤ 128 := by
    intro s hs
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hs
    exact (hle q hq).1
  have h2 : ∀ s ∈ p.1.map Prod.snd, s ≤ 128 := by
    intro s hs
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hs
    exact (hle q hq).2
  have hb := hj
  rw [← hm,tb_land,tb_land,tb_xor,tb_land,Bool.and_eq_true,Bool.and_eq_true] at hb
  obtain ⟨_,hf,ht⟩ := hb
  have ej : j = 256 * (j/256) + j%256 := by omega
  have hx : j % 256 < 256 := Nat.mod_lt _ (by omega)
  generalize j / 256 = i at ej
  generalize j % 256 = x at ej hx
  subst ej
  have fl : full < 2^128 := by rw [show full = 2^128 - 1 from rfl]; omega
  change (Nat.mul full (lane (p.1.map Prod.snd))).testBit (256*i+x) = true at hf
  change ((Nat.mul T (lane (p.1.map Prod.fst))).testBit (256*i+x) ^^ ((Nat.mul T (lane (p.1.map Prod.fst))).testBit (256*i+x) &&
    (Nat.mul T (lane (p.1.map Prod.snd))).testBit (256*i+x))) = true at ht
  rw [lane_bit _ h2 _ fl _ _ hx,List.getElem?_map] at hf
  rw [lane_bit _ h1 _ ltT _ _ hx,lane_bit _ h2 _ ltT _ _ hx,List.getElem?_map,List.getElem?_map] at ht
  cases hq : p.1[i]? with
  | none =>
    rw [hq] at hf
    exact Bool.noConfusion hf
  | some q =>
    rw [hq] at hf ht
    simp only [Option.map_some,mul_pow_bit,full_bit,Bool.and_eq_true,decide_eq_true_eq] at hf
    obtain ⟨g1,g2⟩ := hf
    simp only [Option.map_some,mul_pow_bit,g1,decide_true,Bool.true_and] at ht
    have g3 : q.1 ≤ x := by
      by_contra hn
      simp [hn] at ht
    simp only [g3,decide_true,Bool.true_and] at ht
    have t1 : T.testBit (x-q.1) = true := by
      cases h : T.testBit (x-q.1)
      · rw [h] at ht; simp at ht
      · rfl
    have t2 : T.testBit (x-q.2) = false := by
      cases h : T.testBit (x-q.2)
      · rfl
      · rw [t1,h] at ht; simp at ht
    have x1 : x - q.1 < 128 := by
      by_contra hge
      have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ltT (Nat.pow_le_pow_right (n:=2) (by omega) (Nat.le_of_not_lt hge)))
      rw [this] at t1
      exact Bool.noConfusion t1
    refine ⟨(x-q.1,x-q.2),?_,?_⟩
    · simp only [sepOK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true']
      exact ⟨⟨⟨x1,g2⟩,t1⟩,t2⟩
    · intro u v hv
      have eR : (Nat.mul v (lane (p.1.map Prod.fst))).testBit (256*i+x) = v.testBit (x-q.1) := by
        rw [lane_bit _ h1 _ hv _ _ hx,List.getElem?_map,hq]
        simp only [Option.map_some,mul_pow_bit,g3,decide_true,Bool.true_and]
      have eS : (Nat.mul v (lane (p.1.map Prod.snd))).testBit (256*i+x) = v.testBit (x-q.2) := by
        rw [lane_bit _ h2 _ hv _ _ hx,List.getElem?_map,hq]
        simp only [Option.map_some,mul_pow_bit,g1,decide_true,Bool.true_and]
      cases u
      · change (Nat.land p.2 (Nat.xor (Nat.mul v (lane (p.1.map Prod.fst))) (Nat.land (Nat.mul v (lane (p.1.map Prod.fst))) (Nat.mul v (lane (p.1.map Prod.snd)))))).testBit _ = _
        rw [tb_land,tb_xor,tb_land,eR,eS,hj]
        simp only [same,cond_false]
        cases v.testBit (x-q.1) <;> cases v.testBit (x-q.2) <;> rfl
      · change (Nat.land p.2 (Nat.xor (Nat.mul v (lane (p.1.map Prod.fst))) (Nat.mul v (lane (p.1.map Prod.snd))))).testBit _ = _
        rw [tb_land,tb_xor,eR,eS,hj]
        simp only [same,cond_true]
        cases v.testBit (x-q.1) <;> cases v.testBit (x-q.2) <;> rfl
theorem pkr_bit (u : Bool) (K : Nat × Nat × Nat) (l : List Nat) (j : Nat) (h : (pkr u K l).testBit j = false) :
    ∀ v ∈ l, (pk u K v).testBit j = false := by
  induction l with
  | nil => intro v hv; cases hv
  | cons w l ih =>
    change (Nat.lor (pk u K w) (pkr u K l)).testBit j = false at h
    rw [tb_lor,Bool.or_eq_false_iff] at h
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact h.1
    · exact ih h.2 v hv
theorem pk_sound {u T k rest a b o ka kb} {p : PK} (ltT : T < 2^128) (hT : pkOK T p = true)
    (hr : ∀ v ∈ rest, v < 2^128) (ha : a < 2^128) (hb : b < 2^128) (hz : nb o a b < 2^128)
    (h : pkKill u (kOf p) (Nat.xor p.2 (Nat.land p.2 (pkr u (kOf p) rest))) a b (nb o a b) ka kb = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  generalize hR : Nat.xor p.2 (Nat.land p.2 (pkr u (kOf p) rest)) = r at h
  simp only [pkKill,Bool.not_eq_true'] at h
  have ex : ∃ j, r.testBit j = true ∧ (Nat.lor (pk u (kOf p) (nb o a b))
      (Nat.lor (bif ka then pk u (kOf p) a else 0) (bif kb then pk u (kOf p) b else 0))).testBit j = false := by
    by_contra hne
    push Not at hne
    have eq : Nat.land r (Nat.lor (pk u (kOf p) (nb o a b))
      (Nat.lor (bif ka then pk u (kOf p) a else 0) (bif kb then pk u (kOf p) b else 0))) = r := by
      apply Nat.eq_of_testBit_eq
      intro x
      rw [tb_land]
      cases hx : r.testBit x
      · rfl
      · have := hne x hx
        rw [Bool.ne_false_iff] at this
        rw [this]
        rfl
    rw [eq,Nat.beq_refl] at h
    exact Bool.noConfusion h
  obtain ⟨j,hj,hc⟩ := ex
  rw [← hR,tb_xor,tb_land] at hj
  have m1 : p.2.testBit j = true := by
    cases h1 : p.2.testBit j
    · rw [h1] at hj; simp at hj
    · rfl
  have m2 : (pkr u (kOf p) rest).testBit j = false := by
    cases h2 : (pkr u (kOf p) rest).testBit j
    · rfl
    · rw [m1,h2] at hj; simp at hj
  obtain ⟨q,hq,hp⟩ := pk_pair ltT hT j m1
  have sm : ∀ v, v < 2^128 → (pk u (kOf p) v).testBit j = false → same u q v = true := by
    intro v hv hf
    rw [hp u v hv] at hf
    simpa using hf
  rw [tb_lor,tb_lor,Bool.or_eq_false_iff,Bool.or_eq_false_iff] at hc
  obtain ⟨c2,c3,c4⟩ := hc
  apply sep_sound hq
  simp only [sepEval,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true']
  refine ⟨⟨⟨sm _ hz c2,?_⟩,?_⟩,List.all_eq_true.mpr fun v hv => sm v (hr v hv) (pkr_bit u _ rest j m2 v hv)⟩
  · cases ka
    · exact Or.inl rfl
    · exact Or.inr (sm _ ha c3)
  · cases kb
    · exact Or.inl rfl
    · exact Or.inr (sm _ hb c4)
abbrev Tabs := List CutV × List (Nat × Nat) × List KwD × PK
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.seps (t : Tabs) : List (Nat × Nat) := t.2.1
def Tabs.kws (t : Tabs) : List KwD := t.2.2.1
def Tabs.perms (t : Tabs) : PK := t.2.2.2
def keyOf (l : List Nat) : Nat := List.rec 0 (fun x _ ih => Nat.add x (Nat.mul ih 1000003)) l
def srch (key : Nat) (kd : List Nat) : List (Nat × List (List Nat)) → Bool
  | [] => false
  | q::l => bif Nat.ble key q.1 then q.2.any (beqL kd) else srch key kd l
theorem srch_ok {key : Nat} {kd : List Nat} {l : List (Nat × List (List Nat))} (h : srch key kd l = true) :
    ∃ q ∈ l, kd ∈ q.2 := by
  induction l with
  | nil => exact Bool.noConfusion h
  | cons q l ih =>
    unfold srch at h
    cases hb : Nat.ble key q.1
    · rw [hb,cond_false] at h
      obtain ⟨r,hr,hk⟩ := ih h
      exact ⟨r,List.mem_cons_of_mem _ hr,hk⟩
    · rw [hb,cond_true] at h
      obtain ⟨s,hs,e⟩ := List.any_eq_true.mp h
      refine ⟨q,by simp,?_⟩
      rw [beqL_ok e]
      exact hs
def mkNK : Nat → List (List Nat) → List (Nat × List (List Nat))
  | 0,_ => []
  | _+1,[] => []
  | f+1,x::l => (keyOf (((x::l).take 24).getLastD []),(x::l).take 24) :: mkNK f ((x::l).drop 24)
theorem mkNK_mem {f : Nat} {l : List (List Nat)} {q : Nat × List (List Nat)} {s : List Nat} (hq : q ∈ mkNK f l) (hs : s ∈ q.2) : s ∈ l := by
  induction f generalizing l with
  | zero => cases hq
  | succ f ih =>
    cases l with
    | nil => cases hq
    | cons x l =>
      unfold mkNK at hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact List.mem_of_mem_take hs
      · exact List.mem_of_mem_drop (ih hq)
def hintOK (u : Bool) (k : Nat) (next : List (Nat × List (List Nat))) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i 717 then (match t.cuts[i]? with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i 718 then (match t.seps[i-717]? with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt i 738 then (match t.kws[i-718]? with
    | some q => !u && Nat.beq (kidN rest a b z ka kb).length (k+1) && kwList (kidN rest a b z ka kb) q
    | none => false)
  else srch (keyOf (kidN rest a b z ka kb)) (kidN rest a b z ka kb) next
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
  | i::l,c => bif Nat.blt i 717 then (match t.cuts[i]? with
      | some q => bif rest.all (av u q.1 q.2.2.2) then
          frc (sumc q.1 rest) fun m => fH u t rest l fun x y z => c ((q,m)::x) y z
        else fH u t rest l c
      | none => fH u t rest l c)
    else bif Nat.blt i 718 then (match t.seps[i-717]? with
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
    cases h1 : Nat.blt i 717
    · rw [h1,cond_false] at h
      cases h2 : Nat.blt i 718
      · rw [h2,cond_false] at h
        obtain ⟨x,y,z,g1,g2,g3⟩ := ih h
        exact ⟨x,y,i::z,g1,g2,g3⟩
      · rw [h2,cond_true] at h
        cases hg : t.seps[i-717]? with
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
def kidOK (u : Bool) (k : Nat) (next : List (Nat × List (List Nat))) (t : Tabs) (rest : List Nat) (K : Nat × Nat × Nat) (r : Nat)
    (x : List (CutV × Nat)) (y : List (Nat × Nat)) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  Nat.blt k (Nat.add (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) 0) ||
  pkKill u K r a b z kk.1 kk.2 || y.any (sep2 u a b z kk.1 kk.2) || x.any (cut2 u k a b z kk.1 kk.2) ||
  hints.any (hintOK u k next t rest a b z kk.1 kk.2)
def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (k : Nat) (next : List (Nat × List (List Nat))) (t : Tabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  frc p.1 fun a => frc p.2.1 fun b => fL p.2.2 fun rest =>
  frc (Nat.xor (kOf t.perms).2.2 (Nat.land (kOf t.perms).2.2 (pkr u (kOf t.perms) rest))) fun r => fH u t rest hints fun x y h =>
  (opsOf u).all fun o => frc (nb o a b) fun z =>
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      keeps.all (kidOK u k next t rest (kOf t.perms) r x y h a b z)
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
def stOK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : List (Nat × List (List Nat))) (st : StD) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  allZip (pairOK u k next t st.1) (pairs st.1) st.2
def levelOK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : List (Nat × List (List Nat))) (D : List StD) : Bool :=
  D.all (stOK u T t k next)
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.seps.all (sepOK T) = true ∧ t.kws.all (kwOK T) = true ∧ pkOK T t.perms = true
theorem TabsP.c {u R T t} (h : TabsP u R T t) : ∀ c ∈ t.cuts, CutP u R T c := h.1
theorem TabsP.s {u R T t} (h : TabsP u R T t) : t.seps.all (sepOK T) = true := h.2.1
theorem TabsP.k {u R T t} (h : TabsP u R T t) : t.kws.all (kwOK T) = true := h.2.2.1
theorem TabsP.p {u R T t} (h : TabsP u R T t) : pkOK T t.perms = true := h.2.2.2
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
    (hn : ∀ q ∈ next, ∀ s ∈ q.2, Impossible u (W T) k (s.map W).toFinset)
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
  obtain ⟨cx,cy,x,hx,hcx,hcy⟩ := fH_ok hx0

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
    · have l1 : p.1 < 2^128 := lt _ ((pm _).mpr (Or.inl rfl))
      have l2 : p.2.1 < 2^128 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
      have l3 : nb o p.1 p.2.1 < 2^128 := by
        have la : Nat.land p.1 p.2.1 < 2^128 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
        unfold nb
        cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
          first | exact la | exact Nat.or_lt_two_pow l1 l2 | exact Nat.xor_lt_two_pow l1 la | exact Nat.xor_lt_two_pow l2 la
      exact pk_sound b.lt ht.p (fun v hv => lt v ((pm v).mpr (Or.inr (Or.inr hv)))) l1 l2 l3 hk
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
      cases h1 : Nat.blt i 717
      · rw [h1,cond_false] at hi
        cases h2 : Nat.blt i 718
        · rw [h2,cond_false] at hi
          cases h3 : Nat.blt i 738
          · rw [h3,cond_false] at hi
            obtain ⟨q,hq,hk⟩ := srch_ok hi
            rw [←kid_fin]
            exact hn q hq _ hk
          · rw [h3,cond_true] at hi
            cases hg : t.kws[i-718]? with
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
          cases hg : t.seps[i-717]? with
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
def pkF (u : Bool) (K : Nat × Nat × Nat) (v : Nat) : Nat :=
  bi u (Nat.land K.2.2 (Nat.xor (Nat.mul v K.1) (Nat.mul v K.2.1)))
    (frc (Nat.mul v K.1) fun m => Nat.land K.2.2 (Nat.xor m (Nat.land m (Nat.mul v K.2.1))))
theorem pkF_eq : pkF = pk := by
  funext u K v
  simp only [pkF,pk,bi_eq,frc_eq]
def pkrF (u : Bool) (K : Nat × Nat × Nat) (l : List Nat) : Nat := List.rec 0 (fun v _ ih => Nat.lor (pkF u K v) ih) l
theorem pkrF_eq : pkrF = pkr := by
  funext u K l
  induction l with
  | nil => rfl
  | cons v l ih =>
    change Nat.lor (pkF u K v) (pkrF u K l) = Nat.lor (pk u K v) (pkr u K l)
    rw [ih,pkF_eq]
def pkKillF (r pa pb pz : Nat) (ka kb : Bool) : Bool :=
  Bool.rec true false (Nat.beq (Nat.land r (Nat.lor pz (Nat.lor (bi ka pa 0) (bi kb pb 0)))) r)
theorem pkKillF_eq (u : Bool) (K : Nat × Nat × Nat) (r a b z : Nat) (ka kb : Bool) :
    pkKillF r (pk u K a) (pk u K b) (pk u K z) ka kb = pkKill u K r a b z ka kb := by
  simp only [pkKillF,pkKill,bi_eq]
  cases Nat.beq (Nat.land r (Nat.lor (pk u K z) (Nat.lor (bif ka then pk u K a else 0) (bif kb then pk u K b else 0)))) r <;> rfl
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
def fHF (u : Bool) (t : Tabs) (rest : List Nat) (l : List Nat) :
    (List (CutV × Nat) → List (Nat × Nat) → List Nat → Bool) → Bool :=
  List.rec (motive := fun _ => (List (CutV × Nat) → List (Nat × Nat) → List Nat → Bool) → Bool) (fun c => c [] [] [])
    (fun i _ ih c => bi (Nat.blt i 717)
      (atF t.cuts (ih c) (fun q => bi (allF (avF u q.1 q.2.2.2) rest)
        (frc (sumcF q.1 rest) fun m => ih fun x y z => c ((q,m)::x) y z) (ih c)) i)
      (bi (Nat.blt i 718)
        (atF t.seps (ih c) (fun q => bi (allF (sameF u q) rest) (ih fun x y z => c x (q::y) z) (ih c)) (Nat.sub i 717))
        (ih fun x y z => c x y (i::z)))) l
theorem fHF_eq : fHF = fH := by
  funext u t rest l c
  induction l generalizing c with
  | nil => rfl
  | cons i l ih =>
    change bi (Nat.blt i 717)
      (atF t.cuts (fHF u t rest l c) (fun q => bi (allF (avF u q.1 q.2.2.2) rest)
        (frc (sumcF q.1 rest) fun m => fHF u t rest l fun x y z => c ((q,m)::x) y z) (fHF u t rest l c)) i)
      (bi (Nat.blt i 718)
        (atF t.seps (fHF u t rest l c) (fun q => bi (allF (sameF u q) rest) (fHF u t rest l fun x y z => c x (q::y) z) (fHF u t rest l c)) (Nat.sub i 717))
        (fHF u t rest l fun x y z => c x y (i::z))) = _
    have es : Nat.sub i 717 = i - 717 := rfl
    rw [es]
    simp only [atF_eq,bi_eq,allF_eq,avF_eq,sameF_eq,sumcF_eq,ih]
    rw [fH]
    cases t.cuts[i]? <;> cases t.seps[i-717]? <;> rfl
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
abbrev NKF := List (Nat × List (Nat × List Nat))
def toF (next : List (Nat × List (List Nat))) : NKF := next.map fun q => (q.1,q.2.map withKey)
def srchF (key : Nat) (kd : List Nat) (l : NKF) : Bool :=
  List.rec false (fun q _ ih => bi (Nat.ble key q.1) (anyF (fun q => bn (Nat.beq q.1 key) (beqL kd q.2)) q.2) ih) l
theorem srchF_eq (kd : List Nat) (next : List (Nat × List (List Nat))) : srchF (keyOf kd) kd (toF next) = srch (keyOf kd) kd next := by
  induction next with
  | nil => rfl
  | cons q next ih =>
    change bi (Nat.ble (keyOf kd) q.1) (anyF (fun q => bn (Nat.beq q.1 (keyOf kd)) (beqL kd q.2)) (q.2.map withKey)) (srchF (keyOf kd) kd (toF next)) = _
    simp only [bi_eq,anyF_eq,bn_eq,key_any,ih]
    rfl
def hintF (u : Bool) (k : Nat) (nk : NKF) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bi (Nat.blt i 738) (hintOK u k [] t rest a b z ka kb i)
    (fL (kidN rest a b z ka kb) fun kd => frc (keyOf kd) fun key => srchF key kd nk)
theorem hintF_eq (u : Bool) (k : Nat) (next : List (Nat × List (List Nat))) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) :
    hintF u k (toF next) t rest a b z ka kb i = hintOK u k next t rest a b z ka kb i := by
  unfold hintF
  rw [bi_eq]
  cases h : Nat.blt i 738
  · have g : ¬ i < 738 := by
      intro g
      rw [← Nat.blt_eq] at g
      rw [g] at h
      exact Bool.noConfusion h
    have h1 : Nat.blt i 717 = false := by
      rw [Bool.eq_false_iff]
      intro g'
      rw [Nat.blt_eq] at g'
      omega
    have h2 : Nat.blt i 718 = false := by
      rw [Bool.eq_false_iff]
      intro g'
      rw [Nat.blt_eq] at g'
      omega
    unfold hintOK
    rw [h1,h2,h]
    simp only [cond_false,fL_eq,frc_eq,srchF_eq]
  · unfold hintOK
    rw [h]
    simp only [cond_true]
def kidF (u : Bool) (k : Nat) (nk : NKF) (t : Tabs) (rest : List Nat) (rl : Nat) (r pa pb pz : Nat)
    (x : List (CutV × Nat)) (y : List (Nat × Nat)) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  bo (Nat.blt k (Nat.add (Nat.add rl (Nat.add (bl kk.1) (bl kk.2))) 0))
  (bo (pkKillF r pa pb pz kk.1 kk.2) (bo (anyF (sep2F u a b z kk.1 kk.2) y) (bo (anyF (cut2F u k a b z kk.1 kk.2) x)
  (anyF (hintF u k nk t rest a b z kk.1 kk.2) hints))))
def pairF (u : Bool) (k : Nat) (nk : NKF) (t : Tabs) (K : Nat × Nat × Nat) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  frc p.1 fun a => frc p.2.1 fun b => fL p.2.2 fun rest => frc rest.length fun rl =>
  frc (Nat.xor K.2.2 (Nat.land K.2.2 (pkrF u K rest))) fun r => frc (pkF u K a) fun pa => frc (pkF u K b) fun pb => fHF u t rest hints fun x y h =>
  allF (fun o => frc (nb o a b) fun z =>
    bo (anyF (fun x => Nat.beq x z) s) (bo (Nat.beq z 0) (bo (Nat.beq z full)
      (frc (pkF u K z) fun pz => allF (kidF u k nk t rest rl r pa pb pz x y h a b z) keeps)))) (opsOf u)
theorem kidF_eq (u : Bool) (k : Nat) (next : List (Nat × List (List Nat))) (t : Tabs) (rest : List Nat) (K : Nat × Nat × Nat) (r : Nat)
    (x : List (CutV × Nat)) (y : List (Nat × Nat)) (hints : List Nat) (a b z : Nat) :
    kidF u k (toF next) t rest rest.length r (pk u K a) (pk u K b) (pk u K z) x y hints a b z = kidOK u k next t rest K r x y hints a b z := by
  funext kk
  have e : hintF u k (toF next) t rest a b z kk.1 kk.2 = hintOK u k next t rest a b z kk.1 kk.2 := by
    funext i
    exact hintF_eq u k next t rest a b z kk.1 kk.2 i
  simp only [kidF,kidOK,bo_eq,anyF_eq,pkKillF_eq,sep2F_eq,cut2F_eq,e,Bool.or_assoc]
theorem pairF_eq (u : Bool) (k : Nat) (next : List (Nat × List (List Nat))) (t : Tabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) :
    pairF u k (toF next) t (kOf t.perms) s p hints = pairOK u k next t s p hints := by
  simp only [pairF,pairOK,frc_eq,fL_eq,fHF_eq,allF_eq,anyF_eq,bo_eq,pkF_eq,pkrF_eq,kidF_eq,mem1,Bool.or_assoc]
def fC {α : Type} : List CutV → (List CutV → α) → α
  | [],k => k []
  | c::l,k => frc c.1 fun d => frc c.2.1 fun L => frc c.2.2.1 fun p => fL c.2.2.2 fun P => fC l fun l => k ((d,L,p,P)::l)
theorem fC_eq {α : Type} (l : List CutV) (k : List CutV → α) : fC l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih => simp only [fC,frc_eq,fL_eq,ih]
def fN1 {α : Type} : List (List Nat) → (List (Nat × List Nat) → α) → α
  | [],k => k []
  | l::ls,k => fL l fun l => frc (keyOf l) fun q => fN1 ls fun r => k ((q,l)::r)
theorem fN1_eq {α : Type} (l : List (List Nat)) (k : List (Nat × List Nat) → α) : fN1 l k = k (l.map withKey) := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih => simp only [fN1,fL_eq,frc_eq,ih,List.map_cons,withKey]
def fN {α : Type} : List (Nat × List (List Nat)) → (NKF → α) → α
  | [],k => k []
  | q::l,k => frc q.1 fun b => fN1 q.2 fun s => fN l fun r => k ((b,s)::r)
theorem fN_eq {α : Type} (l : List (Nat × List (List Nat))) (k : NKF → α) : fN l k = k (toF l) := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih =>
    simp only [fN,fN1_eq,frc_eq,ih]
    rfl
def stF (u : Bool) (T : Nat) (t : Tabs) (K : Nat × Nat × Nat) (k : Nat) (nk : NKF) (st : StD) : Bool :=
  fL st.1 fun s => asc s && !(mem1 T s) && allZip (pairF u k nk t K s) (pairs s) st.2
def levelF (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : List (Nat × List (List Nat))) (D : List StD) : Bool :=
  fC t.cuts fun c => fN next fun nk => frc (kOf t.perms).1 fun kr => frc (kOf t.perms).2.1 fun ks => frc t.perms.2 fun km =>
    allF (stF u T (c,t.2) (kr,ks,km) k nk) D
theorem levelF_ok {u : Bool} {T : Nat} {t : Tabs} {k : Nat} {next : List (Nat × List (List Nat))} {D : List StD}
    (h : levelF u T t k next D = true) : levelOK u T t k next D = true := by
  have e : ∀ s : List Nat, pairF u k (toF next) t (kOf t.perms) s = pairOK u k next t s := by
    intro s
    funext p hints
    exact pairF_eq u k next t s p hints
  have e2 : stF u T t (kOf t.perms) k (toF next) = stOK u T t k next := by
    funext st
    simp only [stF,stOK,fL_eq,e]
  simp only [levelF,fC_eq,fN_eq,frc_eq,allF_eq] at h
  change D.all (stF u T t (kOf t.perms) k (toF next)) = true at h
  rw [e2] at h
  exact h
theorem levelStep {u R T E t k D' D} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hI : LevelN u T k D') (h : levelOK u T t k (mkNK 900 (D'.map Prod.fst)) D = true) : LevelN u T (k+1) D := by
  intro st hst
  refine stStep hB ht ?_ (List.all_eq_true.mp h st hst)
  intro r hr s hs
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (mkNK_mem hr hs)
  exact hI q hq
theorem chunks {u : Bool} {T : Nat} {t : Tabs} {k : Nat} {next : List (Nat × List (List Nat))} (c : Nat) (D : List StD) (n : Nat) (hc : 0 < c)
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
def oA (a b : Nat) : Nat := Nat.land a b
def oO (a b : Nat) : Nat := Nat.lor a b
def oD (a b : Nat) : Nat := Nat.xor a (Nat.land a b)
abbrev lv (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (E D : List StD) (i : Nat) : Prop :=
  levelOK u T t k (mkNK 900 (E.map Prod.fst)) ((D.drop (i*24)).take 24) = true
theorem lF {u : Bool} {T : Nat} {t : Tabs} {k : Nat} {E D : List StD} {i : Nat}
    (h : levelF u T t k (mkNK 900 (E.map Prod.fst)) ((D.drop (i*24)).take 24) = true) : lv u T t k E D i := levelF_ok h
def rv {α : Type} (x : Nat) (k : Nat → Nat → α) : α :=
  frc (Nat.mod x 16) fun a => bif Nat.blt a 8 then k a (Nat.div x 16) else
    frc (Nat.mod (Nat.div x 16) 16) fun b => bif Nat.blt b 8 then k (Nat.add (Nat.sub a 8) (Nat.mul 8 b)) (Nat.div x 256) else
      k (Nat.add (Nat.add (Nat.sub a 8) (Nat.mul 8 (Nat.sub b 8))) (Nat.mul 64 (Nat.mod (Nat.div x 256) 16))) (Nat.div x 4096)
def rdS (P d : List Nat) : Nat → Nat → List Nat → List (List Nat)
  | 0,_,_ => []
  | f+1,x,acc => frc x fun x => bif Nat.beq x 0 then [] else rv x fun v y =>
      frc v fun v => bif Nat.beq v 0 then acc :: rdS P d f y d else frc (nth P (Nat.pred v)) fun h => rdS P d f y (h :: acc)

def c8:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def c7:=0xcccccccccccccccccccccccccccccccc
def c6:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def c5:=0xff00ff00ff00ff00ff00ff00ff00ff00
def b0:=0xffff0000ffff0000ffff0000ffff0000
def a0:=0xffffffff00000000ffffffff00000000
def c0:=0xffffffffffffffff0000000000000000
def g0:=oA c7 c8
def f8:=oO c7 c8
def G1:=oD c7 c8
def F7:=oD c8 c7
def f4:=oA c6 c8
def o5:=oO c6 c8
def G2:=oD c6 c8
def F8:=oD c8 c6
def f5:=oA c6 c7
def r5:=oO c6 c7
def i5:=oA c5 c8
def g9:=oO c5 c8
def x6:=oD c5 c8
def G3:=oD c8 c5
def i8:=oA c5 c7
def h9:=oO c5 c7
def G7:=oD c5 c7
def k4:=oA c5 c6
def c9:=oO c5 c6
def G8:=oD c5 c6
def j9:=oD c6 c5
def g4:=oA b0 c8
def G9:=oD b0 c8
def g5:=oA b0 c7
def H1:=oD b0 c7
def K6:=oA b0 c6
def r0:=oO b0 c6
def q6:=oA b0 c5
def x7:=oO b0 c5
def s5:=oD b0 c5
def x8:=oD c5 b0
def d3:=oA a0 c8
def j7:=oO a0 c8
def q7:=oD a0 c8
def H0:=oD c8 a0
def d4:=oA a0 c7
def j8:=oO a0 c7
def q8:=oD a0 c7
def H2:=oD c7 a0
def h7:=oA a0 c6
def e8:=oO a0 c6
def H6:=oD a0 c6
def f9:=oA a0 c5
def f2:=oO a0 c5
def g8:=oD a0 c5
def K7:=oA a0 b0
def K8:=oO a0 b0
def p3:=oA c0 c8
def d1:=oO c0 c8
def k9:=oD c8 c0
def p4:=oA c0 c7
def d2:=oO c0 c7
def l0:=oD c7 c0
def p5:=oA c0 c6
def f3:=oO c0 c6
def H7:=oD c0 c6
def u2:=oA c0 c5
def d0:=oO c0 c5
def H8:=oD c0 c5
def e0:=oA c0 a0
def d7:=oO c0 a0
def s6:=oD c0 a0
def l4:=oD a0 c0
def t0:=oO g0 c5
def y7:=oO g0 a0
def i7:=oO g0 c0
def v6:=oA f8 a0
def M8:=oA f8 c0
def G4:=oD c6 G1
def F9:=oO F7 c6
def m5:=oO f4 c5
def y8:=oO f4 a0
def p6:=oO f4 c0
def G5:=oD c7 G2
def G0:=oO F8 c7
def m6:=oO f5 c5
def z0:=oO f5 a0
def p7:=oO f5 c0
def n0:=oO i5 c7
def q5:=oO i5 c6
def i9:=oO i5 b0
def v4:=oO i5 a0
def j5:=oO i5 c0
def m7:=oO i5 g0
def e6:=oO i5 f4
def k8:=oA g9 c7
def G6:=oA g9 c6
def z8:=oA g9 a0
def M9:=oA g9 c0
def p8:=oA g9 f8
def t8:=oO i8 c6
def j0:=oO i8 b0
def v5:=oO i8 a0
def j6:=oO i8 c0
def e7:=oO i8 f5
def A3:=oA h9 a0
def N2:=oA h9 c0
def z2:=oO k4 a0
def N5:=oO k4 c0
def x2:=oO c9 b0
def n6:=oA c9 a0
def m8:=oO c9 a0
def u3:=oA c9 c0
def u4:=oO c9 c0
def y9:=oO g4 c5
def n4:=oO g4 a0
def K9:=oO g4 f4
def L2:=oO g4 i5
def M3:=oO g4 i8
def z1:=oO g5 c5
def n5:=oO g5 a0
def L0:=oO g5 f5
def M0:=oO g5 i5
def L3:=oO g5 i8
def H4:=oO H1 G7
def u6:=oO r0 i5
def u7:=oO r0 i8
def x9:=oA r0 c9
def H3:=oO q6 c7
def z3:=oO q6 a0
def H5:=oD x7 c6
def z9:=oO d3 c7
def l5:=oO d3 c5
def d5:=oO d3 c0
def A5:=oO d3 g0
def n7:=oO d3 f4
def l8:=oO d3 i5
def O9:=oO d3 i8
def w3:=oA d3 c9
def L6:=oO d3 g4
def A0:=oA j7 c7
def t7:=oA j7 b0
def N0:=oA j7 c0
def A4:=oA j7 f8
def z5:=oA j7 c9
def H9:=oO q7 c0
def l6:=oO d4 c5
def d6:=oO d4 c0
def n8:=oO d4 f5
def O4:=oO d4 i5
def l9:=oO d4 i8
def w4:=oA d4 c9
def L7:=oO d4 g5
def t9:=oA j8 b0
def N3:=oA j8 c0
def z6:=oA j8 c9
def I0:=oO q8 c0
def o9:=oO h7 c5
def L1:=oO h7 b0
def u5:=oO h7 c0
def L8:=oO h7 K6
def N6:=oA e8 c5
def I1:=oD e8 c5
def v9:=oA e8 c0
def N7:=oO e8 c0
def l7:=oA e8 c9
def L5:=oA e8 r0
def I2:=oO H6 c5
def L4:=oO f9 b0
def i0:=oO f9 c0
def L9:=oO f9 q6
def p0:=oA f2 b0
def N9:=oA f2 c0
def w1:=oO f2 c0
def z4:=oA f2 x7
def i6:=oO g8 c0
def k5:=oD g8 c0
def B6:=oO K8 i5
def C5:=oO K8 i8
def A1:=oO p3 c7
def v7:=oO p3 c5
def N1:=oO p3 a0
def A7:=oO p3 g0
def B2:=oO p3 i5
def k0:=oO p3 d3
def P5:=oO p3 d4
def A2:=oA d1 c7
def f6:=oA d1 c6
def e3:=oA d1 a0
def A6:=oA d1 f8
def A8:=oA d1 o5
def B0:=oA d1 g9
def P6:=oA d1 h9
def i3:=oA d1 c9
def j2:=oA d1 j7
def C3:=oA d1 d4
def D0:=oO d1 d4
def P7:=oA d1 j8
def Q0:=oA d1 h7
def q0:=oA d1 e8
def P9:=oA d1 f2
def o6:=oD a0 k9
def I9:=oD g8 k9
def v8:=oO p4 c5
def N4:=oO p4 a0
def B3:=oO p4 i8
def P0:=oO p4 d3
def k1:=oO p4 d4
def f7:=oA d2 c6
def e4:=oA d2 a0
def A9:=oA d2 r5
def O6:=oA d2 g9
def B1:=oA d2 h9
def i4:=oA d2 c9
def D2:=oA d2 d3
def C1:=oO d2 d3
def P3:=oA d2 j7
def j3:=oA d2 j8
def R5:=oA d2 h7
def q1:=oA d2 e8
def R4:=oA d2 f2
def o8:=oD a0 l0
def J2:=oD g8 l0
def j1:=oO p5 c5
def h8:=oO p5 b0
def n9:=oO p5 a0
def w2:=oO p5 k4
def g7:=oO p5 x7
def p9:=oO p5 h7
def N8:=oA f3 c5
def I3:=oD f3 c5
def w0:=oA f3 a0
def r6:=oA f3 c9
def O8:=oO f3 d3
def Q9:=oO f3 d4
def e5:=oA f3 e8
def I4:=oO H7 c5
def I5:=oO H7 H6
def m0:=oO u2 b0
def o0:=oO u2 a0
def w6:=oO u2 r0
def P1:=oO u2 d3
def R0:=oO u2 d4
def m9:=oO u2 f9
def e9:=oA d0 a0
def O0:=oO d0 f4
def Q3:=oO d0 f5
def s7:=oO d0 d3
def s8:=oO d0 d4
def S4:=oA d0 e8
def d8:=oA d0 f2
def I6:=oD d0 g8
def q9:=oO H8 g8
def d9:=oO e0 b0
def O2:=oO e0 f4
def Q5:=oO e0 f5
def O5:=oO e0 i5
def T8:=oO e0 g9
def Q7:=oO e0 i8
def U0:=oO e0 h9
def R9:=oO e0 k4
def q2:=oO e0 c9
def J3:=oO e0 j9
def y5:=oD j9 e0
def w7:=oO e0 r0
def g6:=oO e0 x7
def y0:=oD d7 b0
def u9:=oA d7 c9
def y6:=oA d7 j9
def J4:=oD d7 j9
def J7:=oD d7 g8
def K0:=oD d7 e0
def B4:=oA i7 a0
def C7:=oO i7 i5
def B8:=oO i7 i8
def R1:=oO i7 d3
def P2:=oO i7 d4
def E6:=oA i7 d7
def B5:=oO v6 c0
def Q6:=oA v6 g9
def O3:=oA v6 h9
def R2:=oA v6 d1
def P4:=oA v6 d2
def P8:=oO y8 p5
def O1:=oA p6 a0
def k2:=oO p6 i5
def S2:=oO p6 d3
def E0:=oA p6 e8
def R3:=oO z0 p5
def Q4:=oA p7 a0
def k3:=oO p7 i8
def S3:=oO p7 d4
def E7:=oA p7 e8
def r7:=oO i9 c0
def U3:=oO i9 d4
def U4:=oO i9 e0
def B7:=oA j5 a0
def D6:=oO j5 d3
def U5:=oO j5 d4
def M4:=oA m7 x7
def C8:=oA m7 f2
def S0:=oO e6 d3
def S5:=oA e6 e8
def D4:=oO e6 p3
def M1:=oA k8 x7
def B9:=oA k8 f2
def O7:=oO z8 c0
def S9:=oA z8 d1
def r9:=oO j0 c0
def V3:=oO j0 d3
def V8:=oO j0 e0
def C6:=oA j6 a0
def U9:=oO j6 d3
def D7:=oO j6 d4
def S1:=oO e7 d4
def S6:=oA e7 e8
def D5:=oO e7 p4
def Q8:=oO A3 c0
def T0:=oA A3 d2
def R8:=oA N5 a0
def x3:=oO x2 e0
def S7:=oA m8 f3
def v0:=oA m8 d0
def u8:=oA m8 d7
def j4:=oO u3 b0
def s9:=oA u4 e8
def M2:=oA n4 c6
def M6:=oA n4 c9
def M5:=oA n5 c6
def M7:=oA n5 c9
def C4:=oO z9 e0
def Q2:=oO l5 e0
def C0:=oA d5 c7
def r8:=oA d5 c6
def y1:=oD d5 c6
def C2:=oA d5 c5
def y2:=oD d5 c5
def s1:=oA d5 c9
def w8:=oA d5 u4
def T4:=oA n7 f3
def D8:=oO l8 p3
def T7:=oA l8 d0
def T1:=oA l8 d7
def F3:=oO w3 e0
def D3:=oO A4 e0
def R7:=oO l6 e0
def C9:=oA d6 c8
def s0:=oA d6 c6
def y3:=oD d6 c6
def D1:=oA d6 c5
def y4:=oD d6 c5
def s2:=oA d6 c9
def w9:=oA d6 u4
def T5:=oA n8 f3
def D9:=oO l9 p4
def T9:=oA l9 d0
def T2:=oA l9 d7
def F4:=oO w4 e0
def v1:=oO o9 p5
def T6:=oA N6 f3
def J9:=oA I1 f3
def w5:=oO v9 b0
def K1:=oO I2 H7
def S8:=oO N9 b0
def T3:=oA w1 c6
def J5:=oA i6 c6
def J6:=oD i6 c6
def Q1:=oO e3 c6
def E5:=oO e3 b0
def v2:=oO e3 K7
def q3:=oO A8 b0
def x4:=oO i3 b0
def V5:=oO i3 a0
def k6:=oO j2 b0
def V6:=oO C3 i8
def W2:=oO C3 j5
def X1:=oO C3 k8
def X2:=oO C3 p8
def U8:=oO C3 j6
def W3:=oA D0 c5
def W4:=oA D0 g9
def I7:=oO o6 c6
def I8:=oO o6 c5
def K3:=oO I9 j9
def V2:=oO B3 C3
def R6:=oO e4 c6
def F2:=oO e4 b0
def v3:=oO e4 K7
def q4:=oO A9 b0
def x5:=oO i4 b0
def W7:=oO i4 a0
def W8:=oO D2 i5
def W9:=oO D2 n0
def X4:=oO D2 m7
def W5:=oO D2 B2
def V0:=oA C1 c5
def V1:=oA C1 h9
def k7:=oO j3 b0
def J0:=oO o8 c6
def J1:=oO o8 c5
def K5:=oO J2 j9
def E2:=oO j1 w3
def E9:=oO j1 w4
def s3:=oO h8 B0
def s4:=oO h8 B1
def U1:=oA w2 f2
def E3:=oO r6 w3
def F0:=oO r6 w4
def U6:=oO e5 w3
def V9:=oO e5 w4
def V4:=oO m0 d3
def W6:=oO m0 d4
def J8:=oD c6 e9
def K2:=oD s7 j9
def U7:=oA s7 e4
def K4:=oD s8 j9
def W0:=oA s8 e3
def V7:=oA B5 s7
def U2:=oA B5 s8
def E1:=oA r7 K8
def E8:=oA r9 K8
def E4:=oO C2 b0
def X5:=oO C2 j0
def X0:=oO T7 b0
def F1:=oO D1 b0
def X6:=oO D1 i9
def X3:=oO T9 b0
def F5:=oA q3 a0
def F6:=oA q4 a0
def b0_T : Nat := 0xfec0fec0fec0fec0fec0fec0fec0fec0
def b0_R : List Nat := [0, 1, 2, 3]
def b0_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem b0_B : baseOK b0_T b0_R b0_E = true := by decide +kernel
def b0_Z : List SliceD := []
theorem b0_Y : ∀ s ∈ b0_Z, SliceN true b0_R b0_T s := by
  intro s h; cases h
def b0_C : List (Nat × List (Nat × Nat × Nat)) := []
def b0_t : Tabs := (b0_C.map (mkCut true b0_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x3e003e003e003e003e003e003e003e000000000000000000000000000000000012c012c012c012c012c012c012c012c00000000000000000000000000000000004c004c004c004c004c004c004c004c00000000000000000000000000000000002400240024002400240024002400240))
theorem b0_W : TabsP true b0_R b0_T b0_t := ⟨cutsGood b0_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b0_d : List Nat := [738]
def b0_P : List Nat := []
noncomputable def b0_D4 : List StD := ([
([c8,c7,c6,c5],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
noncomputable def b0_D3 : List StD := ([
([F8,c7,c6,c5],0x1000000),
([F7,c7,c6,c5],0x1000000),
([x6,c7,c6,c5],0x1000000),
([i5,c7,c6,c5],0x1000000),
([c7,f8,c6,c5],0x1000000),
([c7,c6,o5,c5],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
noncomputable def b0_D2 : List StD := ([
([G0,c6,c5],0x1000),
([n0,c6,c5],0x1000),
([c7,F9,c5],0x1000),
([c7,q5,c5],0x1000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
def b0_D1 : List StD := []
theorem b0_I1 : LevelN true b0_T 1 b0_D1 := by intro s h; cases h
theorem b0_C2x0:lv true b0_T b0_t 1 b0_D1 b0_D2 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_I2 : LevelN true b0_T 2 b0_D2 := levelStep b0_B b0_W b0_I1 (chunks 24 b0_D2 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C2x0
  ))
theorem b0_C3x0:lv true b0_T b0_t 2 b0_D2 b0_D3 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_I3 : LevelN true b0_T 3 b0_D3 := levelStep b0_B b0_W b0_I2 (chunks 24 b0_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C3x0
  ))
theorem b0_C4x0:lv true b0_T b0_t 3 b0_D3 b0_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_I4 : LevelN true b0_T 4 b0_D4 := levelStep b0_B b0_W b0_I3 (chunks 24 b0_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C4x0
  ))
theorem b0_L : LowN true b0_R b0_T 5 := lowSearch b0_B b0_I4 (by decide +kernel)
def b1_T : Nat := 0xfc80fc80fc80fc80fc80fc80fc80fc80
def b1_R : List Nat := [0, 1, 2, 3]
def b1_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10)]
theorem b1_B : baseOK b1_T b1_R b1_E = true := by decide +kernel
def b1_Z : List SliceD := []
theorem b1_Y : ∀ s ∈ b1_Z, SliceN true b1_R b1_T s := by
  intro s h; cases h
def b1_C : List (Nat × List (Nat × Nat × Nat)) := []
def b1_t : Tabs := (b1_C.map (mkCut true b1_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x7c007c007c007c007c007c007c007c000000000000000000000000000000000034803480348034803480348034803480000000000000000000000000000000000c800c800c800c800c800c800c800c800000000000000000000000000000000004800480048004800480048004800480))
theorem b1_W : TabsP true b1_R b1_T b1_t := ⟨cutsGood b1_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b1_d : List Nat := [738]
def b1_P : List Nat := []
noncomputable def b1_D4 : List StD := ([
([c8,c7,c6,c5],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P b1_d 900 p.2 b1_d)
noncomputable def b1_D3 : List StD := ([
([G3,c7,c6,c5],0x1000000),
([G1,c7,c6,c5],0x1000000),
([G2,c7,c6,c5],0x1000000),
([g0,c7,c6,c5],0x1000000),
([f4,c7,c6,c5],0x1000000),
([c7,c6,c5,g9],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P b1_d 900 p.2 b1_d)
noncomputable def b1_D2 : List StD := ([
([G4,c7,c5],0x1000),
([c7,G6,c5],0x1000),
([G5,c6,c5],0x1000),
([k8,c6,c5],0x1000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P b1_d 900 p.2 b1_d)
def b1_D1 : List StD := []
theorem b1_I1 : LevelN true b1_T 1 b1_D1 := by intro s h; cases h
theorem b1_C2x0:lv true b1_T b1_t 1 b1_D1 b1_D2 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b1_I2 : LevelN true b1_T 2 b1_D2 := levelStep b1_B b1_W b1_I1 (chunks 24 b1_D2 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b1_C2x0
  ))
theorem b1_C3x0:lv true b1_T b1_t 2 b1_D2 b1_D3 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b1_I3 : LevelN true b1_T 3 b1_D3 := levelStep b1_B b1_W b1_I2 (chunks 24 b1_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b1_C3x0
  ))
theorem b1_C4x0:lv true b1_T b1_t 3 b1_D3 b1_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b1_I4 : LevelN true b1_T 4 b1_D4 := levelStep b1_B b1_W b1_I3 (chunks 24 b1_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b1_C4x0
  ))
theorem b1_L : LowN true b1_R b1_T 5 := lowSearch b1_B b1_I4 (by decide +kernel)
def b2_T : Nat := 0xe800e800e800e800e800e800e800e800
def b2_R : List Nat := [0, 1, 2, 3]
def b2_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,9,13),(3,3,11)]
theorem b2_B : baseOK b2_T b2_R b2_E = true := by decide +kernel
def b2_Z : List SliceD := []
theorem b2_Y : ∀ s ∈ b2_Z, SliceN true b2_R b2_T s := by
  intro s h; cases h
def b2_C : List (Nat × List (Nat × Nat × Nat)) := []
def b2_t : Tabs := (b2_C.map (mkCut true b2_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0xe800e800e800e800e800e800e800e800000000000000000000000000000000006800680068006800680068006800680000000000000000000000000000000000480048004800480048004800480048000000000000000000000000000000000028002800280028002800280028002800))
theorem b2_W : TabsP true b2_R b2_T b2_t := ⟨cutsGood b2_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b2_d : List Nat := [738]
def b2_P : List Nat := []
noncomputable def b2_D4 : List StD := ([
([c8,c7,c6,c5],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P b2_d 900 p.2 b2_d)
noncomputable def b2_D3 : List StD := ([
([G8,c8,c7,c5],0x1000000),
([c8,c7,k4,c5],0x1000000),
([G7,c8,c6,c5],0x1000000),
([c8,i8,c6,c5],0x1000000),
([x6,c7,c6,c5],0x1000000),
([i5,c7,c6,c5],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P b2_d 900 p.2 b2_d)
noncomputable def b2_D2 : List StD := ([
([c8,i8,k4],0x1000),
([i5,c7,k4],0x1000),
([i5,i8,c6],0x1000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P b2_d 900 p.2 b2_d)
def b2_D1 : List StD := []
theorem b2_I1 : LevelN true b2_T 1 b2_D1 := by intro s h; cases h
theorem b2_C2x0:lv true b2_T b2_t 1 b2_D1 b2_D2 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b2_I2 : LevelN true b2_T 2 b2_D2 := levelStep b2_B b2_W b2_I1 (chunks 24 b2_D2 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b2_C2x0
  ))
theorem b2_C3x0:lv true b2_T b2_t 2 b2_D2 b2_D3 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b2_I3 : LevelN true b2_T 3 b2_D3 := levelStep b2_B b2_W b2_I2 (chunks 24 b2_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b2_C3x0
  ))
theorem b2_C4x0:lv true b2_T b2_t 3 b2_D3 b2_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b2_I4 : LevelN true b2_T 4 b2_D4 := levelStep b2_B b2_W b2_I3 (chunks 24 b2_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b2_C4x0
  ))
theorem b2_L : LowN true b2_R b2_T 5 := lowSearch b2_B b2_I4 (by decide +kernel)
def b3_T : Nat := 0xfffffff0ee800000fffffff0ee800000
def b3_R : List Nat := [0, 1, 2, 3, 4, 5]
def b3_E : List (Nat × Nat × Nat) := [(0,22,23),(1,21,23),(2,19,23),(3,17,25),(4,7,23),(5,4,36)]
theorem b3_B : baseOK b3_T b3_R b3_E = true := by decide +kernel
theorem b3_S0 : SliceN true b3_R b3_T (0x4444444444444444,5,[2, 3, 4, 5]) := mkSlice (w:=2) b3_B b0_B b0_L (by decide +kernel)
theorem b3_S1 : SliceN true b3_R b3_T (0x2222222222222222,5,[2, 3, 4, 5]) := mkSlice (w:=1) b3_B b0_B b0_L (by decide +kernel)
theorem b3_S2 : SliceN true b3_R b3_T (0x505050505050505,5,[1, 3, 4, 5]) := mkSlice (w:=0) b3_B b1_B b1_L (by decide +kernel)
theorem b3_S3 : SliceN true b3_R b3_T (0xaa00aa00aa00aa,5,[1, 2, 4, 5]) := mkSlice (w:=1) b3_B b1_B b1_L (by decide +kernel)
theorem b3_S4 : SliceN true b3_R b3_T (0x303030303030303,5,[0, 3, 4, 5]) := mkSlice (w:=0) b3_B b1_B b1_L (by decide +kernel)
theorem b3_S5 : SliceN true b3_R b3_T (0xcc00cc00cc00cc,5,[0, 2, 4, 5]) := mkSlice (w:=2) b3_B b1_B b1_L (by decide +kernel)
theorem b3_S6 : SliceN true b3_R b3_T (0xf0f0f0f0,5,[0, 1, 3, 4]) := mkSlice (w:=4) b3_B b2_B b2_L (by decide +kernel)
theorem b3_S7 : SliceN true b3_R b3_T (0xffff0000,5,[2, 0, 1, 3]) := mkSlice (w:=16) b3_B b1_B b1_L (by decide +kernel)
def b3_Z : List SliceD := [(0x4444444444444444,5,[2, 3, 4, 5]),(0x2222222222222222,5,[2, 3, 4, 5]),(0x505050505050505,5,[1, 3, 4, 5]),(0xaa00aa00aa00aa,5,[1, 2, 4, 5]),(0x303030303030303,5,[0, 3, 4, 5]),(0xcc00cc00cc00cc,5,[0, 2, 4, 5]),(0xf0f0f0f0,5,[0, 1, 3, 4]),(0xffff0000,5,[2, 0, 1, 3])]
theorem b3_Y : ∀ s ∈ b3_Z, SliceN true b3_R b3_T s := by
  unfold b3_Z
  simp only [List.forall_mem_cons]
  exact ⟨b3_S0,b3_S1,b3_S2,b3_S3,b3_S4,b3_S5,b3_S6,b3_S7,by simp⟩
def b3_C : List (Nat × List (Nat × Nat × Nat)) := [(7,[]),(6,[]),(0,[]),(1,[]),(3,[]),(2,[]),(5,[]),(4,[]),(6,[(3,2,3)]),(7,[(1,0,3)]),(6,[(0,0,3)]),(6,[(0,1,3)]),(7,[(2,0,3)])]
def b3_t : Tabs := (b3_C.map (mkCut true b3_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32)],0x117ffff000000000117ffff00000000000000000000000000000000000000000000f1170ee800000000f1170ee8000000000000000000000000000000000000000000f106e80000000000f106e80000000000000000000000000000000000000000000f006800000000000f00680000000000000000000000000000000000000000000304480000000000030448000000000000000000000000000000000000000000010228000000000001022800000))
theorem b3_W : TabsP true b3_R b3_T b3_t := ⟨cutsGood b3_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b3_d : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,738]
def b3_P : List Nat := [12]
noncomputable def b3_D8 : List StD := ([
([c8,c7,c6,c5,b0,a0],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
noncomputable def b3_D7 : List StD := ([
([j9,c8,c7,c5,b0,a0],0x10100000000000000),
([H2,c8,c6,c5,b0,a0],0x1000000000000000),
([H1,c8,c6,c5,b0,a0],0x1000000000000000),
([c8,g5,c6,c5,b0,a0],0x1000000000000000),
([H0,c7,c6,c5,b0,a0],0x1000000000000000),
([G9,c7,c6,c5,b0,a0],0x1000000000000000),
([g4,c7,c6,c5,b0,a0],0x1000000000000000),
([c8,c7,c5,c9,b0,a0],0x1000000000000000),
([c7,c6,c5,b0,a0,j7],0x1000000000000000),
([c8,c6,c5,b0,a0,j8],0x1000000000000000),
([s5,c8,c7,c6,c5,b0,a0],0x1000000000000000000000),
([c8,c7,c6,c5,b0,a0,f2],0x1000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
noncomputable def b3_D6 : List StD := ([
([s5,c8,c7,c9,b0,a0],0x1000000000000000),
([c8,g5,c5,c9,b0,a0],0x1000000000000000),
([g4,c7,c5,c9,b0,a0],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
def b3_D5 : List StD := []
theorem b3_I5 : LevelN true b3_T 5 b3_D5 := by intro s h; cases h
theorem b3_C6x0:lv true b3_T b3_t 5 b3_D5 b3_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b3_I6 : LevelN true b3_T 6 b3_D6 := levelStep b3_B b3_W b3_I5 (chunks 24 b3_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b3_C6x0
  ))
theorem b3_C7x0:lv true b3_T b3_t 6 b3_D6 b3_D7 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b3_I7 : LevelN true b3_T 7 b3_D7 := levelStep b3_B b3_W b3_I6 (chunks 24 b3_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b3_C7x0
  ))
theorem b3_C8x0:lv true b3_T b3_t 7 b3_D7 b3_D8 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b3_I8 : LevelN true b3_T 8 b3_D8 := levelStep b3_B b3_W b3_I7 (chunks 24 b3_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b3_C8x0
  ))
theorem b3_L : LowN true b3_R b3_T 9 := lowSearch b3_B b3_I8 (by decide +kernel)
def b4_T : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def b4_R : List Nat := [0, 1, 2]
def b4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem b4_B : baseOK b4_T b4_R b4_E = true := by decide +kernel
def b4_Z : List SliceD := []
theorem b4_Y : ∀ s ∈ b4_Z, SliceN true b4_R b4_T s := by
  intro s h; cases h
def b4_C : List (Nat × List (Nat × Nat × Nat)) := []
def b4_t : Tabs := (b4_C.map (mkCut true b4_Z),[],[],([(0,1),(0,2),(0,4)],0x6060606060606060606060606060606000000000000000000000000000000000484848484848484848484848484848480000000000000000000000000000000028282828282828282828282828282828))
theorem b4_W : TabsP true b4_R b4_T b4_t := ⟨cutsGood b4_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b4_d : List Nat := []
def b4_P : List Nat := []
noncomputable def b4_D3 : List StD := ([
([c8,c7,c6],0x1000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P b4_d 900 p.2 b4_d)
def b4_D2 : List StD := []
theorem b4_I2 : LevelN true b4_T 2 b4_D2 := by intro s h; cases h
theorem b4_C3x0:lv true b4_T b4_t 2 b4_D2 b4_D3 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b4_I3 : LevelN true b4_T 3 b4_D3 := levelStep b4_B b4_W b4_I2 (chunks 24 b4_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b4_C3x0
  ))
theorem b4_L : LowN true b4_R b4_T 4 := lowSearch b4_B b4_I3 (by decide +kernel)
def b5_T : Nat := 0xfffcf800fffcf800fffcf800fffcf800
def b5_R : List Nat := [0, 1, 2, 3, 4]
def b5_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11),(4,2,18)]
theorem b5_B : baseOK b5_T b5_R b5_E = true := by decide +kernel
theorem b5_S0 : SliceN true b5_R b5_T (0x11111111,4,[2, 3, 4]) := mkSlice (w:=0) b5_B b4_B b4_L (by decide +kernel)
theorem b5_S1 : SliceN true b5_R b5_T (0xf0f0f0f,5,[0, 1, 3, 4]) := mkSlice (w:=0) b5_B b1_B b1_L (by decide +kernel)
theorem b5_S2 : SliceN true b5_R b5_T (0x22222222,4,[2, 3, 4]) := mkSlice (w:=1) b5_B b4_B b4_L (by decide +kernel)
def b5_Z : List SliceD := [(0x11111111,4,[2, 3, 4]),(0xf0f0f0f,5,[0, 1, 3, 4]),(0x22222222,4,[2, 3, 4])]
theorem b5_Y : ∀ s ∈ b5_Z, SliceN true b5_R b5_T s := by
  unfold b5_Z
  simp only [List.forall_mem_cons]
  exact ⟨b5_S0,b5_S1,b5_S2,by simp⟩
def b5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def b5_t : Tabs := (b5_C.map (mkCut true b5_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x7fc000007fc000007fc000007fc0000000000000000000000000000000000000304f8000304f8000304f8000304f800000000000000000000000000000000000030780000307800003078000030780000000000000000000000000000000000000c1800000c1800000c1800000c18000000000000000000000000000000000000040800000408000004080000040800))
theorem b5_W : TabsP true b5_R b5_T b5_t := ⟨cutsGood b5_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b5_d : List Nat := [0,1,2,738]
def b5_P : List Nat := []
noncomputable def b5_D6 : List StD := ([
([c8,c7,c6,c5,b0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
noncomputable def b5_D5 : List StD := ([
([x8,c8,c7,c6,c5,b0],0x1000000000000000),
([s5,c8,c7,c6,c5,b0],0x1000000000000000),
([c8,c7,c6,q6,c5,b0],0x1000000000000000),
([c8,c7,c6,c5,b0,x7],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
noncomputable def b5_D4 : List StD := ([
([x8,s5,c8,c7,c6],0x10000000000),
([H5,c8,c7,c5,b0],0x10000000000),
([H4,c8,c6,c5,b0],0x10000000000),
([c8,c6,c5,H3,b0],0x10000000000),
([c8,c7,c5,x9,b0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
def b5_D3 : List StD := []
theorem b5_I3 : LevelN true b5_T 3 b5_D3 := by intro s h; cases h
theorem b5_C4x0:lv true b5_T b5_t 3 b5_D3 b5_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_I4 : LevelN true b5_T 4 b5_D4 := levelStep b5_B b5_W b5_I3 (chunks 24 b5_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C4x0
  ))
theorem b5_C5x0:lv true b5_T b5_t 4 b5_D4 b5_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_I5 : LevelN true b5_T 5 b5_D5 := levelStep b5_B b5_W b5_I4 (chunks 24 b5_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C5x0
  ))
theorem b5_C6x0:lv true b5_T b5_t 5 b5_D5 b5_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_I6 : LevelN true b5_T 6 b5_D6 := levelStep b5_B b5_W b5_I5 (chunks 24 b5_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C6x0
  ))
theorem b5_L : LowN true b5_R b5_T 7 := lowSearch b5_B b5_I6 (by decide +kernel)
def b6_T : Nat := 0xffffffe8ffffffe8ffffffe8ffffffe8
def b6_R : List Nat := [0, 1, 2, 3, 4]
def b6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8),(4,0,16)]
theorem b6_B : baseOK b6_T b6_R b6_E = true := by decide +kernel
theorem b6_S0 : SliceN true b6_R b6_T (0xff,4,[0, 1, 2]) := mkSlice (w:=0) b6_B b4_B b4_L (by decide +kernel)
def b6_Z : List SliceD := [(0xff,4,[0, 1, 2])]
theorem b6_Y : ∀ s ∈ b6_Z, SliceN true b6_R b6_T s := by
  unfold b6_Z
  simp only [List.forall_mem_cons]
  exact ⟨b6_S0,by simp⟩
def b6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b6_t : Tabs := (b6_C.map (mkCut true b6_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x1700000017000000170000001700000000000000000000000000000000000000001700000017000000170000001700000000000000000000000000000000000000016000000160000001600000016000000000000000000000000000000000000000480000004800000048000000480000000000000000000000000000000000000028000000280000002800000028))
theorem b6_W : TabsP true b6_R b6_T b6_t := ⟨cutsGood b6_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b6_d : List Nat := []
def b6_P : List Nat := [0]
noncomputable def b6_D5 : List StD := ([
([c8,c7,c6,c5,b0],0x101010101010010100)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P b6_d 900 p.2 b6_d)
def b6_D4 : List StD := []
theorem b6_I4 : LevelN true b6_T 4 b6_D4 := by intro s h; cases h
theorem b6_C5x0:lv true b6_T b6_t 4 b6_D4 b6_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b6_I5 : LevelN true b6_T 5 b6_D5 := levelStep b6_B b6_W b6_I4 (chunks 24 b6_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b6_C5x0
  ))
theorem b6_L : LowN true b6_R b6_T 6 := lowSearch b6_B b6_I5 (by decide +kernel)
def b7_T : Nat := 0xffe80000ffe80000ffe80000ffe80000
def b7_R : List Nat := [0, 1, 2, 3, 4]
def b7_E : List (Nat × Nat × Nat) := [(0,18,19),(1,17,19),(2,17,21),(3,16,24),(4,3,19)]
theorem b7_B : baseOK b7_T b7_R b7_E = true := by decide +kernel
theorem b7_S0 : SliceN true b7_R b7_T (0xff00ff,5,[0, 1, 2, 4]) := mkSlice (w:=0) b7_B b2_B b2_L (by decide +kernel)
def b7_Z : List SliceD := [(0xff00ff,5,[0, 1, 2, 4])]
theorem b7_Y : ∀ s ∈ b7_Z, SliceN true b7_R b7_T s := by
  unfold b7_Z
  simp only [List.forall_mem_cons]
  exact ⟨b7_S0,by simp⟩
def b7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b7_t : Tabs := (b7_C.map (mkCut true b7_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0xffe80000ffe80000ffe80000ffe800000000000000000000000000000000000017e8000017e8000017e8000017e80000000000000000000000000000000000000168000001680000016800000168000000000000000000000000000000000000004800000048000000480000004800000000000000000000000000000000000000280000002800000028000000280000))
theorem b7_W : TabsP true b7_R b7_T b7_t := ⟨cutsGood b7_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b7_d : List Nat := []
def b7_P : List Nat := [0]
noncomputable def b7_D5 : List StD := ([
([c8,c7,c6,c5,b0],0x101010101010010100)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P b7_d 900 p.2 b7_d)
def b7_D4 : List StD := []
theorem b7_I4 : LevelN true b7_T 4 b7_D4 := by intro s h; cases h
theorem b7_C5x0:lv true b7_T b7_t 4 b7_D4 b7_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_I5 : LevelN true b7_T 5 b7_D5 := levelStep b7_B b7_W b7_I4 (chunks 24 b7_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b7_C5x0
  ))
theorem b7_L : LowN true b7_R b7_T 6 := lowSearch b7_B b7_I5 (by decide +kernel)
def b8_T : Nat := 0xfffffc80fffffc80fffffc80fffffc80
def b8_R : List Nat := [0, 1, 2, 3, 4]
def b8_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10),(4,0,16)]
theorem b8_B : baseOK b8_T b8_R b8_E = true := by decide +kernel
theorem b8_S0 : SliceN true b8_R b8_T (0xffff,5,[0, 1, 2, 3]) := mkSlice (w:=0) b8_B b1_B b1_L (by decide +kernel)
def b8_Z : List SliceD := [(0xffff,5,[0, 1, 2, 3])]
theorem b8_Y : ∀ s ∈ b8_Z, SliceN true b8_R b8_T s := by
  unfold b8_Z
  simp only [List.forall_mem_cons]
  exact ⟨b8_S0,by simp⟩
def b8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b8_t : Tabs := (b8_C.map (mkCut true b8_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x37f0000037f0000037f0000037f00000000000000000000000000000000000000037c0000037c0000037c0000037c0000000000000000000000000000000000000034800000348000003480000034800000000000000000000000000000000000000c8000000c8000000c8000000c800000000000000000000000000000000000000480000004800000048000000480))
theorem b8_W : TabsP true b8_R b8_T b8_t := ⟨cutsGood b8_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b8_d : List Nat := []
def b8_P : List Nat := [0]
noncomputable def b8_D5 : List StD := ([
([c8,c7,c6,c5,b0],0x101010010001010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P b8_d 900 p.2 b8_d)
def b8_D4 : List StD := []
theorem b8_I4 : LevelN true b8_T 4 b8_D4 := by intro s h; cases h
theorem b8_C5x0:lv true b8_T b8_t 4 b8_D4 b8_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b8_I5 : LevelN true b8_T 5 b8_D5 := levelStep b8_B b8_W b8_I4 (chunks 24 b8_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C5x0
  ))
theorem b8_L : LowN true b8_R b8_T 6 := lowSearch b8_B b8_I5 (by decide +kernel)
def b9_T : Nat := 0xfc800000fc800000fc800000fc800000
def b9_R : List Nat := [0, 1, 2, 3, 4]
def b9_E : List (Nat × Nat × Nat) := [(0,22,23),(1,21,23),(2,19,23),(3,18,26),(4,7,23)]
theorem b9_B : baseOK b9_T b9_R b9_E = true := by decide +kernel
theorem b9_S0 : SliceN true b9_R b9_T (0xaaaaaaaa,5,[1, 2, 3, 4]) := mkSlice (w:=1) b9_B b2_B b2_L (by decide +kernel)
def b9_Z : List SliceD := [(0xaaaaaaaa,5,[1, 2, 3, 4])]
theorem b9_Y : ∀ s ∈ b9_Z, SliceN true b9_R b9_T s := by
  unfold b9_Z
  simp only [List.forall_mem_cons]
  exact ⟨b9_S0,by simp⟩
def b9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b9_t : Tabs := (b9_C.map (mkCut true b9_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0xfc800000fc800000fc800000fc800000000000000000000000000000000000007c8000007c8000007c8000007c8000000000000000000000000000000000000034800000348000003480000034800000000000000000000000000000000000000c8000000c8000000c8000000c8000000000000000000000000000000000000004800000048000000480000004800000))
theorem b9_W : TabsP true b9_R b9_T b9_t := ⟨cutsGood b9_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b9_d : List Nat := []
def b9_P : List Nat := [0]
noncomputable def b9_D5 : List StD := ([
([c8,c7,c6,c5,b0],0x101010010001010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b9_P b9_d 900 p.2 b9_d)
def b9_D4 : List StD := []
theorem b9_I4 : LevelN true b9_T 4 b9_D4 := by intro s h; cases h
theorem b9_C5x0:lv true b9_T b9_t 4 b9_D4 b9_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b9_I5 : LevelN true b9_T 5 b9_D5 := levelStep b9_B b9_W b9_I4 (chunks 24 b9_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b9_C5x0
  ))
theorem b9_L : LowN true b9_R b9_T 6 := lowSearch b9_B b9_I5 (by decide +kernel)
def b10_T : Nat := 0xfffffffffffffff0ffffee8000000000
def b10_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b10_E : List (Nat × Nat × Nat) := [(0,38,39),(1,37,39),(2,35,39),(3,33,41),(4,32,48),(5,7,39),(6,4,68)]
theorem b10_B : baseOK b10_T b10_R b10_E = true := by decide +kernel
theorem b10_S0 : SliceN true b10_R b10_T (0xffff0000ffff0000ffff0000ffff,9,[0, 1, 2, 3, 5, 6]) := mkSlice (w:=0) b10_B b3_B b3_L (by decide +kernel)
theorem b10_S1 : SliceN true b10_R b10_T (0x5050505050505050505050505050505,7,[1, 3, 4, 5, 6]) := mkSlice (w:=0) b10_B b5_B b5_L (by decide +kernel)
theorem b10_S2 : SliceN true b10_R b10_T (0xaa00aa00aa00aa00aa00aa00aa00aa,7,[1, 2, 4, 5, 6]) := mkSlice (w:=1) b10_B b5_B b5_L (by decide +kernel)
theorem b10_S3 : SliceN true b10_R b10_T (0xaaaa0000aaaa0000aaaa0000aaaa,7,[1, 2, 3, 5, 6]) := mkSlice (w:=1) b10_B b5_B b5_L (by decide +kernel)
theorem b10_S4 : SliceN true b10_R b10_T (0x3030303030303030303030303030303,7,[0, 3, 4, 5, 6]) := mkSlice (w:=0) b10_B b5_B b5_L (by decide +kernel)
theorem b10_S5 : SliceN true b10_R b10_T (0xcc00cc00cc00cc00cc00cc00cc00cc,7,[0, 2, 4, 5, 6]) := mkSlice (w:=2) b10_B b5_B b5_L (by decide +kernel)
theorem b10_S6 : SliceN true b10_R b10_T (0xcccc0000cccc0000cccc0000cccc,7,[0, 2, 3, 5, 6]) := mkSlice (w:=2) b10_B b5_B b5_L (by decide +kernel)
theorem b10_S7 : SliceN true b10_R b10_T (0x10001000100010001000100010001,4,[4, 5, 6]) := mkSlice (w:=0) b10_B b4_B b4_L (by decide +kernel)
theorem b10_S8 : SliceN true b10_R b10_T (0xf0f0f0f000000000f0f0f0f000000000,6,[0, 1, 3, 4, 6]) := mkSlice (w:=36) b10_B b6_B b6_L (by decide +kernel)
theorem b10_S9 : SliceN true b10_R b10_T (0xf0f0f0f0f0f0f0f0,6,[0, 1, 3, 4, 5]) := mkSlice (w:=4) b10_B b7_B b7_L (by decide +kernel)
theorem b10_S10 : SliceN true b10_R b10_T (0xffff000000000000ffff00000000,6,[2, 0, 1, 3, 6]) := mkSlice (w:=32) b10_B b8_B b8_L (by decide +kernel)
theorem b10_S11 : SliceN true b10_R b10_T (0xffff0000ffff,6,[2, 0, 1, 3, 5]) := mkSlice (w:=0) b10_B b9_B b9_L (by decide +kernel)
theorem b10_S12 : SliceN true b10_R b10_T (0xffffffff00000000,6,[2, 0, 1, 3, 4]) := mkSlice (w:=32) b10_B b8_B b8_L (by decide +kernel)
def b10_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,9,[0, 1, 2, 3, 5, 6]),(0x5050505050505050505050505050505,7,[1, 3, 4, 5, 6]),(0xaa00aa00aa00aa00aa00aa00aa00aa,7,[1, 2, 4, 5, 6]),(0xaaaa0000aaaa0000aaaa0000aaaa,7,[1, 2, 3, 5, 6]),(0x3030303030303030303030303030303,7,[0, 3, 4, 5, 6]),(0xcc00cc00cc00cc00cc00cc00cc00cc,7,[0, 2, 4, 5, 6]),(0xcccc0000cccc0000cccc0000cccc,7,[0, 2, 3, 5, 6]),(0x10001000100010001000100010001,4,[4, 5, 6]),(0xf0f0f0f000000000f0f0f0f000000000,6,[0, 1, 3, 4, 6]),(0xf0f0f0f0f0f0f0f0,6,[0, 1, 3, 4, 5]),(0xffff000000000000ffff00000000,6,[2, 0, 1, 3, 6]),(0xffff0000ffff,6,[2, 0, 1, 3, 5]),(0xffffffff00000000,6,[2, 0, 1, 3, 4])]
theorem b10_Y : ∀ s ∈ b10_Z, SliceN true b10_R b10_T s := by
  unfold b10_Z
  simp only [List.forall_mem_cons]
  exact ⟨b10_S0,b10_S1,b10_S2,b10_S3,b10_S4,b10_S5,b10_S6,b10_S7,b10_S8,b10_S9,b10_S10,b10_S11,b10_S12,by simp⟩
def b10_C : List (Nat × List (Nat × Nat × Nat)) := [(8,[]),(12,[]),(7,[]),(9,[]),(2,[]),(1,[]),(10,[]),(4,[]),(5,[]),(11,[]),(12,[(2,0,3)]),(10,[(2,0,3)]),(0,[]),(0,[(0,0,4)]),(5,[(0,0,3)]),(3,[]),(4,[(3,0,3)]),(5,[(3,0,3)]),(4,[(1,0,4)]),(5,[(1,0,4)]),(0,[(2,0,5)]),(5,[(2,0,4)]),(0,[(0,1,4)]),(2,[(0,0,3)]),(6,[]),(1,[(3,0,3)]),(2,[(3,0,3)]),(1,[(1,0,4)]),(2,[(1,0,4)]),(0,[(2,1,5)]),(2,[(2,0,4)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(3,2,4)]),(0,[(1,2,5)]),(0,[(3,3,4)]),(0,[(1,3,5)]),(1,[(0,3,4)]),(2,[(0,3,4)]),(5,[(0,3,4)]),(1,[(1,3,4)]),(2,[(1,3,4)]),(5,[(1,3,4)]),(0,[(2,4,5)]),(1,[(2,3,4)]),(2,[(2,3,4)]),(5,[(2,3,4)]),(1,[(3,3,4)]),(2,[(3,3,4)]),(5,[(3,3,4)]),(0,[(0,0,4),(1,5,6)]),(5,[(0,0,3),(1,4,5)]),(6,[(0,0,3)]),(0,[(0,0,4),(2,1,5)]),(0,[(0,0,4),(1,2,3)]),(0,[(0,0,4),(1,3,5)]),(8,[(2,0,4)]),(4,[(3,0,3),(1,4,5)]),(5,[(3,0,3),(1,4,5)]),(3,[(1,0,4)]),(3,[(2,0,4)]),(3,[(0,0,3)]),(3,[(3,0,3)]),(8,[(1,0,4)]),(4,[(1,0,4),(0,3,5)]),(5,[(1,0,4),(0,3,5)]),(0,[(2,0,5),(2,4,6)]),(5,[(2,0,4),(2,3,5)]),(0,[(2,0,5),(0,1,4)]),(6,[(2,0,4)]),(0,[(2,0,5),(1,2,3)]),(0,[(2,0,5),(3,3,4)]),(0,[(0,1,4),(1,5,6)]),(2,[(0,0,3),(1,4,5)]),(0,[(0,1,4),(1,2,3)]),(0,[(0,1,4),(1,3,5)]),(1,[(3,0,3),(1,4,5)]),(2,[(3,0,3),(1,4,5)]),(8,[(2,1,4)]),(1,[(1,0,4),(0,3,5)]),(2,[(1,0,4),(0,3,5)]),(8,[(1,1,4)]),(0,[(2,1,5),(2,4,6)]),(2,[(2,0,4),(2,3,5)]),(0,[(2,1,5),(1,2,3)]),(0,[(2,1,5),(3,3,4)]),(0,[(1,2,3),(0,0,6)]),(2,[(0,0,1)]),(0,[(1,2,3),(0,1,6)]),(0,[(1,2,3),(3,3,4)]),(9,[(3,2,4)]),(0,[(1,2,3),(1,3,5)]),(8,[(1,2,4)]),(12,[(1,0,3)]),(0,[(1,2,3),(2,4,5)]),(11,[(2,0,3)]),(0,[(2,2,3),(2,4,5)]),(2,[(3,1,3)]),(5,[(3,1,3)]),(0,[(3,2,4),(1,3,6)]),(0,[(1,2,5),(3,3,6)]),(0,[(3,3,4),(1,5,6)]),(0,[(3,3,4),(3,5,6)]),(0,[(3,3,4),(2,4,5)]),(0,[(1,3,5),(0,4,6)]),(2,[(0,3,4),(1,1,5)]),(5,[(0,3,4),(1,1,5)]),(1,[(0,3,4),(1,1,5)]),(4,[(0,3,4),(1,1,5)]),(3,[(0,3,4)]),(1,[(0,3,4),(1,2,5)]),(5,[(0,3,4),(1,2,5)]),(1,[(0,3,4),(1,3,4)]),(2,[(0,3,4),(1,3,4)]),(5,[(0,3,4),(1,3,4)]),(2,[(1,3,4),(3,1,5)]),(5,[(1,3,4),(3,1,5)]),(1,[(1,3,4),(3,1,5)]),(4,[(1,3,4),(3,1,5)]),(3,[(1,3,4)]),(1,[(1,3,4),(3,2,5)]),(5,[(1,3,4),(3,2,5)]),(1,[(2,3,4),(3,3,4)]),(2,[(2,3,4),(3,3,4)]),(5,[(2,3,4),(3,3,4)]),(0,[(0,0,4),(1,5,6),(1,2,3)]),(0,[(0,0,4),(1,5,6),(3,2,7)]),(9,[(0,0,4)]),(0,[(0,0,4),(1,5,6),(1,3,5)]),(0,[(0,0,4),(1,2,3),(1,3,5)]),(0,[(2,0,5),(2,4,6),(1,2,3)]),(0,[(2,0,5),(2,4,6),(1,2,7)]),(9,[(3,0,4)]),(0,[(2,0,5),(1,2,3),(3,3,4)]),(0,[(0,1,4),(1,5,6),(1,2,3)]),(0,[(0,1,4),(1,5,6),(3,2,7)]),(9,[(0,1,4)]),(0,[(0,1,4),(1,5,6),(1,3,5)]),(0,[(0,1,4),(1,2,3),(1,3,5)]),(0,[(2,1,5),(2,4,6),(1,2,3)]),(0,[(2,1,5),(2,4,6),(1,2,7)]),(9,[(3,1,4)]),(0,[(2,1,5),(1,2,3),(3,3,4)]),(0,[(1,2,3),(3,3,4),(1,5,7)]),(0,[(1,2,3),(3,3,4),(3,5,7)]),(0,[(1,2,3),(3,3,4),(2,4,5)]),(0,[(1,2,3),(1,3,5),(0,4,7)]),(8,[(2,2,4)]),(9,[(0,2,4)]),(3,[(0,3,4),(1,3,4)]),(1,[(0,3,4),(1,2,5),(1,3,4)]),(5,[(0,3,4),(1,2,5),(1,3,4)]),(1,[(0,3,4),(1,3,4),(3,5,6)]),(2,[(0,3,4),(1,3,4),(3,5,6)]),(5,[(0,3,4),(1,3,4),(3,5,6)]),(0,[(0,0,4),(1,5,6),(1,2,3),(1,3,5)]),(0,[(0,1,4),(1,5,6),(1,2,3),(1,3,5)])]
def b10_t : Tabs := (b10_C.map (mkCut true b10_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,64),(0,28)],0xf0000110ffffee8000000000000000000000000000000000000000000000117ffffffff00000000000000000000000000000000000000000000000000000000f00001170ffffee80000000000000000000000000000000000000000000000000000f0000117fee8000000000000000000000000000000000000000000000000000000f0000116e80000000000000000000000000000000000000000000000000000000f0000106800000000000000000000000000000000000000000000000000000003000004480000000000000000000000000000000000000000000000000000000100000228000000000))
theorem b10_W : TabsP true b10_R b10_T b10_t := ⟨cutsGood b10_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b10_d : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,738]
def b10_P : List Nat := [95,90,93,92,15,24,23,41,63,30,28,81,26,38,25,27,56,45,14,21,78,51,73,31,12,127,136,16,18,40,37,94,32,44,96,101,35,36,43,126,67,135,83,143,50,55,19,71,72,85,89,91,48,102,103,104,13,20,22,29,125,129,131,133,134,140,142,144,145,146,115,117,52,53,54,17,59,60,61,62,66,68,69,70,75,82,84,100,39,33,34,128,130,132,137,138,139,141,153,74,76,79,86,105,113,42,123,147,149,150,88,47,99,107,109,110,119,120,155,156,148,151,152,154,57,58,64,65,77,80,87,97,98,106,108,111,112,114,116,118,121,122,124,46,49]
noncomputable def b10_D10 : List StD := ([
([c8,c7,c6,c5,b0,a0,c0],0x1003903900039000390000390000039000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P b10_d 900 p.2 b10_d)
noncomputable def b10_D9 : List StD := ([
([j9,c8,c7,c5,b0,a0,c0],0x100490490004900000000000049000),
([l0,c8,c6,c5,b0,a0,c0],0x10007c0007c0007c001a01a07c000007c000),
([q8,c8,c6,c5,b0,a0,c0],0x1006000060006001f1d01f1d06000006000),
([k9,c7,c6,c5,b0,a0,c0],0x10007a0007a0007a002c02c07a000007a000),
([q7,c7,c6,c5,b0,a0,c0],0x1005000050005003c19c03c19c05000005000),
([c8,d4,c6,c5,b0,a0,c0],0x1007b00007b0007b00007b00070707b000),
([d3,c7,c6,c5,b0,a0,c0],0x1007900007900079002b02b0790000079000),
([c8,c7,c5,c9,b0,a0,c0],0x1003803800038000380000380000038000),
([c7,c6,c5,b0,a0,c0,d1],0x10000500500005000050003d5f03d5f0500),
([c8,c6,c5,b0,a0,c0,d2],0x1000060060000600006000281b0281b0600),
([l4,c8,c7,c6,c5,b0,a0,c0],0x10004f0004f0004f04a0004f02a2a804a0004f02a04a04a2a0004f0000),
([s6,c8,c7,c6,c5,b0,a0,c0],0x1000000000000006d2a9000006d001e86d0000000),
([g8,c8,c7,c6,c5,b0,a0,c0],0x1004d00004d0004d00004d000004d0000004d0000),
([H8,c8,c7,c6,c5,b0,a0,c0],0x10000000000000000000000000000),
([H6,c8,c7,c6,c5,b0,a0,c0],0x10000001ba00000001ba000001ba0000001ba0000),
([H7,c8,c7,c6,c5,b0,a0,c0],0x10000000000000000000000000000),
([c8,c7,c6,c5,c9,b0,a0,c0],0x1000000000380000000000000000000),
([c8,c7,c6,c5,b0,e0,a0,c0],0x100000039000000000000001e1b90000001e003f1e),
([c8,c7,c6,c5,b0,a0,e8,c0],0x10000000000000000000000000000),
([c8,c7,c6,c5,b0,a0,f2,c0],0x10000000000000000000000000000),
([c8,c7,c6,c5,b0,a0,c0,f3],0x100001bb0000001bb0000000001bb0000001bb000),
([c8,c7,c6,c5,b0,a0,c0,d0],0x100004e004e00004e00004e000004e0000004e000),
([c8,c7,c6,c5,b0,a0,c0,d7],0x10000390000000000000000181da00000018003e18)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P b10_d 900 p.2 b10_d)
noncomputable def b10_D8 : List StD := ([
([l4,s6,c8,c7,c6,c5,b0],0x1000001db29f0001db0029e1db00000000000),
([y0,c8,c7,c6,c5,a0,c0],0x100000000029d00001ee1ed001ed1ee000000),
([q9,c8,c7,c6,b0,a0,c0],0x100000000000000019818000001da29c018198),
([I5,c8,c7,c5,b0,a0,c0],0x1000000000018f29b000018f03e18f000000),
([k9,l0,c6,c5,b0,a0,c0],0x1000000000000000000000),
([k9,q8,c6,c5,b0,a0,c0],0x10000001ab0001ab02c0001ab02c02c01f001f1ab0001f),
([l0,q7,c6,c5,b0,a0,c0],0x100000019e00019e01a00019e01a01a03c003c19e0001a),
([q8,q7,c6,c5,b0,a0,c0],0x100000000001d001f001d01d003c001d019c01d),
([l0,d3,c6,c5,b0,a0,c0],0x100000019a00019a000019a0000019a000),
([q8,d3,c6,c5,b0,a0,c0],0x100000000001f001f00000002b01f01f),
([k9,d4,c6,c5,b0,a0,c0],0x10000001aa0001aa00001aa000001aa000),
([q7,d4,c6,c5,b0,a0,c0],0x100000000007003c000000070707),
([d3,d4,c6,c5,b0,a0,c0],0x1000000000000000000000),
([g8,c8,c7,c9,b0,a0,c0],0x1006b00006b0006b00006b0002006b000),
([l0,c8,c5,c9,b0,a0,c0],0x10001af0000001af0001a01af000001af000),
([c8,e7,c5,c9,b0,a0,c0],0x10000000001df00001df0000028b000),
([k9,c7,c5,c9,b0,a0,c0],0x10001ac0000001ac0002c01ac000001ac000),
([c8,d4,c5,c9,b0,a0,c0],0x1001cc00000001cc00001cc0007007000),
([e6,c7,c5,c9,b0,a0,c0],0x10000000001cf00001cf000001cf000),
([d3,c7,c5,c9,b0,a0,c0],0x10019b000000019b002b0019b0000019b000),
([c8,c7,c6,c5,b0,e0,d7],0x1000000000000001d929a000001d9002991d9),
([c8,c6,c5,b0,o8,a0,c0],0x10000001ae00001ae00001ae00005b01ae00),
([c7,c6,c5,b0,o6,a0,c0],0x10000001a900001a900001a900005901a900),
([c7,c6,c5,b0,e3,a0,c0],0x10000005000050003f190500001ff28805003f19),
([c8,c6,c5,b0,e4,a0,c0],0x10000006000060001ce1c0600001ce28a06001ce),
([c8,c7,c5,b0,a0,e5,c0],0x10000000000000001d828e000001d803f1d8),
([c8,c7,c6,b0,a0,d8,c0],0x10000000000001b928f000001ea1e00001e1b91ea),
([c8,c7,c6,c5,a0,d9,c0],0x100000000000000298000001ec1eb001eb1ec),
([c8,c6,c5,b0,a0,c0,I0],0x1000060600000601cd2d0006001cd2890006001cd),
([c7,c6,c5,b0,a0,c0,H9],0x1000050500000503e290005001fd1fe0005003e29),
([c7,c6,c5,b0,a0,c0,d5],0x100005d05d000005d00005d002e0005d00),
([l0,c6,c5,b0,a0,c0,d1],0x100000001a00001a00001a01a03d0000),
([q8,c6,c5,b0,a0,c0,d1],0x101f0001a80001d0001a801d0001a801d01d003d05f1a801d05f),
([d4,c6,c5,b0,a0,c0,d1],0x1000019f000700019f0700019f0707003d03d19f00),
([c8,c6,c5,b0,a0,c0,d6],0x10000690690000069000069002f0006900),
([k9,c6,c5,b0,a0,c0,d2],0x100000002c0000280000280280280000),
([q7,c6,c5,b0,a0,c0,d2],0x103c00019d0001b00019d019c00019d01b01b002801b19d01b01b),
([d3,c6,c5,b0,a0,c0,d2],0x100001990002b00019902b00019902b028002802819900),
([c6,c5,b0,a0,c0,d1,d2],0x101b03d028000000001b01b00005f01b00001b),
([c8,c7,c9,b0,a0,c0,d0],0x1004006c006c00006c00006c000006c00),
([l4,g8,c8,c7,c6,c5,b0,c0],0x10006f006f02a006f00006f000006f00000000000),
([l4,j9,c8,c7,c5,b0,a0,c0],0x10004b002a04b0004b00004b00004a04b0000004b02a0004a),
([s6,j9,c8,c7,c5,b0,a0,c0],0x100000000000000000000000006d0001e8),
([l0,g8,c8,c6,c5,b0,a0,c0],0x10000006a0006a00006a000006a0000006a0000),
([k9,g8,c7,c6,c5,b0,a0,c0],0x100000068000680000680000068000000680000),
([g8,c8,d4,c6,c5,b0,a0,c0],0x10000000000000000000000000000),
([k5,c8,c7,c6,c5,b0,a0,c0],0x10000006e0006e02a40006e000006e0000006e0000),
([g8,d3,c7,c6,c5,b0,a0,c0],0x10000000000000000000000000000),
([I1,c8,c7,c6,c5,b0,a0,c0],0x10000000000000000000000000000),
([I3,c8,c7,c6,c5,b0,a0,c0],0x10000001b800000001b8000001b80000001b80000),
([q9,c8,c7,c6,c5,b0,a0,c0],0x100000000001800001da0000018000000000),
([c8,c7,c6,c5,I6,b0,a0,c0],0x10000000000000006d0000000000000),
([c8,c7,c6,c5,I2,b0,a0,c0],0x10000001e90001e900000000028d00000028c0000),
([c8,c7,c6,c5,I4,b0,a0,c0],0x10000000000000000000000000000),
([l4,c8,c7,c5,c9,b0,a0,c0],0x10004800048002a048000048000004800000038348002a30302a3),
([j9,c8,c7,c5,b0,e0,a0,c0],0x10000004910001e0100001000001000003f03f1000),
([c8,c7,c6,c5,b0,e9,a0,c0],0x10000007800007800007801e40000780000001e78000),
([g8,c8,c7,c6,c5,b0,c0,d7],0x1000000000018000000000000000000),
([c8,c7,c6,c5,b0,a0,d8,c0],0x10000000000000001e000001b90000001e00),
([c8,c7,c6,c5,b0,a0,c0,i6],0x100004c04c00018004c00004c018200004c000000184c000),
([l0,c8,c6,c5,b0,a0,c0,d0],0x10000000000000000000000000000),
([k9,c7,c6,c5,b0,a0,c0,d0],0x10000000000000000000000000000),
([c8,d4,c6,c5,b0,a0,c0,d0],0x100001ad0000001ad00001ad000001ad0000007000),
([d3,c7,c6,c5,b0,a0,c0,d0],0x100005e0000005e00005e000005e0000005e000),
([j9,c8,c7,c5,b0,a0,c0,d7],0x100004900018001800000000000003e003e0000),
([k5,g8,c8,c7,c6,c5,b0,a0,c0],0x1000000000000000000000000000000000000),
([g8,c8,c7,c6,c5,b0,a0,c0,i6],0x1000000000000000000000000000000000000),
([k5,c8,c7,c6,c5,b0,a0,c0,d0],0x1000000000000000000000000000000000000),
([c8,c7,c6,c5,b0,e9,a0,c0,d0],0x1000000000000000000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P b10_d 900 p.2 b10_d)
noncomputable def b10_D7 : List StD := ([
([K0,c8,c7,c6,c5,b0],0x1000001cb1fc0001cb001fb1cb00000),
([c8,c7,c6,c5,d9,d7],0x10000000001fa00001de1dd001dd1de),
([l4,s6,j9,c8,c7,c5,b0],0x1000000000000000000000),
([l4,g8,c8,c7,c9,b0,c0],0x100018d02018d002018d0002018d00000003030),
([y0,j9,c8,c7,c5,a0,c0],0x1000000000000000000000),
([y6,q9,c8,c7,b0,a0,c0],0x1000000000000000001980000),
([j9,q9,c8,c7,b0,a0,c0],0x1000000000000000001980000),
([J9,c8,c7,c5,b0,a0,c0],0x10000001000100001000001000),
([c8,c7,c5,J4,b0,a0,c0],0x10000000018f0000000000000),
([c8,c7,c5,K1,b0,a0,c0],0x1000000000000000000000),
([l0,g8,c8,c9,b0,a0,c0],0x1020000018b01a01a018b0020018b00002d018b000),
([k9,g8,c7,c9,b0,a0,c0],0x1020000018802c02c0188002001880000290188000),
([k5,c8,c7,c9,b0,a0,c0],0x100000018c0204018c040204018c0400204018c000),
([c8,c7,c9,b0,e9,a0,c0],0x10300400018e0004018e03040018e040304001e18e040),
([c8,c5,c9,b0,o8,a0,c0],0x103000001c90002d01c90302d001c9005b05b005b00),
([c7,c5,c9,b0,o6,a0,c0],0x103000001bd0002901bd03029001bd0059059005900),
([c8,c7,c5,b0,a0,J3,c0],0x10000010000010000100000100),
([c8,c5,b0,o8,a0,J0,c0],0x1001ca001ca000018a0018a002d00018a01ca02d02d0018a0),
([c7,c5,b0,o6,a0,I7,c0],0x1001be001be00007f007f00290007f01be029029007f0),
([y5,c8,c7,b0,a0,d8,c0],0x10000010000010000100000100),
([j9,c8,c7,b0,a0,d8,c0],0x10000010000010000100000100),
([j9,c8,c7,c5,a0,d9,c0],0x10000010001000010000010000),
([c8,c7,c9,b0,a0,c0,i6],0x10200305c05c0020005c0020305c02002030185c020),
([y1,c7,c5,b0,a0,c0,d5],0x100190190580580003a0058003a019058000001958019019),
([c7,c5,c9,b0,a0,c0,d5],0x10001907d07d00190007d00301907d0002e02e02e00),
([y3,c8,c5,b0,a0,c0,d6],0x1001c01c05a05a0003b005a003b01c05a000001c5a01c01c),
([c8,c5,c9,b0,a0,c0,d6],0x10001c01890189001c00018900301c01890002f02f02f00),
([c8,d4,c9,b0,a0,c0,d0],0x1004001c80000001c8003b001c80007070700),
([d3,c7,c9,b0,a0,c0,d0],0x1004007e0000007e002b02b07e0003a007e00),
([c7,c6,c5,b0,a0,d5,d0],0x100001bc0000001bc00001bc000002e00),
([c8,c6,c5,b0,a0,d6,d0],0x100001bf0000001bf00001bf000002f00),
([l4,g8,c8,c7,c6,c5,b0,i6],0x10000000000000000000000000000),
([g8,c8,c7,c6,c5,J7,b0,c0],0x10000000000000000000000000000),
([y6,q9,c8,c7,c5,b0,a0,c0],0x10000000000000000000000000000),
([k5,c8,c7,c6,c5,b0,e9,c0],0x10000000000000000000000000000),
([g8,c8,c7,c6,c5,b0,e9,c0],0x10000000000000000000000000000),
([k5,c8,c7,c6,c5,b0,a0,i6],0x10000000000000000000000000000),
([k5,g8,c8,c7,c9,b0,a0,c0],0x100000000000000002000000000000),
([J8,c8,c7,c5,b0,e9,a0,c0],0x1000000000000000000000000001f900),
([J2,c8,c6,c5,b0,o8,a0,c0],0x10000000000000000000000000002d05b),
([I9,c7,c6,c5,b0,o6,a0,c0],0x100000000000000000000000000029059),
([c8,c7,c5,b0,e9,a0,s9,c0],0x1000000000000404000000000000000),
([y5,c8,c7,c5,b0,a0,d8,c0],0x10000000000000000000000000000),
([c8,c6,c5,b0,o8,a0,J1,c0],0x1000000000000000002d00000000000),
([c7,c6,c5,b0,o6,a0,I8,c0],0x1000000000000000002900000000000),
([J6,c8,c7,c5,b0,a0,c0,i6],0x10000000020000000000000000001dc00),
([c8,c7,J5,c5,b0,a0,c0,i6],0x10000000000000001dc0000000000000),
([g8,c8,c7,c9,b0,a0,c0,i6],0x100000000000000000000000200000),
([y2,c7,c6,c5,b0,a0,c0,d5],0x1000000000000000000000000000190),
([y4,c8,c6,c5,b0,a0,c0,d6],0x10000000000000000000000000001c0),
([c8,c7,c6,c5,b0,a0,i6,d0],0x10000000000000000000000000000),
([k5,c8,c7,c9,b0,a0,c0,d0],0x100400000000000000000000000000),
([c8,c7,c9,b0,e9,a0,c0,d0],0x10000000000000000000000000000),
([c7,c6,c5,b0,a0,c0,d5,s7],0x10000000000000000190000002e000000),
([c8,c6,c5,b0,a0,c0,d6,s8],0x100000000000000001c0000002f000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P b10_d 900 p.2 b10_d)
noncomputable def b10_D6 : List StD := ([
([c7,c9,b0,a0,d5,d0],0x1003001ef00003a003a0002e02e0),
([c8,c9,b0,a0,d6,d0],0x1003001f800003b003b0002f02f0),
([l4,g8,c8,c7,c9,b0,i6],0x1000000000000000000000),
([c8,c7,c6,c5,b0,e9,i6],0x1000000000000000000000),
([k5,c8,c7,c9,b0,e9,c0],0x1000000000000000000000),
([g8,c8,c7,c9,b0,e9,c0],0x1000000000000000000000),
([k5,c8,c7,c9,b0,a0,i6],0x1000000000000000000000),
([K5,c8,c5,b0,o8,a0,c0],0x1000000000000000000000),
([K3,c7,c5,b0,o6,a0,c0],0x1000000000000000000000),
([c7,c5,K2,b0,a0,c0,d5],0x1000000000000000000000),
([c8,c5,K4,b0,a0,c0,d6],0x1000000000000000000000),
([y2,c7,c6,b0,a0,d5,d0],0x1000000000000000000003a0),
([y4,c8,c6,b0,a0,d6,d0],0x1000000000000000000003b0),
([c8,c7,c9,b0,a0,i6,d0],0x1000000000000000000000),
([y1,c7,c5,b0,a0,d5,d0],0x1000000000000000000003a0),
([y3,c8,c5,b0,a0,d6,d0],0x1000000000000000000003b0)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P b10_d 900 p.2 b10_d)
noncomputable def b10_D5 : List StD := ([
([c8,c7,c9,b0,e9,i6],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P b10_d 900 p.2 b10_d)
def b10_D4 : List StD := []
theorem b10_I4 : LevelN true b10_T 4 b10_D4 := by intro s h; cases h
theorem b10_C5x0:lv true b10_T b10_t 4 b10_D4 b10_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_I5 : LevelN true b10_T 5 b10_D5 := levelStep b10_B b10_W b10_I4 (chunks 24 b10_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C5x0
  ))
theorem b10_C6x0:lv true b10_T b10_t 5 b10_D5 b10_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_I6 : LevelN true b10_T 6 b10_D6 := levelStep b10_B b10_W b10_I5 (chunks 24 b10_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C6x0
  ))
theorem b10_C7x0:lv true b10_T b10_t 6 b10_D6 b10_D7 0:=lF (by decide +kernel)
theorem b10_C7x1:lv true b10_T b10_t 6 b10_D6 b10_D7 1:=lF (by decide +kernel)
theorem b10_C7x2:lv true b10_T b10_t 6 b10_D6 b10_D7 2:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_I7 : LevelN true b10_T 7 b10_D7 := levelStep b10_B b10_W b10_I6 (chunks 24 b10_D7 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C7x0
  · exact b10_C7x1
  · exact b10_C7x2
  ))
theorem b10_C8x0:lv true b10_T b10_t 7 b10_D7 b10_D8 0:=lF (by decide +kernel)
theorem b10_C8x1:lv true b10_T b10_t 7 b10_D7 b10_D8 1:=lF (by decide +kernel)
theorem b10_C8x2:lv true b10_T b10_t 7 b10_D7 b10_D8 2:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_I8 : LevelN true b10_T 8 b10_D8 := levelStep b10_B b10_W b10_I7 (chunks 24 b10_D8 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C8x0
  · exact b10_C8x1
  · exact b10_C8x2
  ))
theorem b10_C9x0:lv true b10_T b10_t 8 b10_D8 b10_D9 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_I9 : LevelN true b10_T 9 b10_D9 := levelStep b10_B b10_W b10_I8 (chunks 24 b10_D9 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C9x0
  ))
theorem b10_C10x0:lv true b10_T b10_t 9 b10_D9 b10_D10 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_I10 : LevelN true b10_T 10 b10_D10 := levelStep b10_B b10_W b10_I9 (chunks 24 b10_D10 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C10x0
  ))
theorem b10_L : LowN true b10_R b10_T 11 := lowSearch b10_B b10_I10 (by decide +kernel)
def b11_T : Nat := 0xffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8
def b11_R : List Nat := [0, 1, 2, 3]
def b11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
theorem b11_B : baseOK b11_T b11_R b11_E = true := by decide +kernel
theorem b11_S0 : SliceN true b11_R b11_T (0xff,4,[0, 1, 2]) := mkSlice (w:=0) b11_B b4_B b4_L (by decide +kernel)
def b11_Z : List SliceD := [(0xff,4,[0, 1, 2])]
theorem b11_Y : ∀ s ∈ b11_Z, SliceN true b11_R b11_T s := by
  unfold b11_Z
  simp only [List.forall_mem_cons]
  exact ⟨b11_S0,by simp⟩
def b11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b11_t : Tabs := (b11_C.map (mkCut true b11_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x17001700170017001700170017001700000000000000000000000000000000000160016001600160016001600160016000000000000000000000000000000000004800480048004800480048004800480000000000000000000000000000000000280028002800280028002800280028))
theorem b11_W : TabsP true b11_R b11_T b11_t := ⟨cutsGood b11_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b11_d : List Nat := []
def b11_P : List Nat := [0]
noncomputable def b11_D4 : List StD := ([
([c8,c7,c6,c5],0x1010100100)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P b11_d 900 p.2 b11_d)
def b11_D3 : List StD := []
theorem b11_I3 : LevelN true b11_T 3 b11_D3 := by intro s h; cases h
theorem b11_C4x0:lv true b11_T b11_t 3 b11_D3 b11_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b11_I4 : LevelN true b11_T 4 b11_D4 := levelStep b11_B b11_W b11_I3 (chunks 24 b11_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C4x0
  ))
theorem b11_L : LowN true b11_R b11_T 5 := lowSearch b11_B b11_I4 (by decide +kernel)
def b12_T : Nat := 0xfffffff0ee800000fffffff0ee800000
def b12_R : List Nat := [0, 1, 2, 3, 4, 5]
def b12_E : List (Nat × Nat × Nat) := [(0,22,23),(1,21,23),(2,19,23),(3,17,25),(4,7,23),(5,4,36)]
theorem b12_B : baseOK b12_T b12_R b12_E = true := by decide +kernel
theorem b12_S0 : SliceN false b12_R b12_T (0xaaaaaaaaaaaaaaaa,7,[1, 2, 3, 4, 5]) := mkSlice (w:=1) b12_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b12_S1 : SliceN false b12_R b12_T (0xcccccccccccccccc,7,[0, 2, 3, 4, 5]) := mkSlice (w:=2) b12_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b12_S2 : SliceN false b12_R b12_T (0xffff0000ffff0000,6,[2, 0, 1, 3, 5]) := mkSlice (w:=16) b12_B b8_B (lower_down b8_L) (by decide +kernel)
theorem b12_S3 : SliceN false b12_R b12_T (0x4444444444444444,5,[2, 3, 4, 5]) := mkSlice (w:=2) b12_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b12_S4 : SliceN false b12_R b12_T (0x2222222222222222,5,[2, 3, 4, 5]) := mkSlice (w:=1) b12_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b12_S5 : SliceN false b12_R b12_T (0x505050505050505,5,[1, 3, 4, 5]) := mkSlice (w:=0) b12_B b1_B (lower_down b1_L) (by decide +kernel)
theorem b12_S6 : SliceN false b12_R b12_T (0x202020202020202,4,[3, 4, 5]) := mkSlice (w:=1) b12_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b12_S7 : SliceN false b12_R b12_T (0xaa00aa00aa00aa,5,[1, 2, 4, 5]) := mkSlice (w:=1) b12_B b1_B (lower_down b1_L) (by decide +kernel)
theorem b12_S8 : SliceN false b12_R b12_T (0x404040404040404,4,[3, 4, 5]) := mkSlice (w:=2) b12_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b12_S9 : SliceN false b12_R b12_T (0xcc00cc00cc00cc,5,[0, 2, 4, 5]) := mkSlice (w:=2) b12_B b1_B (lower_down b1_L) (by decide +kernel)
theorem b12_S10 : SliceN false b12_R b12_T (0xf0f00000f0f00000,5,[0, 1, 3, 5]) := mkSlice (w:=20) b12_B b11_B (lower_down b11_L) (by decide +kernel)
theorem b12_S11 : SliceN false b12_R b12_T (0xf0f0f0f0,5,[0, 1, 3, 4]) := mkSlice (w:=4) b12_B b2_B (lower_down b2_L) (by decide +kernel)
theorem b12_S12 : SliceN false b12_R b12_T (0xffff0000,5,[2, 0, 1, 3]) := mkSlice (w:=16) b12_B b1_B (lower_down b1_L) (by decide +kernel)
def b12_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,7,[1, 2, 3, 4, 5]),(0xcccccccccccccccc,7,[0, 2, 3, 4, 5]),(0xffff0000ffff0000,6,[2, 0, 1, 3, 5]),(0x4444444444444444,5,[2, 3, 4, 5]),(0x2222222222222222,5,[2, 3, 4, 5]),(0x505050505050505,5,[1, 3, 4, 5]),(0x202020202020202,4,[3, 4, 5]),(0xaa00aa00aa00aa,5,[1, 2, 4, 5]),(0x404040404040404,4,[3, 4, 5]),(0xcc00cc00cc00cc,5,[0, 2, 4, 5]),(0xf0f00000f0f00000,5,[0, 1, 3, 5]),(0xf0f0f0f0,5,[0, 1, 3, 4]),(0xffff0000,5,[2, 0, 1, 3])]
theorem b12_Y : ∀ s ∈ b12_Z, SliceN false b12_R b12_T s := by
  unfold b12_Z
  simp only [List.forall_mem_cons]
  exact ⟨b12_S0,b12_S1,b12_S2,b12_S3,b12_S4,b12_S5,b12_S6,b12_S7,b12_S8,b12_S9,b12_S10,b12_S11,b12_S12,by simp⟩
def b12_C : List (Nat × List (Nat × Nat × Nat)) := [(12,[]),(10,[]),(11,[]),(4,[]),(3,[]),(7,[]),(5,[]),(6,[]),(2,[]),(9,[]),(8,[]),(0,[]),(1,[]),(1,[(1,0,4)]),(0,[(1,0,4)]),(0,[(0,3,4)]),(1,[(0,3,4)]),(0,[(1,3,4)]),(10,[(1,0,3)]),(1,[(1,3,4)]),(10,[(1,1,3)]),(10,[(1,2,3)]),(0,[(0,3,4),(1,1,5)]),(1,[(0,3,4),(1,1,5)]),(0,[(0,3,4),(1,2,5)]),(1,[(0,3,4),(1,2,5)]),(11,[(0,0,3)]),(12,[(0,0,1)]),(11,[(0,1,3)]),(12,[(0,0,2)]),(11,[(0,2,3)]),(12,[(1,0,3)])]
def b12_t : Tabs := (b12_C.map (mkCut false b12_Z),[],[(36,19,35,23,15,48),(23,35,19,36,15,48),(40,21,35,25,15,36),(36,19,35,23,21,48),(48,15,35,23,28,36),(40,22,35,26,15,36),(48,15,35,26,28,36),(48,15,35,25,28,36),(23,28,22,25,21,26),(36,19,35,23,22,48)],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,15),(0,20),(0,21),(0,14),(0,25),(0,10)],0x3c40ee80000000003c40ee800000000000000000000000000000000000001e22fff0ee0000001e22fff0ee000000000000000000000000000000000000000003c450ee8000000003c450ee8000000000000000000000000000000000000001e22ff0ee80000001e22ff0ee8000000000000000000000000000000000000000f117f0ee80000000f117f0ee80000000000000000000000000000000000000000788b0ee800000000788b0ee80000000000000000000000000000000000000117ffff000000000117ffff00000000000000000000000000000000000000000000f1170ee800000000f1170ee8000000000000000000000000000000000000000000f106e80000000000f106e80000000000000000000000000000000000000000000f006800000000000f00680000000000000000000000000000000000000000000304480000000000030448000000000000000000000000000000000000000000010228000000000001022800000))
theorem b12_W : TabsP false b12_R b12_T b12_t := ⟨cutsGood b12_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b12_d : List Nat := [0,1,2,3,4,5,6,7,8,9,10,718,738]
def b12_P : List Nat := [721,21,725,724,18,727,20,720,11,12,26,28,722,31,719,723,726,14,13,30,24,25,27,29,17,19,22,23,15,16]
noncomputable def b12_D9 : List StD := ([
([c8,c7,c6,c5,b0,a0],0x100000001a01a01a01a019019019019019)] : List (List Nat × Nat)).map fun p => (p.1, rdS b12_P b12_d 900 p.2 b12_d)
noncomputable def b12_D8 : List StD := ([
([c8,g5,c6,c5,b0,a0],0x1000000000000000),
([g4,c7,c6,c5,b0,a0],0x1000000000000000),
([c8,c7,c5,c9,b0,a0],0x1000000000000000),
([c7,c6,c5,b0,a0,j7],0x100190000019000002b002b0),
([c8,c6,c5,b0,a0,j8],0x1001a000001a000002a002a0),
([g0,c8,c7,c6,c5,b0,a0],0x1018101f000000000000019000000),
([f4,c8,c7,c6,c5,b0,a0],0x1001d000000000000190000000),
([i5,c8,c7,c6,c5,b0,a0],0x101280000000000001900000001a0),
([g4,c8,c7,c6,c5,b0,a0],0x100400000000019001900000000),
([d3,c8,c7,c6,c5,b0,a0],0x1000000000000000000001a0),
([c8,f5,c7,c6,c5,b0,a0],0x1001d000000001a00000000000),
([c8,i8,c7,c6,c5,b0,a0],0x10181000000001a00000000000019),
([c8,g5,c7,c6,c5,b0,a0],0x1003000001a001a000000000000),
([c8,d4,c7,c6,c5,b0,a0],0x100000000000000000000019),
([c8,c7,k4,c6,c5,b0,a0],0x1000000000000000000000),
([c8,c7,K6,c6,c5,b0,a0],0x10040000000000000000000),
([c8,c7,h7,c6,c5,b0,a0],0x10000000000000001a00000190),
([c8,c7,c6,q6,c5,b0,a0],0x1000000000000000000000),
([c8,c7,c6,f9,c5,b0,a0],0x1000000000000001a000001900),
([c8,c7,c6,c5,c9,b0,a0],0x1000000000000000000000),
([c8,c7,c6,c5,K7,b0,a0],0x100000000000001a0183e0000190283d0018),
([c8,c7,c6,c5,b0,r0,a0],0x1000000000000000000000),
([c8,c7,c6,c5,b0,x7,a0],0x1000000000000000000000),
([c8,c7,c6,c5,b0,a0,e8],0x1000000000000000000000),
([c8,c7,c6,c5,b0,a0,f2],0x10029000001d004001f003001d01f004001d01f),
([c8,c7,c6,c5,b0,a0,K8],0x1000000000000001000001001)] : List (List Nat × Nat)).map fun p => (p.1, rdS b12_P b12_d 900 p.2 b12_d)
noncomputable def b12_D7 : List StD := ([
([c8,c7,c6,L9,b0,a0],0x1000000000000000),
([c8,e7,c6,c5,b0,a0],0x1000000000000000),
([g4,g5,c6,c5,b0,a0],0x1000000000000000),
([c8,L0,c6,c5,b0,a0],0x1000000000000000),
([c8,L3,c6,c5,b0,a0],0x1000000000000000),
([c8,c7,L8,c5,b0,a0],0x1000000000000000),
([e6,c7,c6,c5,b0,a0],0x1000000000000000),
([K9,c7,c6,c5,b0,a0],0x1000000000000000),
([L2,c7,c6,c5,b0,a0],0x1000000000000000),
([c8,L7,c6,c5,b0,a0],0x1000000000000000),
([L6,c7,c6,c5,b0,a0],0x1000000000000000),
([c8,c7,q5,c5,b0,a0],0x1000000000000000),
([c8,c7,t8,c5,b0,a0],0x1000000000000000),
([c8,c7,c5,x9,b0,a0],0x1000000000000000),
([c8,c7,c6,o9,b0,a0],0x1000000000000000),
([c8,c7,q6,c9,b0,a0],0x1000000000000000),
([c8,c7,c5,l7,b0,a0],0x1000000000000000),
([c8,e7,c5,c9,b0,a0],0x100000000001d00000),
([c8,g5,c5,c9,b0,a0],0x100003000600000000),
([e6,c7,c5,c9,b0,a0],0x1000000000000001d0),
([g4,c7,c5,c9,b0,a0],0x100004000000010000),
([c7,c6,c5,t7,b0,a0],0x100000000050500000),
([c8,c6,c5,t9,b0,a0],0x100000000070700000),
([c8,c7,c6,c5,L1,a0],0x1000000000000000),
([c8,c7,c5,b0,L5,a0],0x10000000000183c0000283b018),
([c8,c7,c6,c5,L4,a0],0x1000000000000000),
([c8,c7,c6,b0,z4,a0],0x1000000002e1800002d2800018),
([c7,c6,c5,b0,a0,n4],0x100001000500050100010),
([g5,c6,c5,b0,a0,j7],0x1000000000000000),
([c7,c5,c9,b0,a0,j7],0x1000000000000000),
([c8,c6,c5,b0,a0,n5],0x100006000700070600060),
([g4,c6,c5,b0,a0,j8],0x1000000000000000),
([c8,c5,c9,b0,a0,j8],0x1000000000000000),
([c6,c5,b0,a0,j7,j8],0x1000000000002b02a000),
([c8,c7,c9,b0,a0,f2],0x10029000001f003001f004001f),
([i5,c8,g5,c6,c5,b0,a0],0x10000000600000000000000),
([g4,c8,g5,c6,c5,b0,a0],0x1000000000000000000000),
([g4,i8,c7,c6,c5,b0,a0],0x10000000000000000100000),
([g4,g5,c7,c6,c5,b0,a0],0x1000000000000000000000),
([c8,g5,c6,q6,c5,b0,a0],0x1000000000000000000000),
([g4,c7,c6,q6,c5,b0,a0],0x1000000000000000000000),
([c8,c7,c6,c5,t0,b0,a0],0x1000000000000000000000),
([c8,c7,c6,c5,m5,b0,a0],0x1001801801d00000000000000000),
([g4,c7,c6,c5,y9,b0,a0],0x100004000000000000100000),
([c8,c7,c6,c5,y9,b0,a0],0x100001f00000000000000000),
([c8,c7,c6,c5,l5,b0,a0],0x1000000000000000000000),
([c8,c7,c6,c5,m6,b0,a0],0x1001d02801d00000000000000000),
([c8,g5,c6,c5,z1,b0,a0],0x100003000000060000000000),
([c8,c7,c6,c5,z1,b0,a0],0x100001f00000000000000000),
([c8,c7,c6,c5,l6,b0,a0],0x1000000000000000000000),
([c8,c7,c6,c5,o9,b0,a0],0x1000000000000000000000),
([g0,c8,c7,c5,c9,b0,a0],0x100001f00000000000000000),
([f4,c8,c7,c5,c9,b0,a0],0x1000000000000000000000),
([e6,c8,c7,c5,c9,b0,a0],0x1000000000000000000000),
([g4,c8,c7,c5,c9,b0,a0],0x100004000000000000100000),
([c8,f5,c7,c5,c9,b0,a0],0x1000000000000000000000),
([c8,e7,c7,c5,c9,b0,a0],0x1000000000000000000000),
([c8,g5,c7,c5,c9,b0,a0],0x100003000000060000000000),
([c8,c7,c6,c5,p0,b0,a0],0x10000000040290290030000040000),
([f4,c8,c7,c5,b0,r0,a0],0x1000000000000000000000),
([c8,f5,c7,c5,b0,r0,a0],0x1000000000000000000000),
([c8,c7,c6,c5,b0,z4,a0],0x100000000000000182e00000282d00),
([c8,c7,c6,c5,b0,a0,y7],0x10000000000000000000002a),
([c8,c7,c6,c5,b0,a0,y8],0x10018001800000000000000000),
([c8,c7,c6,c5,b0,a0,v4],0x1002801000000000000000000),
([g4,c7,c6,c5,b0,a0,n4],0x1000001000001000000000100),
([c8,c7,c6,c5,b0,a0,n4],0x10000010000010000000003900),
([c8,c7,c6,c5,b0,a0,z0],0x10018001d00000000000000000),
([c8,c7,c6,c5,b0,a0,v5],0x1001801000000000000000000),
([c8,g5,c6,c5,b0,a0,n5],0x1000003000006000060000000),
([c8,c7,c6,c5,b0,a0,n5],0x100000300000600003a0000000),
([c8,c7,c6,c5,b0,a0,z2],0x100180000000000000000000),
([c8,c7,c6,c5,b0,a0,z3],0x10000000000200000000000),
([c8,g5,c6,c5,b0,a0,f2],0x10030000000030030030000000),
([g4,c7,c6,c5,b0,a0,f2],0x10040000000040000000100400),
([c8,c7,c5,c9,b0,a0,f2],0x100290000000200003000004000),
([c7,c6,c5,b0,a0,j7,f2],0x1000000000000000000000),
([c8,c6,c5,b0,a0,j8,f2],0x1000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b12_P b12_d 900 p.2 b12_d)
noncomputable def b12_D6 : List StD := ([
([g5,c6,c5,t7,a0],0x10000000000),
([g4,c6,c5,t9,a0],0x10000000000),
([c7,c5,z5,b0,a0],0x1000540000000),
([c8,c5,z6,b0,a0],0x1000730000000),
([c8,g5,c6,c5,p0,a0],0x10000029030003000000),
([g4,c7,c6,c5,p0,a0],0x10000029040000000400),
([g4,M1,c6,c5,b0,a0],0x10000000000010000),
([M4,g5,c6,c5,b0,a0],0x10000000600000000),
([c7,M3,c6,c5,b0,a0],0x1000000000000000),
([c8,M0,c6,c5,b0,a0],0x1000000000000000),
([c8,c7,t0,c9,b0,a0],0x1000000000000000),
([c7,c5,c9,t7,b0,a0],0x1050500050501b000000050),
([c8,c5,c9,t9,b0,a0],0x1070700070701c000000070),
([c8,c7,c9,p0,b0,a0],0x102000020202c02300202c0240020),
([c7,M2,c5,b0,a0,n4],0x100001010000010002f00),
([c7,c5,c9,b0,a0,n4],0x100005100001b1050001b05050),
([g5,c5,c9,b0,a0,j7],0x10000500001c00001c000),
([c8,M5,c5,b0,a0,n5],0x100006060000060003800),
([c8,c5,c9,b0,a0,n5],0x100007600001c3070001c07070),
([g4,c5,c9,b0,a0,j8],0x10000700001b00001b000),
([c8,c7,c9,b0,a0,z3],0x1002002000002020002020),
([c8,g5,c9,b0,a0,f2],0x100230000001c3002001c02020),
([g4,c7,c9,b0,a0,f2],0x100240000001b0202001b10020),
([c7,c6,c5,b0,n4,f2],0x100400010001001b100000),
([c8,c6,c5,b0,n5,f2],0x10030003000600300000),
([c8,c7,c5,m5,b0,r0,a0],0x100000018000000000000000),
([c8,c7,c5,m6,b0,r0,a0],0x100000028000000000000000),
([c8,g5,c6,c5,b0,a0,v4],0x1002800000000006000000000),
([g4,c7,c6,c5,b0,a0,v5],0x1001800000000000000010000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b12_P b12_d 900 p.2 b12_d)
noncomputable def b12_D5 : List StD := ([
([g5,c5,c9,t7,a0],0x100001e0001e000),
([g4,c5,c9,t9,a0],0x100001e0001e000),
([c8,g5,c9,p0,a0],0x1000201e00201e0020),
([g4,c7,c9,p0,a0],0x1000201e00201e0020),
([c7,c5,M6,b0,a0],0x1000501b05001b0500),
([g5,c5,z5,b0,a0],0x100001c0001c000),
([c8,c5,M7,b0,a0],0x1000701c07001c0700),
([g4,c5,z6,b0,a0],0x100001b0001b000),
([c7,c9,b0,n4,f2],0x1004000100001e01b),
([c8,c9,b0,n5,f2],0x1003000600001e01c)] : List (List Nat × Nat)).map fun p => (p.1, rdS b12_P b12_d 900 p.2 b12_d)
def b12_D4 : List StD := []
theorem b12_I4 : LevelN false b12_T 4 b12_D4 := by intro s h; cases h
theorem b12_C5x0:lv false b12_T b12_t 4 b12_D4 b12_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b12_I5 : LevelN false b12_T 5 b12_D5 := levelStep b12_B b12_W b12_I4 (chunks 24 b12_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b12_C5x0
  ))
theorem b12_C6x0:lv false b12_T b12_t 5 b12_D5 b12_D6 0:=lF (by decide +kernel)
theorem b12_C6x1:lv false b12_T b12_t 5 b12_D5 b12_D6 1:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b12_I6 : LevelN false b12_T 6 b12_D6 := levelStep b12_B b12_W b12_I5 (chunks 24 b12_D6 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b12_C6x0
  · exact b12_C6x1
  ))
theorem b12_C7x0:lv false b12_T b12_t 6 b12_D6 b12_D7 0:=lF (by decide +kernel)
theorem b12_C7x1:lv false b12_T b12_t 6 b12_D6 b12_D7 1:=lF (by decide +kernel)
theorem b12_C7x2:lv false b12_T b12_t 6 b12_D6 b12_D7 2:=lF (by decide +kernel)
theorem b12_C7x3:lv false b12_T b12_t 6 b12_D6 b12_D7 3:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b12_I7 : LevelN false b12_T 7 b12_D7 := levelStep b12_B b12_W b12_I6 (chunks 24 b12_D7 4 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b12_C7x0
  · exact b12_C7x1
  · exact b12_C7x2
  · exact b12_C7x3
  ))
theorem b12_C8x0:lv false b12_T b12_t 7 b12_D7 b12_D8 0:=lF (by decide +kernel)
theorem b12_C8x1:lv false b12_T b12_t 7 b12_D7 b12_D8 1:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b12_I8 : LevelN false b12_T 8 b12_D8 := levelStep b12_B b12_W b12_I7 (chunks 24 b12_D8 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b12_C8x0
  · exact b12_C8x1
  ))
theorem b12_C9x0:lv false b12_T b12_t 8 b12_D8 b12_D9 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b12_I9 : LevelN false b12_T 9 b12_D9 := levelStep b12_B b12_W b12_I8 (chunks 24 b12_D9 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b12_C9x0
  ))
theorem b12_L : LowN false b12_R b12_T 10 := lowSearch b12_B b12_I9 (by decide +kernel)
def b13_T : Nat := 0xfffefe00fffefe00fffefe00fffefe00
def b13_R : List Nat := [0, 1, 2, 3, 4]
def b13_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,8,12),(3,1,9),(4,1,17)]
theorem b13_B : baseOK b13_T b13_R b13_E = true := by decide +kernel
theorem b13_S0 : SliceN true b13_R b13_T (0x11111111,4,[2, 3, 4]) := mkSlice (w:=0) b13_B b4_B b4_L (by decide +kernel)
def b13_Z : List SliceD := [(0x11111111,4,[2, 3, 4])]
theorem b13_Y : ∀ s ∈ b13_Z, SliceN true b13_R b13_T s := by
  unfold b13_Z
  simp only [List.forall_mem_cons]
  exact ⟨b13_S0,by simp⟩
def b13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b13_t : Tabs := (b13_C.map (mkCut true b13_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x1fe000001fe000001fe000001fe0000000000000000000000000000000000000100fe000100fe000100fe000100fe000000000000000000000000000000000000101e0000101e0000101e0000101e0000000000000000000000000000000000000406000004060000040600000406000000000000000000000000000000000000020200000202000002020000020200))
theorem b13_W : TabsP true b13_R b13_T b13_t := ⟨cutsGood b13_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b13_d : List Nat := []
def b13_P : List Nat := [0]
noncomputable def b13_D5 : List StD := ([
([c8,c7,c6,c5,b0],0x10000001000101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P b13_d 900 p.2 b13_d)
def b13_D4 : List StD := []
theorem b13_I4 : LevelN true b13_T 4 b13_D4 := by intro s h; cases h
theorem b13_C5x0:lv true b13_T b13_t 4 b13_D4 b13_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b13_I5 : LevelN true b13_T 5 b13_D5 := levelStep b13_B b13_W b13_I4 (chunks 24 b13_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b13_C5x0
  ))
theorem b13_L : LowN true b13_R b13_T 6 := lowSearch b13_B b13_I5 (by decide +kernel)
def b14_T : Nat := 0xfee0fee0fee0fee0fee0fee0fee0fee0
def b14_R : List Nat := [0, 1, 2, 3]
def b14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
theorem b14_B : baseOK b14_T b14_R b14_E = true := by decide +kernel
theorem b14_S0 : SliceN true b14_R b14_T (0x5555,4,[1, 2, 3]) := mkSlice (w:=0) b14_B b4_B b4_L (by decide +kernel)
def b14_Z : List SliceD := [(0x5555,4,[1, 2, 3])]
theorem b14_Y : ∀ s ∈ b14_Z, SliceN true b14_R b14_T s := by
  unfold b14_Z
  simp only [List.forall_mem_cons]
  exact ⟨b14_S0,by simp⟩
def b14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b14_t : Tabs := (b14_C.map (mkCut true b14_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x1e001e001e001e001e001e001e001e000000000000000000000000000000000010e010e010e010e010e010e010e010e000000000000000000000000000000000046004600460046004600460046004600000000000000000000000000000000002200220022002200220022002200220))
theorem b14_W : TabsP true b14_R b14_T b14_t := ⟨cutsGood b14_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b14_d : List Nat := []
def b14_P : List Nat := [0]
noncomputable def b14_D4 : List StD := ([
([c8,c7,c6,c5],0x10000001)] : List (List Nat × Nat)).map fun p => (p.1, rdS b14_P b14_d 900 p.2 b14_d)
def b14_D3 : List StD := []
theorem b14_I3 : LevelN true b14_T 3 b14_D3 := by intro s h; cases h
theorem b14_C4x0:lv true b14_T b14_t 3 b14_D3 b14_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b14_I4 : LevelN true b14_T 4 b14_D4 := levelStep b14_B b14_W b14_I3 (chunks 24 b14_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b14_C4x0
  ))
theorem b14_L : LowN true b14_R b14_T 5 := lowSearch b14_B b14_I4 (by decide +kernel)
def b15_T : Nat := 0xfffac000fffac000fffac000fffac000
def b15_R : List Nat := [0, 1, 2, 3, 4]
def b15_E : List (Nat × Nat × Nat) := [(0,16,17),(1,12,14),(2,10,14),(3,6,14),(4,1,17)]
theorem b15_B : baseOK b15_T b15_R b15_E = true := by decide +kernel
theorem b15_S0 : SliceN true b15_R b15_T (0x55555555,5,[1, 2, 3, 4]) := mkSlice (w:=0) b15_B b1_B b1_L (by decide +kernel)
def b15_Z : List SliceD := [(0x55555555,5,[1, 2, 3, 4])]
theorem b15_Y : ∀ s ∈ b15_Z, SliceN true b15_R b15_T s := by
  unfold b15_Z
  simp only [List.forall_mem_cons]
  exact ⟨b15_S0,by simp⟩
def b15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b15_t : Tabs := (b15_C.map (mkCut true b15_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x3ffa00003ffa00003ffa00003ffa000000000000000000000000000000000000053ac000053ac000053ac000053ac000000000000000000000000000000000000052c0000052c0000052c0000052c000000000000000000000000000000000000010c0000010c0000010c0000010c00000000000000000000000000000000000000a4000000a4000000a4000000a4000))
theorem b15_W : TabsP true b15_R b15_T b15_t := ⟨cutsGood b15_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b15_d : List Nat := []
def b15_P : List Nat := [0]
noncomputable def b15_D5 : List StD := ([
([c8,c7,c6,c5,b0],0x10000101010101010)] : List (List Nat × Nat)).map fun p => (p.1, rdS b15_P b15_d 900 p.2 b15_d)
def b15_D4 : List StD := []
theorem b15_I4 : LevelN true b15_T 4 b15_D4 := by intro s h; cases h
theorem b15_C5x0:lv true b15_T b15_t 4 b15_D4 b15_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b15_I5 : LevelN true b15_T 5 b15_D5 := levelStep b15_B b15_W b15_I4 (chunks 24 b15_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b15_C5x0
  ))
theorem b15_L : LowN true b15_R b15_T 6 := lowSearch b15_B b15_I5 (by decide +kernel)
def b16_T : Nat := 0xfffffffffffffff0ffffee8000000000
def b16_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b16_E : List (Nat × Nat × Nat) := [(0,38,39),(1,37,39),(2,35,39),(3,33,41),(4,32,48),(5,7,39),(6,4,68)]
theorem b16_B : baseOK b16_T b16_R b16_E = true := by decide +kernel
theorem b16_S0 : SliceN false b16_R b16_T (0xffff0000ffff0000ffff0000ffff,10,[0, 1, 2, 3, 5, 6]) := mkSlice (w:=0) b16_B b12_B b12_L (by decide +kernel)
theorem b16_S1 : SliceN false b16_R b16_T (0x88888888888888888888888888888888,6,[2, 3, 4, 5, 6]) := mkSlice (w:=3) b16_B b13_B (lower_down b13_L) (by decide +kernel)
theorem b16_S2 : SliceN false b16_R b16_T (0x5050505050505050505050505050505,7,[1, 3, 4, 5, 6]) := mkSlice (w:=0) b16_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b16_S3 : SliceN false b16_R b16_T (0x2020202020202020202020202020202,5,[3, 4, 5, 6]) := mkSlice (w:=1) b16_B b14_B (lower_down b14_L) (by decide +kernel)
theorem b16_S4 : SliceN false b16_R b16_T (0x110011001100110011001100110011,5,[2, 4, 5, 6]) := mkSlice (w:=0) b16_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b16_S5 : SliceN false b16_R b16_T (0xaa00aa00aa00aa00aa00aa00aa00aa,7,[1, 2, 4, 5, 6]) := mkSlice (w:=1) b16_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b16_S6 : SliceN false b16_R b16_T (0x5555000055550000555500005555,6,[2, 1, 3, 5, 6]) := mkSlice (w:=0) b16_B b15_B (lower_down b15_L) (by decide +kernel)
theorem b16_S7 : SliceN false b16_R b16_T (0xaaaa0000aaaa0000aaaa0000aaaa,7,[1, 2, 3, 5, 6]) := mkSlice (w:=1) b16_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b16_S8 : SliceN false b16_R b16_T (0x3030303030303030303030303030303,7,[0, 3, 4, 5, 6]) := mkSlice (w:=0) b16_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b16_S9 : SliceN false b16_R b16_T (0x4040404040404040404040404040404,5,[3, 4, 5, 6]) := mkSlice (w:=2) b16_B b14_B (lower_down b14_L) (by decide +kernel)
theorem b16_S10 : SliceN false b16_R b16_T (0xcc00cc00cc00cc00cc00cc00cc00cc,7,[0, 2, 4, 5, 6]) := mkSlice (w:=2) b16_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b16_S11 : SliceN false b16_R b16_T (0x3333000033330000333300003333,6,[2, 0, 3, 5, 6]) := mkSlice (w:=0) b16_B b15_B (lower_down b15_L) (by decide +kernel)
theorem b16_S12 : SliceN false b16_R b16_T (0xcccc0000cccc0000cccc0000cccc,7,[0, 2, 3, 5, 6]) := mkSlice (w:=2) b16_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b16_S13 : SliceN false b16_R b16_T (0x10001000100010001000100010001,4,[4, 5, 6]) := mkSlice (w:=0) b16_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b16_S14 : SliceN false b16_R b16_T (0xf0f0f0f000000000f0f0f0f000000000,6,[0, 1, 3, 4, 6]) := mkSlice (w:=36) b16_B b6_B (lower_down b6_L) (by decide +kernel)
theorem b16_S15 : SliceN false b16_R b16_T (0xf0f0f0f0f0f0f0f0,6,[0, 1, 3, 4, 5]) := mkSlice (w:=4) b16_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b16_S16 : SliceN false b16_R b16_T (0xffff000000000000ffff00000000,6,[2, 0, 1, 3, 6]) := mkSlice (w:=32) b16_B b8_B (lower_down b8_L) (by decide +kernel)
theorem b16_S17 : SliceN false b16_R b16_T (0xffff0000ffff,6,[2, 0, 1, 3, 5]) := mkSlice (w:=0) b16_B b9_B (lower_down b9_L) (by decide +kernel)
theorem b16_S18 : SliceN false b16_R b16_T (0xffffffff00000000,6,[2, 0, 1, 3, 4]) := mkSlice (w:=32) b16_B b8_B (lower_down b8_L) (by decide +kernel)
def b16_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,10,[0, 1, 2, 3, 5, 6]),(0x88888888888888888888888888888888,6,[2, 3, 4, 5, 6]),(0x5050505050505050505050505050505,7,[1, 3, 4, 5, 6]),(0x2020202020202020202020202020202,5,[3, 4, 5, 6]),(0x110011001100110011001100110011,5,[2, 4, 5, 6]),(0xaa00aa00aa00aa00aa00aa00aa00aa,7,[1, 2, 4, 5, 6]),(0x5555000055550000555500005555,6,[2, 1, 3, 5, 6]),(0xaaaa0000aaaa0000aaaa0000aaaa,7,[1, 2, 3, 5, 6]),(0x3030303030303030303030303030303,7,[0, 3, 4, 5, 6]),(0x4040404040404040404040404040404,5,[3, 4, 5, 6]),(0xcc00cc00cc00cc00cc00cc00cc00cc,7,[0, 2, 4, 5, 6]),(0x3333000033330000333300003333,6,[2, 0, 3, 5, 6]),(0xcccc0000cccc0000cccc0000cccc,7,[0, 2, 3, 5, 6]),(0x10001000100010001000100010001,4,[4, 5, 6]),(0xf0f0f0f000000000f0f0f0f000000000,6,[0, 1, 3, 4, 6]),(0xf0f0f0f0f0f0f0f0,6,[0, 1, 3, 4, 5]),(0xffff000000000000ffff00000000,6,[2, 0, 1, 3, 6]),(0xffff0000ffff,6,[2, 0, 1, 3, 5]),(0xffffffff00000000,6,[2, 0, 1, 3, 4])]
theorem b16_Y : ∀ s ∈ b16_Z, SliceN false b16_R b16_T s := by
  unfold b16_Z
  simp only [List.forall_mem_cons]
  exact ⟨b16_S0,b16_S1,b16_S2,b16_S3,b16_S4,b16_S5,b16_S6,b16_S7,b16_S8,b16_S9,b16_S10,b16_S11,b16_S12,b16_S13,b16_S14,b16_S15,b16_S16,b16_S17,b16_S18,by simp⟩
def b16_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(15,[]),(13,[]),(18,[]),(2,[]),(14,[]),(3,[]),(5,[]),(1,[]),(9,[]),(8,[]),(0,[]),(0,[(0,0,1)]),(7,[]),(10,[]),(0,[(0,0,2)]),(0,[(0,0,3)]),(0,[(0,0,4)]),(0,[(0,0,5)]),(0,[(1,0,5)]),(0,[(0,1,2)]),(12,[]),(0,[(0,1,3)]),(0,[(0,1,4)]),(0,[(0,1,5)]),(0,[(1,1,5)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(0,2,4)]),(0,[(1,2,4)]),(0,[(0,2,5)]),(0,[(1,2,5)]),(0,[(0,3,4)]),(0,[(1,3,4)]),(0,[(0,3,5)]),(0,[(1,3,5)]),(0,[(0,4,5)]),(0,[(1,4,5)]),(0,[(0,0,1),(1,3,6)]),(16,[]),(0,[(0,0,1),(1,5,6)]),(0,[(0,0,1),(1,2,3)]),(0,[(0,0,1),(1,3,4)]),(0,[(0,0,1),(1,3,5)]),(0,[(0,0,1),(0,4,5)]),(2,[(1,3,4)]),(0,[(0,0,1),(1,4,5)]),(8,[(1,3,4)]),(7,[(1,1,3)]),(7,[(1,1,4)]),(7,[(0,3,4)]),(10,[(0,3,4)]),(5,[(1,3,4)]),(7,[(1,3,4)]),(10,[(1,3,4)]),(0,[(0,0,2),(1,3,6)]),(0,[(0,0,2),(1,5,6)]),(0,[(0,0,2),(1,1,5)]),(0,[(0,0,2),(1,2,3)]),(0,[(0,0,2),(1,2,4)]),(0,[(0,0,2),(1,3,4)]),(0,[(0,0,2),(1,3,5)]),(0,[(0,0,2),(0,4,5)]),(0,[(0,0,2),(1,4,5)]),(7,[(0,0,3)]),(7,[(1,0,4)]),(5,[(1,0,4)]),(0,[(0,0,3),(1,2,6)]),(6,[]),(0,[(0,0,3),(1,5,6)]),(0,[(0,0,3),(0,1,4)]),(5,[(0,0,3)]),(0,[(0,0,3),(0,4,5)]),(0,[(0,0,3),(1,4,5)]),(0,[(0,0,4),(1,3,6)]),(0,[(0,0,4),(1,5,6)]),(0,[(0,0,4),(0,1,4)]),(0,[(0,0,4),(1,1,5)]),(0,[(0,0,4),(1,2,3)]),(0,[(0,0,4),(1,3,5)]),(0,[(0,0,4),(0,4,5)]),(12,[(0,0,3)]),(0,[(0,0,4),(0,1,3)]),(10,[(0,0,3)]),(0,[(0,0,4),(0,1,5)]),(0,[(0,0,4),(1,2,5)]),(0,[(0,0,4),(0,3,4)]),(0,[(0,0,4),(0,3,5)]),(0,[(0,0,5),(1,3,6)]),(0,[(0,0,5),(0,1,4)]),(17,[]),(0,[(0,0,5),(1,2,3)]),(0,[(1,0,5),(0,1,2)]),(12,[(1,0,4)]),(0,[(1,0,5),(0,1,4)]),(10,[(1,0,4)]),(0,[(1,0,5),(1,1,5)]),(0,[(1,0,5),(1,2,3)]),(0,[(1,0,5),(0,2,4)]),(0,[(1,0,5),(1,2,4)]),(0,[(1,0,5),(1,2,5)]),(0,[(1,0,5),(1,3,4)]),(0,[(1,0,5),(1,3,5)]),(0,[(1,0,5),(1,4,5)]),(0,[(1,0,5),(0,4,6)]),(0,[(0,1,2),(1,3,6)]),(0,[(0,1,2),(1,5,6)]),(0,[(0,1,2),(1,2,3)]),(0,[(0,1,2),(1,2,4)]),(0,[(0,1,2),(1,3,4)]),(0,[(0,1,2),(1,3,5)]),(0,[(0,1,2),(0,4,5)]),(0,[(0,1,2),(1,4,5)]),(0,[(0,1,3),(1,2,6)]),(11,[]),(0,[(0,1,3),(1,5,6)]),(0,[(0,1,3),(0,4,5)]),(0,[(0,1,3),(1,4,5)]),(12,[(1,1,3)]),(12,[(1,1,4)]),(12,[(0,3,4)]),(12,[(1,3,4)]),(0,[(0,1,4),(1,3,6)]),(0,[(0,1,4),(1,5,6)]),(0,[(0,1,4),(1,2,3)]),(0,[(0,1,4),(1,3,5)]),(0,[(0,1,4),(0,4,5)]),(0,[(0,1,4),(1,2,5)]),(0,[(0,1,4),(0,3,4)]),(0,[(0,1,4),(0,3,5)]),(0,[(0,1,5),(1,3,6)]),(0,[(0,1,5),(1,2,3)]),(0,[(1,1,5),(1,2,3)]),(0,[(1,1,5),(0,2,4)]),(0,[(1,1,5),(1,2,4)]),(10,[(1,1,3)]),(0,[(1,1,5),(1,2,5)]),(10,[(1,1,4)]),(0,[(1,1,5),(1,3,4)]),(0,[(1,1,5),(1,3,5)]),(0,[(1,1,5),(1,4,5)]),(0,[(1,1,5),(0,4,6)]),(0,[(0,2,3),(1,5,6)]),(0,[(0,2,3),(0,4,5)]),(0,[(0,2,3),(1,4,5)]),(0,[(1,2,3),(0,0,6)]),(0,[(1,2,3),(0,1,6)]),(0,[(1,2,3),(0,2,4)]),(0,[(1,2,3),(1,2,4)]),(0,[(1,2,3),(0,2,5)]),(0,[(1,2,3),(1,2,5)]),(0,[(1,2,3),(0,3,4)]),(0,[(1,2,3),(1,3,5)]),(14,[(1,2,4)]),(0,[(1,2,3),(0,4,6)]),(0,[(1,2,3),(1,5,6)]),(10,[(0,0,1)]),(5,[(0,0,1)]),(0,[(1,2,3),(1,3,4)]),(0,[(1,2,3),(1,4,6)]),(0,[(1,2,3),(0,5,6)]),(0,[(1,2,3),(0,4,5)]),(0,[(1,2,3),(1,4,5)]),(0,[(0,2,4),(1,3,6)]),(0,[(0,2,4),(1,5,6)]),(0,[(0,2,4),(1,3,5)]),(0,[(0,2,4),(0,4,5)]),(0,[(1,2,4),(0,0,6)]),(0,[(1,2,4),(0,1,6)]),(0,[(1,2,4),(1,2,5)]),(0,[(1,2,4),(1,3,5)]),(0,[(0,2,5),(1,3,6)]),(0,[(0,2,5),(1,4,6)]),(0,[(1,2,5),(0,3,4)]),(0,[(1,2,5),(1,3,5)]),(0,[(1,2,5),(0,3,6)]),(0,[(1,2,5),(0,4,6)]),(0,[(0,3,4),(1,2,6)]),(0,[(0,3,4),(1,5,6)]),(0,[(0,3,4),(0,4,5)]),(0,[(1,3,4),(0,0,6)]),(0,[(1,3,4),(0,1,6)]),(0,[(1,3,4),(1,3,5)]),(0,[(0,3,5),(1,2,6)]),(0,[(0,3,5),(1,4,6)]),(0,[(1,3,5),(0,0,6)]),(0,[(1,3,5),(0,1,6)]),(0,[(1,3,5),(0,2,6)]),(0,[(1,3,5),(1,2,6)]),(0,[(1,3,5),(1,4,5)]),(0,[(1,3,5),(0,4,6)]),(0,[(1,3,5),(1,4,6)]),(0,[(0,4,5),(1,2,6)]),(0,[(0,4,5),(1,3,6)]),(0,[(1,4,5),(0,0,6)]),(0,[(1,4,5),(0,1,6)]),(0,[(1,4,5),(0,2,6)]),(0,[(1,4,5),(0,3,6)]),(1,[(1,0,1)]),(0,[(0,0,1),(1,3,6),(1,2,3)]),(0,[(0,0,1),(1,5,6),(1,2,3)]),(2,[(0,3,4)]),(0,[(0,0,1),(1,5,6),(0,4,7)]),(0,[(0,0,1),(1,2,3),(1,3,5)]),(0,[(0,0,1),(0,4,5),(1,2,7)]),(0,[(0,0,1),(0,4,5),(1,3,7)]),(7,[(0,3,4),(1,1,5)]),(10,[(0,3,4),(1,1,5)]),(7,[(0,3,4),(1,2,5)]),(0,[(0,0,2),(1,3,6),(1,1,5)]),(0,[(0,0,2),(1,3,6),(1,2,4)]),(0,[(0,0,2),(1,3,6),(1,3,5)]),(0,[(0,0,2),(1,3,6),(1,5,7)]),(0,[(0,0,2),(1,5,6),(1,1,5)]),(0,[(0,0,2),(1,5,6),(1,2,3)]),(0,[(0,0,2),(1,5,6),(1,2,4)]),(0,[(0,0,2),(1,5,6),(0,4,7)]),(0,[(0,0,2),(1,1,5),(1,2,3)]),(14,[(1,1,4)]),(0,[(0,0,2),(1,1,5),(1,2,4)]),(0,[(0,0,2),(1,1,5),(0,4,7)]),(0,[(0,0,2),(1,2,3),(1,3,5)]),(16,[(0,0,1)]),(17,[(0,0,1)]),(8,[(0,3,4)]),(0,[(0,0,2),(0,4,5),(1,6,7)]),(0,[(0,0,2),(0,4,5),(1,2,7)]),(0,[(0,0,2),(0,4,5),(1,3,7)]),(7,[(0,0,3),(1,4,5)]),(7,[(1,0,4),(0,3,5)]),(0,[(0,0,3),(1,2,6),(0,1,4)]),(6,[(0,1,3)]),(5,[(1,1,2)]),(10,[(1,1,2)]),(5,[(1,2,3)]),(10,[(1,2,3)]),(2,[(1,2,3)]),(5,[(1,2,4)]),(10,[(1,2,4)]),(2,[(1,2,4)]),(0,[(0,0,3),(1,5,6),(0,1,4)]),(0,[(0,0,3),(1,5,6),(1,4,5)]),(0,[(0,0,3),(1,5,6),(0,4,7)]),(0,[(0,0,3),(0,1,4),(1,6,7)]),(0,[(0,0,3),(0,1,4),(1,5,7)]),(5,[(0,0,3),(1,4,5)]),(0,[(0,0,3),(0,4,5),(1,6,7)]),(0,[(0,0,3),(0,4,5),(1,2,7)]),(0,[(0,0,3),(0,4,5),(1,3,7)]),(10,[(0,3,4),(1,2,5)]),(0,[(0,0,4),(1,3,6),(1,1,5)]),(0,[(0,0,4),(1,3,6),(1,3,5)]),(0,[(0,0,4),(1,3,6),(1,5,7)]),(0,[(0,0,4),(1,5,6),(0,1,4)]),(0,[(0,0,4),(1,5,6),(1,1,5)]),(0,[(0,0,4),(1,5,6),(1,2,3)]),(0,[(0,0,4),(1,5,6),(1,3,5)]),(0,[(0,0,4),(0,1,4),(1,5,7)]),(0,[(0,0,4),(1,1,5),(1,2,3)]),(0,[(0,0,4),(1,1,5),(0,4,7)]),(0,[(0,0,4),(1,2,3),(1,3,5)]),(0,[(0,0,4),(0,4,5),(1,2,7)]),(0,[(0,0,4),(0,4,5),(1,3,7)]),(12,[(0,0,3),(1,4,5)]),(0,[(0,0,4),(1,3,6),(1,5,6)]),(0,[(0,0,4),(1,3,6),(0,1,7)]),(0,[(0,0,4),(1,5,6),(0,1,3)]),(10,[(0,0,3),(1,4,5)]),(14,[(1,0,4)]),(15,[(0,0,4)]),(0,[(0,0,4),(1,5,6),(0,1,7)]),(0,[(0,0,4),(1,5,6),(1,2,5)]),(0,[(0,0,4),(1,5,6),(0,2,7)]),(18,[(0,0,1)]),(0,[(0,0,4),(1,5,6),(1,2,7)]),(0,[(0,0,4),(1,5,6),(0,3,4)]),(0,[(0,0,4),(1,5,6),(0,3,7)]),(0,[(0,0,4),(1,5,6),(1,3,7)]),(0,[(0,0,4),(1,5,6),(0,4,7)]),(0,[(0,0,4),(0,1,3),(1,6,7)]),(0,[(0,0,4),(0,1,3),(1,2,7)]),(11,[(0,1,3)]),(0,[(0,0,4),(0,1,3),(1,5,7)]),(0,[(0,0,4),(0,1,4),(1,2,3)]),(0,[(0,0,4),(0,1,4),(1,3,5)]),(0,[(0,0,4),(0,1,5),(1,6,7)]),(0,[(0,0,4),(1,1,5),(1,2,5)]),(18,[(0,0,2)]),(0,[(0,0,4),(1,1,5),(1,3,5)]),(0,[(0,0,4),(1,2,3),(0,1,7)]),(0,[(0,0,4),(1,2,3),(0,6,7)]),(0,[(0,0,4),(1,2,3),(0,3,4)]),(0,[(0,0,4),(1,2,3),(0,4,5)]),(0,[(0,0,4),(0,3,4),(1,2,7)]),(0,[(0,0,4),(0,3,4),(1,5,7)]),(0,[(0,0,4),(0,3,5),(1,6,7)]),(0,[(0,0,4),(0,3,5),(1,2,7)]),(0,[(0,0,4),(1,3,5),(0,4,7)]),(0,[(0,0,5),(1,3,6),(1,2,3)]),(0,[(0,0,5),(0,1,4),(1,6,7)]),(0,[(1,0,5),(0,1,2),(1,3,7)]),(0,[(1,0,5),(0,1,2),(1,5,7)]),(0,[(1,0,5),(0,1,2),(1,2,3)]),(0,[(1,0,5),(0,1,2),(1,2,4)]),(0,[(1,0,5),(0,1,2),(0,4,6)]),(12,[(1,0,4),(0,3,5)]),(0,[(1,0,5),(0,1,4),(1,3,7)]),(0,[(1,0,5),(0,1,4),(1,5,7)]),(0,[(1,0,5),(0,1,4),(1,2,3)]),(0,[(1,0,5),(0,1,4),(0,4,6)]),(15,[(0,1,4)]),(0,[(1,0,5),(0,1,4),(1,2,5)]),(0,[(1,0,5),(0,1,4),(1,3,5)]),(10,[(1,0,4),(0,3,5)]),(0,[(1,0,5),(1,1,5),(1,2,3)]),(0,[(1,0,5),(1,1,5),(0,2,4)]),(0,[(1,0,5),(1,1,5),(0,4,6)]),(0,[(1,0,5),(1,1,5),(0,4,7)]),(0,[(1,0,5),(1,2,3),(0,1,7)]),(0,[(1,0,5),(1,2,3),(0,2,4)]),(0,[(1,0,5),(1,2,3),(0,4,7)]),(0,[(1,0,5),(1,2,3),(0,6,7)]),(0,[(1,0,5),(1,2,3),(0,4,6)]),(0,[(1,0,5),(1,2,3),(1,3,5)]),(10,[(1,0,4),(0,1,5)]),(0,[(1,0,5),(1,2,3),(1,4,5)]),(0,[(1,0,5),(0,2,4),(1,3,7)]),(0,[(1,0,5),(0,2,4),(1,5,7)]),(0,[(1,0,5),(0,2,4),(0,4,6)]),(0,[(1,0,5),(1,2,4),(0,1,7)]),(0,[(1,0,5),(1,2,4),(0,6,7)]),(0,[(1,0,5),(1,2,5),(0,4,6)]),(0,[(1,0,5),(1,2,5),(0,4,7)]),(0,[(1,0,5),(1,3,4),(0,1,7)]),(0,[(1,0,5),(1,3,4),(0,6,7)]),(0,[(1,0,5),(1,3,5),(1,4,5)]),(0,[(1,0,5),(1,3,5),(0,4,6)]),(0,[(1,0,5),(1,3,5),(0,4,7)]),(0,[(1,0,5),(1,4,5),(0,1,7)]),(0,[(1,0,5),(1,4,5),(0,2,7)]),(0,[(1,0,5),(1,4,5),(0,4,6)]),(0,[(1,0,5),(1,4,5),(0,6,7)]),(0,[(1,0,5),(0,4,6),(0,1,7)]),(0,[(1,0,5),(0,4,6),(0,2,7)]),(0,[(1,0,5),(0,4,6),(1,2,7)]),(0,[(1,0,5),(0,4,6),(1,3,7)]),(0,[(0,1,2),(1,3,6),(1,2,4)]),(0,[(0,1,2),(1,3,6),(1,3,5)]),(0,[(0,1,2),(1,3,6),(1,5,7)]),(0,[(0,1,2),(1,5,6),(1,2,3)]),(0,[(0,1,2),(1,5,6),(1,2,4)]),(0,[(0,1,2),(1,5,6),(0,4,7)]),(0,[(0,1,2),(1,2,3),(1,3,5)]),(16,[(0,0,2)]),(17,[(0,0,2)]),(0,[(0,1,2),(0,4,5),(1,6,7)]),(0,[(0,1,2),(0,4,5),(1,2,7)]),(0,[(0,1,2),(0,4,5),(1,3,7)]),(8,[(1,2,3)]),(8,[(1,2,4)]),(0,[(0,1,3),(1,5,6),(1,4,5)]),(0,[(0,1,3),(1,5,6),(0,4,7)]),(0,[(0,1,3),(0,4,5),(1,6,7)]),(0,[(0,1,3),(0,4,5),(1,2,7)]),(0,[(0,1,3),(0,4,5),(1,3,7)]),(12,[(0,3,4),(1,1,5)]),(12,[(0,3,4),(1,2,5)]),(0,[(0,1,4),(1,3,6),(1,3,5)]),(0,[(0,1,4),(1,3,6),(1,5,7)]),(0,[(0,1,4),(1,5,6),(1,2,3)]),(0,[(0,1,4),(1,5,6),(1,3,5)]),(0,[(0,1,4),(1,2,3),(1,3,5)]),(0,[(0,1,4),(0,4,5),(1,2,7)]),(0,[(0,1,4),(0,4,5),(1,3,7)]),(0,[(0,1,4),(1,3,6),(0,0,7)]),(0,[(0,1,4),(1,3,6),(1,5,6)]),(0,[(0,1,4),(1,5,6),(0,0,7)]),(0,[(0,1,4),(1,5,6),(1,2,5)]),(0,[(0,1,4),(1,5,6),(0,2,7)]),(0,[(0,1,4),(1,5,6),(1,2,7)]),(0,[(0,1,4),(1,5,6),(0,3,4)]),(0,[(0,1,4),(1,5,6),(0,3,7)]),(0,[(0,1,4),(1,5,6),(1,3,7)]),(0,[(0,1,4),(1,5,6),(0,4,7)]),(0,[(0,1,4),(1,2,3),(0,0,7)]),(0,[(0,1,4),(1,2,3),(0,6,7)]),(0,[(0,1,4),(1,2,3),(0,3,4)]),(0,[(0,1,4),(1,2,3),(0,4,5)]),(0,[(0,1,4),(0,3,4),(1,2,7)]),(0,[(0,1,4),(0,3,4),(1,5,7)]),(0,[(0,1,4),(0,3,5),(1,6,7)]),(0,[(0,1,4),(0,3,5),(1,2,7)]),(0,[(0,1,4),(1,3,5),(0,4,7)]),(0,[(0,1,5),(1,3,6),(1,2,3)]),(0,[(1,1,5),(1,2,3),(0,0,7)]),(0,[(1,1,5),(1,2,3),(0,2,4)]),(0,[(1,1,5),(1,2,3),(0,4,7)]),(0,[(1,1,5),(1,2,3),(0,6,7)]),(0,[(1,1,5),(1,2,3),(0,4,6)]),(0,[(1,1,5),(1,2,3),(1,3,5)]),(5,[(1,0,4),(0,1,5)]),(0,[(1,1,5),(1,2,3),(1,4,5)]),(0,[(1,1,5),(0,2,4),(1,3,7)]),(0,[(1,1,5),(0,2,4),(1,5,7)]),(0,[(1,1,5),(0,2,4),(0,4,6)]),(0,[(1,1,5),(1,2,4),(0,0,7)]),(0,[(1,1,5),(1,2,4),(0,6,7)]),(0,[(1,1,5),(1,2,5),(0,4,6)]),(0,[(1,1,5),(1,2,5),(0,4,7)]),(0,[(1,1,5),(1,3,4),(0,0,7)]),(0,[(1,1,5),(1,3,4),(0,6,7)]),(0,[(1,1,5),(1,3,5),(1,4,5)]),(0,[(1,1,5),(1,3,5),(0,4,6)]),(0,[(1,1,5),(1,3,5),(0,4,7)]),(15,[(0,2,4)]),(0,[(1,1,5),(1,4,5),(0,0,7)]),(0,[(1,1,5),(1,4,5),(0,2,7)]),(0,[(1,1,5),(1,4,5),(0,4,6)]),(0,[(1,1,5),(1,4,5),(0,6,7)]),(0,[(1,1,5),(0,4,6),(0,0,7)]),(0,[(1,1,5),(0,4,6),(0,2,7)]),(0,[(1,1,5),(0,4,6),(1,2,7)]),(0,[(1,1,5),(0,4,6),(1,3,7)]),(0,[(0,2,3),(1,5,6),(0,4,7)]),(0,[(0,2,3),(0,4,5),(1,6,7)]),(0,[(0,2,3),(0,4,5),(1,2,7)]),(0,[(0,2,3),(0,4,5),(1,3,7)]),(0,[(1,2,3),(0,0,6),(0,1,6)]),(0,[(1,2,3),(0,0,6),(1,5,7)]),(0,[(1,2,3),(0,0,6),(1,2,4)]),(0,[(1,2,3),(0,0,6),(1,3,5)]),(0,[(1,2,3),(0,1,6),(1,5,7)]),(0,[(1,2,3),(0,1,6),(1,2,4)]),(0,[(1,2,3),(0,1,6),(1,3,5)]),(0,[(1,2,3),(0,2,4),(1,3,5)]),(0,[(1,2,3),(1,2,4),(0,0,7)]),(0,[(1,2,3),(1,2,4),(0,1,7)]),(0,[(1,2,3),(0,2,5),(1,3,7)]),(14,[(1,3,4)]),(17,[(1,0,3)]),(0,[(1,2,3),(0,2,5),(1,4,7)]),(0,[(1,2,3),(0,3,4),(1,5,7)]),(0,[(1,2,3),(1,3,5),(0,2,7)]),(0,[(1,2,3),(1,3,5),(0,4,7)]),(0,[(1,2,3),(0,0,6),(1,4,6)]),(0,[(1,2,3),(0,0,6),(0,3,4)]),(0,[(1,2,3),(0,0,6),(0,5,6)]),(0,[(1,2,3),(0,1,6),(1,4,6)]),(5,[(0,0,1),(1,4,5)]),(0,[(1,2,3),(0,1,6),(0,3,4)]),(0,[(1,2,3),(0,1,6),(0,5,6)]),(0,[(1,2,3),(0,3,4),(0,4,5)]),(0,[(1,2,3),(1,3,4),(0,0,7)]),(0,[(1,2,3),(1,3,4),(0,1,7)]),(0,[(1,2,3),(1,3,4),(1,3,5)]),(0,[(1,2,3),(1,3,5),(0,0,7)]),(0,[(1,2,3),(1,3,5),(0,1,7)]),(0,[(1,2,3),(1,3,5),(0,4,6)]),(0,[(1,2,3),(1,3,5),(0,6,7)]),(0,[(1,2,3),(1,3,5),(1,4,5)]),(0,[(1,2,3),(1,3,5),(1,4,7)]),(18,[(1,0,3)]),(0,[(1,2,3),(1,4,6),(0,0,7)]),(0,[(1,2,3),(1,4,6),(0,1,7)]),(0,[(1,2,3),(0,5,6),(1,4,7)]),(0,[(1,2,3),(1,5,6),(0,0,7)]),(0,[(1,2,3),(1,5,6),(0,1,7)]),(0,[(1,2,3),(0,4,5),(1,3,7)]),(0,[(1,2,3),(0,4,5),(1,6,7)]),(0,[(1,2,3),(1,4,5),(0,0,7)]),(0,[(1,2,3),(1,4,5),(0,1,7)]),(0,[(1,2,3),(1,4,5),(0,6,7)]),(0,[(0,2,4),(1,3,6),(1,3,5)]),(0,[(0,2,4),(0,4,5),(1,3,7)]),(0,[(1,2,4),(0,0,6),(1,5,7)]),(0,[(1,2,4),(0,0,6),(1,3,5)]),(0,[(1,2,4),(0,1,6),(1,5,7)]),(0,[(1,2,4),(0,1,6),(1,3,5)]),(0,[(1,2,4),(1,3,5),(0,6,7)]),(18,[(1,1,4)]),(18,[(1,2,4)]),(18,[(1,3,4)]),(2,[(1,1,2)]),(8,[(1,1,2)]),(0,[(0,3,4),(1,2,6),(0,0,7)]),(0,[(0,3,4),(1,2,6),(0,1,7)]),(0,[(0,3,4),(1,5,6),(0,4,7)]),(0,[(0,3,4),(0,4,5),(1,2,7)]),(0,[(0,3,4),(0,4,5),(1,3,7)]),(0,[(1,3,4),(0,0,6),(1,5,7)]),(0,[(1,3,4),(0,0,6),(1,3,5)]),(0,[(1,3,4),(0,1,6),(1,5,7)]),(0,[(1,3,4),(0,1,6),(1,3,5)]),(0,[(1,3,5),(0,2,6),(1,2,6)]),(0,[(1,3,5),(1,2,6),(0,0,7)]),(0,[(1,3,5),(1,2,6),(0,1,7)]),(0,[(1,3,5),(1,4,5),(0,0,7)]),(0,[(1,3,5),(1,4,5),(0,1,7)]),(0,[(1,3,5),(1,4,5),(0,2,7)]),(0,[(1,3,5),(1,4,5),(0,4,6)]),(0,[(1,3,5),(0,4,6),(1,2,7)]),(0,[(1,3,5),(0,4,6),(1,3,7)]),(0,[(1,3,5),(1,4,6),(0,0,7)]),(0,[(1,3,5),(1,4,6),(0,1,7)]),(0,[(1,3,5),(1,4,6),(0,2,7)]),(0,[(0,4,5),(1,2,6),(0,0,7)]),(0,[(0,4,5),(1,2,6),(0,1,7)]),(0,[(0,4,5),(1,2,6),(0,3,7)]),(0,[(0,4,5),(1,3,6),(1,2,7)]),(0,[(0,4,5),(1,3,6),(0,0,7)]),(0,[(0,4,5),(1,3,6),(0,1,7)]),(0,[(0,4,5),(1,3,6),(0,2,7)]),(15,[(1,1,3)]),(15,[(1,2,3)]),(0,[(1,4,5),(0,2,6),(1,3,7)]),(2,[(0,3,4),(1,1,5)]),(2,[(0,3,4),(1,2,5)]),(0,[(0,0,2),(1,1,5),(1,2,4),(0,7,8)]),(8,[(0,3,4),(1,1,5)]),(8,[(0,3,4),(1,2,5)]),(0,[(0,0,3),(1,2,6),(0,1,4),(1,5,8)]),(5,[(0,0,3),(1,2,5)]),(5,[(0,0,3),(1,1,2)]),(0,[(0,0,3),(0,1,4),(1,5,6)]),(5,[(1,1,2),(1,2,4)]),(10,[(1,1,2),(1,2,4)]),(0,[(0,0,3),(1,5,6),(0,1,4),(1,5,8)]),(0,[(0,0,3),(1,5,6),(0,1,4),(1,7,8)]),(0,[(0,0,4),(1,5,6),(1,2,3),(1,3,5)]),(0,[(0,0,4),(1,3,6),(1,5,6),(0,1,7)]),(0,[(0,0,4),(1,3,6),(1,5,6),(1,3,5)]),(0,[(0,0,4),(1,3,6),(0,1,7),(1,5,8)]),(0,[(0,0,4),(1,5,6),(0,1,3),(1,2,8)]),(0,[(0,0,4),(1,5,6),(0,1,3),(1,5,8)]),(0,[(0,0,4),(1,5,6),(0,1,3),(1,7,8)]),(0,[(0,0,4),(1,5,6),(0,1,4),(1,2,3)]),(0,[(0,0,4),(1,5,6),(0,1,4),(0,2,7)]),(0,[(0,0,4),(1,5,6),(0,1,4),(1,3,5)]),(0,[(0,0,4),(1,5,6),(1,1,5),(1,2,3)]),(0,[(0,0,4),(1,5,6),(1,1,5),(1,2,5)]),(0,[(0,0,4),(1,5,6),(1,1,5),(0,2,7)]),(0,[(0,0,4),(1,5,6),(1,1,5),(1,3,5)]),(0,[(0,0,4),(1,5,6),(1,2,3),(0,1,8)]),(0,[(0,0,4),(1,5,6),(1,2,3),(0,3,4)]),(0,[(0,0,4),(1,5,6),(1,2,3),(0,7,8)]),(0,[(0,0,4),(1,5,6),(0,2,7),(1,3,8)]),(0,[(0,0,4),(1,5,6),(0,2,7),(1,3,5)]),(0,[(0,0,4),(1,5,6),(0,2,7),(0,4,7)]),(0,[(0,0,4),(1,5,6),(0,3,4),(1,2,8)]),(0,[(0,0,4),(1,5,6),(0,3,4),(1,5,8)]),(0,[(0,0,4),(1,5,6),(1,3,5),(0,3,7)]),(0,[(0,0,4),(1,5,6),(0,3,7),(1,2,8)]),(0,[(0,0,4),(1,5,6),(1,3,7),(0,1,8)]),(10,[(0,0,3),(1,2,5)]),(10,[(0,0,3),(1,1,2)]),(0,[(0,0,4),(0,1,4),(1,5,7),(1,2,3)]),(0,[(0,0,4),(0,1,4),(1,5,7),(0,2,8)]),(0,[(0,0,4),(0,1,4),(1,5,7),(1,3,5)]),(0,[(0,0,4),(0,1,4),(1,2,3),(1,3,5)]),(0,[(0,0,4),(1,1,5),(1,2,3),(0,6,8)]),(0,[(0,0,4),(1,1,5),(1,2,3),(1,3,5)]),(0,[(0,0,4),(1,1,5),(1,2,3),(0,7,8)]),(0,[(0,0,4),(1,1,5),(1,2,3),(0,4,7)]),(0,[(0,0,4),(1,2,3),(0,1,7),(1,5,8)]),(0,[(0,0,4),(1,2,3),(0,6,7),(1,5,8)]),(0,[(0,0,4),(1,2,3),(0,6,7),(1,3,5)]),(0,[(0,0,4),(1,2,3),(0,1,7),(1,3,5)]),(0,[(0,0,4),(1,2,3),(0,3,4),(1,5,8)]),(0,[(0,0,4),(1,2,3),(1,3,5),(0,4,8)]),(0,[(0,0,4),(1,2,3),(0,4,5),(1,3,8)]),(17,[(0,1,4)]),(0,[(0,0,4),(0,4,5),(1,3,7),(1,2,8)]),(0,[(1,0,5),(0,1,2),(1,2,4),(0,6,8)]),(0,[(1,0,5),(0,1,4),(1,5,7),(1,2,3)]),(0,[(1,0,5),(0,1,4),(1,5,7),(1,2,5)]),(0,[(1,0,5),(0,1,4),(1,5,7),(0,2,8)]),(0,[(1,0,5),(0,1,4),(1,5,7),(1,3,5)]),(0,[(1,0,5),(0,1,4),(1,2,3),(0,7,8)]),(0,[(1,0,5),(0,1,4),(1,2,3),(1,3,5)]),(0,[(1,0,5),(0,1,4),(1,2,3),(0,6,8)]),(0,[(1,0,5),(0,1,4),(1,2,3),(0,4,6)]),(0,[(1,0,5),(1,1,5),(1,2,3),(0,6,8)]),(18,[(1,0,3),(0,1,5)]),(0,[(1,0,5),(1,1,5),(1,2,3),(0,7,8)]),(18,[(1,0,3),(0,2,5)]),(0,[(1,0,5),(1,1,5),(1,2,3),(0,4,6)]),(0,[(1,0,5),(1,1,5),(1,2,3),(0,4,7)]),(0,[(1,0,5),(1,1,5),(0,2,4),(1,5,8)]),(0,[(1,0,5),(1,2,3),(0,1,7),(0,4,6)]),(0,[(1,0,5),(1,2,3),(0,1,7),(0,6,7)]),(0,[(1,0,5),(1,2,3),(1,3,5),(0,6,7)]),(0,[(1,0,5),(1,2,3),(1,3,5),(1,4,5)]),(0,[(1,0,5),(1,2,3),(1,3,5),(0,4,6)]),(0,[(1,0,5),(1,2,3),(1,3,5),(0,4,8)]),(0,[(1,0,5),(1,2,3),(0,6,7),(1,4,8)]),(0,[(1,0,5),(1,2,3),(0,6,7),(1,5,8)]),(0,[(1,0,5),(1,2,3),(0,6,7),(1,4,5)]),(0,[(1,0,5),(1,2,3),(1,4,5),(0,1,8)]),(0,[(1,0,5),(1,2,3),(1,4,5),(0,7,8)]),(0,[(1,0,5),(1,2,3),(1,4,5),(0,4,6)]),(0,[(1,0,5),(1,2,3),(1,4,5),(0,6,8)]),(0,[(1,0,5),(1,3,5),(1,4,5),(0,6,8)]),(0,[(1,0,5),(1,4,5),(0,2,7),(1,3,8)]),(0,[(1,0,5),(0,4,6),(1,3,7),(0,1,8)]),(0,[(0,1,4),(1,5,6),(1,2,3),(1,3,5)]),(0,[(0,1,4),(1,3,6),(0,0,7),(1,5,8)]),(0,[(0,1,4),(1,3,6),(0,0,7),(1,5,6)]),(0,[(0,1,4),(1,3,6),(1,5,6),(1,3,5)]),(0,[(0,1,4),(1,5,6),(1,2,3),(0,0,8)]),(0,[(0,1,4),(1,5,6),(1,2,3),(0,3,4)]),(0,[(0,1,4),(1,5,6),(1,2,3),(0,7,8)]),(0,[(0,1,4),(1,5,6),(0,2,7),(1,3,8)]),(0,[(0,1,4),(1,5,6),(0,2,7),(1,3,5)]),(0,[(0,1,4),(1,5,6),(0,2,7),(0,4,7)]),(0,[(0,1,4),(1,5,6),(0,3,4),(1,2,8)]),(0,[(0,1,4),(1,5,6),(0,3,4),(1,5,8)]),(0,[(0,1,4),(1,5,6),(1,3,5),(0,3,7)]),(0,[(0,1,4),(1,5,6),(0,3,7),(1,2,8)]),(0,[(0,1,4),(1,5,6),(1,3,7),(0,0,8)]),(0,[(0,1,4),(1,2,3),(0,0,7),(1,5,8)]),(0,[(0,1,4),(1,2,3),(0,0,7),(1,3,5)]),(0,[(0,1,4),(1,2,3),(0,6,7),(1,5,8)]),(0,[(0,1,4),(1,2,3),(0,6,7),(1,3,5)]),(0,[(0,1,4),(1,2,3),(0,3,4),(1,5,8)]),(0,[(0,1,4),(1,2,3),(1,3,5),(0,4,8)]),(0,[(0,1,4),(1,2,3),(0,4,5),(1,3,8)]),(17,[(0,2,4)]),(0,[(0,1,4),(0,4,5),(1,3,7),(1,2,8)]),(0,[(1,1,5),(1,2,3),(0,0,7),(0,4,6)]),(0,[(1,1,5),(1,2,3),(0,0,7),(0,6,7)]),(0,[(1,1,5),(1,2,3),(1,3,5),(0,6,7)]),(0,[(1,1,5),(1,2,3),(1,3,5),(1,4,5)]),(0,[(1,1,5),(1,2,3),(1,3,5),(0,4,6)]),(0,[(1,1,5),(1,2,3),(1,3,5),(0,4,8)]),(0,[(1,1,5),(1,2,3),(0,6,7),(1,4,8)]),(0,[(1,1,5),(1,2,3),(0,6,7),(1,5,8)]),(0,[(1,1,5),(1,2,3),(0,6,7),(1,4,5)]),(0,[(1,1,5),(1,2,3),(1,4,5),(0,0,8)]),(0,[(1,1,5),(1,2,3),(1,4,5),(0,7,8)]),(0,[(1,1,5),(1,2,3),(1,4,5),(0,4,6)]),(0,[(1,1,5),(1,2,3),(1,4,5),(0,6,8)]),(0,[(1,1,5),(1,3,5),(1,4,5),(0,6,8)]),(0,[(1,1,5),(1,4,5),(0,2,7),(1,3,8)]),(0,[(1,1,5),(0,4,6),(1,3,7),(0,0,8)]),(0,[(1,2,3),(0,0,6),(1,5,7),(0,4,8)]),(0,[(1,2,3),(0,1,6),(1,5,7),(0,4,8)]),(10,[(0,0,1),(1,4,5)]),(0,[(1,2,3),(0,0,6),(1,5,7),(0,3,4)]),(0,[(1,2,3),(0,0,6),(0,3,4),(1,5,8)]),(0,[(1,2,3),(0,0,6),(1,3,5),(0,6,8)]),(0,[(1,2,3),(0,0,6),(1,3,5),(0,4,8)]),(17,[(1,0,3),(0,1,5)]),(0,[(1,2,3),(0,0,6),(0,5,6),(1,4,8)]),(0,[(1,2,3),(0,1,6),(1,5,7),(0,3,4)]),(0,[(1,2,3),(0,1,6),(0,3,4),(1,5,8)]),(0,[(1,2,3),(0,1,6),(1,3,5),(0,6,8)]),(0,[(1,2,3),(0,1,6),(1,3,5),(0,4,8)]),(17,[(1,0,3),(0,2,5)]),(0,[(1,2,3),(0,1,6),(0,5,6),(1,4,8)]),(0,[(1,2,3),(0,3,4),(1,5,7),(0,4,8)]),(0,[(1,2,3),(1,3,4),(0,0,7),(1,5,8)]),(0,[(1,2,3),(1,3,4),(0,0,7),(1,3,5)]),(0,[(1,2,3),(1,3,4),(0,1,7),(1,5,8)]),(0,[(1,2,3),(1,3,4),(0,1,7),(1,3,5)]),(0,[(1,2,3),(1,3,5),(1,4,5),(0,0,8)]),(0,[(1,2,3),(1,3,5),(1,4,5),(0,1,8)]),(0,[(1,2,3),(1,3,5),(1,4,5),(0,6,8)]),(0,[(1,2,3),(1,3,5),(1,4,5),(0,4,7)]),(0,[(1,2,3),(1,3,5),(0,4,7),(1,6,8)]),(0,[(1,2,3),(1,3,5),(1,4,7),(0,0,8)]),(0,[(1,2,3),(1,3,5),(1,4,7),(0,1,8)]),(0,[(1,2,3),(1,3,5),(1,4,7),(0,6,8)]),(18,[(1,1,4),(1,3,4)]),(3,[(1,0,1)]),(18,[(1,2,4),(1,3,4)]),(9,[(1,0,1)]),(15,[(1,0,3),(1,2,3)]),(15,[(1,1,3),(1,2,3)]),(0,[(0,0,4),(1,5,6),(0,1,4),(1,2,3),(1,3,5)]),(0,[(0,0,4),(1,5,6),(1,1,5),(1,2,3),(1,3,5)]),(0,[(0,0,4),(1,5,6),(1,1,5),(1,2,3),(0,7,9)]),(0,[(0,0,4),(1,5,6),(1,1,5),(1,2,3),(0,8,9)]),(0,[(0,0,4),(1,5,6),(1,2,3),(0,1,8),(1,5,9)]),(0,[(0,0,4),(1,5,6),(1,2,3),(0,1,8),(1,3,5)]),(14,[(1,0,4),(1,2,4)]),(0,[(0,0,4),(1,5,6),(1,2,3),(0,3,4),(1,5,9)]),(0,[(0,0,4),(1,5,6),(1,2,3),(1,3,5),(0,7,8)]),(0,[(0,0,4),(1,5,6),(0,2,7),(1,3,8),(1,3,5)]),(0,[(0,0,4),(1,5,6),(1,3,5),(0,3,7),(1,2,9)]),(0,[(0,0,4),(0,1,4),(1,5,7),(1,2,3),(1,3,5)]),(0,[(0,0,4),(1,1,5),(1,2,3),(0,6,8),(1,5,9)]),(0,[(0,0,4),(1,1,5),(1,2,3),(1,3,5),(0,7,8)]),(0,[(0,0,4),(1,2,3),(0,6,7),(1,5,8),(1,3,5)]),(17,[(0,1,4),(0,2,4)]),(0,[(1,0,5),(0,1,4),(1,5,7),(1,2,3),(1,3,5)]),(0,[(1,0,5),(0,1,4),(1,5,7),(1,2,3),(0,6,9)]),(0,[(1,0,5),(0,1,4),(1,5,7),(1,2,3),(0,8,9)]),(0,[(1,0,5),(0,1,4),(1,2,3),(0,7,8),(1,5,9)]),(0,[(1,0,5),(0,1,4),(1,2,3),(1,3,5),(0,6,8)]),(0,[(1,0,5),(1,1,5),(1,2,3),(0,6,8),(0,4,7)]),(0,[(1,0,5),(1,1,5),(1,2,3),(0,7,8),(0,4,6)]),(0,[(1,0,5),(1,2,3),(1,3,5),(0,6,7),(0,4,8)]),(0,[(1,0,5),(1,2,3),(1,3,5),(1,4,5),(0,6,9)]),(0,[(0,1,4),(1,5,6),(1,2,3),(0,0,8),(1,5,9)]),(0,[(0,1,4),(1,5,6),(1,2,3),(0,0,8),(1,3,5)]),(14,[(1,1,4),(1,2,4)]),(0,[(0,1,4),(1,5,6),(1,2,3),(0,3,4),(1,5,9)]),(0,[(0,1,4),(1,5,6),(1,2,3),(1,3,5),(0,7,8)]),(0,[(0,1,4),(1,5,6),(0,2,7),(1,3,8),(1,3,5)]),(0,[(0,1,4),(1,5,6),(1,3,5),(0,3,7),(1,2,9)]),(0,[(0,1,4),(1,2,3),(0,6,7),(1,5,8),(1,3,5)]),(17,[(0,2,4),(0,1,4)]),(0,[(1,1,5),(1,2,3),(1,3,5),(0,6,7),(0,4,8)]),(0,[(1,1,5),(1,2,3),(1,3,5),(1,4,5),(0,6,9)]),(0,[(1,2,3),(0,1,6),(1,5,7),(0,3,4),(1,5,9)]),(0,[(0,0,4),(1,5,6),(1,1,5),(1,2,3),(1,3,5),(0,8,9)]),(0,[(1,0,5),(0,1,4),(1,5,7),(1,2,3),(1,3,5),(0,6,9)])]
def b16_t : Tabs := (b16_C.map (mkCut false b16_Z),[],[(80,37,67,48,31,68),(68,35,67,39,37,96),(68,35,67,39,31,96),(39,67,35,68,31,96),(72,38,67,42,31,68),(68,35,67,39,38,96),(80,44,67,48,31,68),(72,37,67,41,44,68),(80,44,67,48,31,72),(48,67,35,80,31,96),(42,37,44,39,35,41),(72,38,67,42,44,68),(41,38,35,42,44,39),(39,44,37,42,38,41),(80,35,67,48,31,68),(42,67,35,72,31,96),(41,67,35,72,31,96),(80,38,67,48,31,68),(42,37,44,39,38,41),(41,38,44,39,37,42)],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,64),(0,31),(0,30),(0,49),(0,28),(0,37),(0,7),(0,6),(0,17),(0,10),(0,41),(3,0),(0,11),(2,0),(0,52),(0,29)],0x1e0000220ffffee80000000000000000000000000000000000000000000f0000117fffff0fff00000000000000000000000000000000000000000000000000000000000030000100000000000000000000000000000000000000000000000000000007800008bee800000000000000000000000000000000000000000000000000000000700001000000000000000000000000000000000000000000000001e000022fff0ffffee0000000000000000000000000000000000000000000000000000003c000045ee80000000000000000000000000000000000000000000000000001e000022ffee80000000000000000000000000000000000000000000000000000003c000044e80000000000000000000000000000000000000000000000000000007800008ae800000000000000000000000000000000000000000000001e000022ff0ffffee80000000000000000000000000000000000000000000000000f0000110ffffee800000000000000000000000000000000000000000001e000022fffff0fffe0000000000000000000000000000000000000000000000000003c0000450ffffee80000000000000000000000000000000000000000000000007800008b0ffffee8000000000000000000000000000000000000000000000117ffffffff00000000000000000000000000000000000000000000000000000000f00001170ffffee80000000000000000000000000000000000000000000000000000f0000117fee8000000000000000000000000000000000000000000000000000000f0000116e80000000000000000000000000000000000000000000000000000000f0000106800000000000000000000000000000000000000000000000000000003000004480000000000000000000000000000000000000000000000000000000100000228000000000))
theorem b16_W : TabsP false b16_R b16_T b16_t := ⟨cutsGood b16_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b16_d : List Nat := [0,1,2,3,4,5,6,718,7,8,9,10,738]
def b16_P : List Nat := [90,14,719,13,727,52,21,39,722,725,731,724,54,51,269,153,53,45,66,310,121,218,65,249,723,461,71,245,729,93,267,287,268,83,626,47,728,64,570,513,720,95,439,81,228,48,50,208,207,273,11,721,730,68,118,677,414,676,229,120,604,366,528,263,193,17,369,512,305,354,23,76,257,145,146,206,223,27,75,123,114,370,201,256,259,371,726,19,253,254,255,260,443,152,673,482,77,438,78,309,171,25,124,192,431,651,483,365,262,198,135,49,307,430,433,657,675,321,373,232,258,94,308,119,122,190,397,428,74,125,35,515,516,237,137,79,400,224,157,234,36,322,500,132,197,584,544,608,610,73,278,318,367,368,383,394,37,80,126,524,156,508,70,251,82,117,398,15,29,31,97,20,30,244,542,563,261,588,372,628,735,644,467,222,69,289,141,104,105,115,384,396,46,22,154,32,243,231,266,279,381,437,55,250,252,306,353,116,441,183,56,59,16,86,106,107,108,130,139,151,182,34,194,195,196,12,18,24,28,33,686,707,518,519,280,282,313,324,596,599,363,364,619,636,639,667,510,67,72,265,272,294,87,297,320,325,113,374,375,376,377,378,379,382,401,427,444,447,459,161,499,41,57,58,88,92,96,98,102,110,128,133,26,155,165,167,168,172,177,180,181,186,187,189,711,682,705,247,248,538,276,281,555,556,561,562,567,568,295,296,573,579,580,591,606,611,618,621,390,631,640,645,648,509,40,241,264,270,271,274,277,284,288,304,312,328,335,336,340,341,342,343,344,345,347,348,360,380,389,129,392,411,412,413,417,418,446,450,456,460,472,490,496,497,498,502,503,504,42,43,44,61,63,84,89,103,112,131,140,142,149,160,178,185,191,693,681,684,550,480,695,616,448,517,239,525,529,530,531,535,536,537,540,541,545,546,547,552,557,558,560,564,565,566,569,571,572,575,576,578,581,582,583,585,589,590,592,594,600,601,603,605,607,609,612,613,614,615,617,620,622,623,624,391,629,630,632,633,634,635,638,641,643,649,650,654,655,661,664,665,666,669,670,671,203,204,205,210,211,216,220,233,238,240,275,283,285,286,290,291,292,293,299,314,316,317,326,331,334,337,349,350,351,352,385,393,399,402,403,408,410,419,420,422,434,442,445,452,455,457,458,469,470,471,475,477,478,489,491,492,493,494,495,501,514,38,62,85,91,100,111,127,136,138,147,162,163,164,170,174,176,179,184,188,678,680,683,687,689,691,692,696,698,699,700,701,702,703,704,708,710,479,674,712,713,646,520,521,522,526,527,533,543,548,549,551,553,554,559,481,577,586,593,595,597,598,602,359,625,627,637,642,652,653,656,658,662,663,668,199,200,202,209,732,212,213,217,219,221,225,226,227,230,235,242,246,298,300,301,302,303,311,319,323,327,330,332,333,338,339,346,355,356,357,361,362,386,387,388,395,406,409,415,416,421,423,429,432,435,436,440,449,453,462,463,464,465,466,468,473,474,476,484,486,488,505,506,511,60,99,101,109,134,143,144,148,150,159,166,169,175,715,716,690,672,697,706,532,534,539,647,660,736,737,214,215,315,329,404,405,407,424,425,426,451,485,487,507,158,173,679,685,688,694,709,714,523,574,587,659,733,236,734,358,454]
noncomputable def b16_D11 : List StD := ([
([c8,c7,c6,c5,b0,a0,c0],0x1006b06b0006b0006b00006b000006b000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b16_P b16_d 900 p.2 b16_d)
noncomputable def b16_D10 : List StD := ([
([c8,d4,c6,c5,b0,a0,c0],0x10018f018f00018f00018f000018f0000018f000),
([d3,c7,c6,c5,b0,a0,c0],0x10018a018a00018a00018a000018a0000018a000),
([c8,c7,c5,c9,b0,a0,c0],0x10019e019e00019e00019e00202019e020200019e000),
([c7,c6,c5,b0,a0,c0,d1],0x100001b801b801b800001b800001b8000001b800),
([c8,c6,c5,b0,a0,c0,d2],0x1002001ce01ce01ce02020201ce020001ce02020001ce020),
([g0,c8,c7,c6,c5,b0,a0,c0],0x1003ca03ca0003ca0003ca00003ca000003ca0000003ca0000),
([f4,c8,c7,c6,c5,b0,a0,c0],0x1002d802d80002d80002d800002d8000002d80000002d80000),
([i5,c8,c7,c6,c5,b0,a0,c0],0x1003ad03ad0003ad0003ad002003ad000000000003ad00020),
([d3,c8,c7,c6,c5,b0,a0,c0],0x10018a018a00018a00018a000018a0000018a00000018a00020),
([p3,c8,c7,c6,c5,b0,a0,c0],0x1003cb03cb0003cb0003cb00003cb000003cb0000003cb00020),
([c8,f5,c7,c6,c5,b0,a0,c0],0x1002dc02dc0002dc0002dc00002dc000002dc0000002dc0000),
([c8,i8,c7,c6,c5,b0,a0,c0],0x10038a038a00038a00038a0020038a0000038a0000000000),
([c8,d4,c7,c6,c5,b0,a0,c0],0x10018f018f00018f00018f000018f0000018f00000018f0000),
([c8,p4,c7,c6,c5,b0,a0,c0],0x1003cc03cc0003cc0003cc00003cc000003cc0000003cc0000),
([c8,c7,f8,c6,c5,b0,a0,c0],0x1004040004000400006b00020040000000000),
([c8,c7,k4,c6,c5,b0,a0,c0],0x1004bb04bb0004bb0004bb00004bb00020020000000000),
([c8,c7,h7,c6,c5,b0,a0,c0],0x1003cd03cd0003cd0003cd00003cd000003cd0000003cd0000),
([c8,c7,p5,c6,c5,b0,a0,c0],0x1002dd02dd0002dd0002dd00002dd000002dd0000002dd0000),
([c8,c7,c6,o5,c5,b0,a0,c0],0x1004040004000000040000040000000000),
([c8,c7,c6,r5,c5,b0,a0,c0],0x100707020070202020200070200200200000070000),
([c8,c7,c6,f9,c5,b0,a0,c0],0x10038c038c00038c00038c000038c0002020200200000000),
([c8,c7,c6,u2,c5,b0,a0,c0],0x1003be03be0003be0003be00003be000200200200000000),
([c8,c7,c6,c5,g9,b0,a0,c0],0x1004040006b0004000040000040000000000),
([c8,c7,c6,c5,h9,b0,a0,c0],0x10070702020702020700007020202002000000702000),
([c8,c7,c6,c5,c9,b0,a0,c0],0x10019e019e00019e00019e000019e00020019e0200200019e0000),
([c8,c7,c6,c5,b0,e0,a0,c0],0x1000029d029d029d000029d000029d00002029d00000029d000),
([c8,c7,c6,c5,b0,a0,j7,c0],0x10000406b040000400004000004000000000),
([c8,c7,c6,c5,b0,a0,j8,c0],0x10200070707020202070020070202000200002007000),
([c8,c7,c6,c5,b0,a0,e8,c0],0x100002d902d902d900002d900002d90002002d90000002d9000),
([c8,c7,c6,c5,b0,a0,f2,c0],0x100003ce03ce03ce00003ce00003ce00202003ce02000003ce000),
([c8,c7,c6,c5,b0,a0,c0,d1],0x100006b040400004000040000040000004000),
([c8,c7,c6,c5,b0,a0,c0,d2],0x1002007070702020207020007020002070202000070002),
([c8,c7,c6,c5,b0,a0,c0,f3],0x100002da02da02da00002da00002da0020002da0000002da000),
([c8,c7,c6,c5,b0,a0,c0,d0],0x1000028b028b028b000028b000028b0020202028b0202000028b000),
([c8,c7,c6,c5,b0,a0,c0,d7],0x100002bd02bd02bd00002bd00002bd0020002bd0000002bd000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b16_P b16_d 900 p.2 b16_d)
noncomputable def b16_D9 : List StD := ([
([c8,k8,c6,c5,b0,a0,c0],0x100404000400040000400000000),
([c8,e7,c6,c5,b0,a0,c0],0x10019b019b00019b00019b019b00019b0000019b000),
([m7,c7,c6,c5,b0,a0,c0],0x10070702020700070202002000007000),
([d3,d4,c6,c5,b0,a0,c0],0x1001980198000198000198000019800000198000),
([e6,c7,c6,c5,b0,a0,c0],0x10019a019a00019a00019a019a00019a0000019a000),
([c8,A0,c6,c5,b0,a0,c0],0x100404000400040000400000000),
([c8,n8,c6,c5,b0,a0,c0],0x1004bf04bf0004bf0004bf00004bf000004bf000),
([c8,l9,c6,c5,b0,a0,c0],0x1004cb04cb0004cb0004cb00004cb000004cb000),
([c8,c7,f6,c5,b0,a0,c0],0x100404000400040000400000000),
([c8,c7,f7,c5,b0,a0,c0],0x10070702020700070202002000007000),
([A5,c7,c6,c5,b0,a0,c0],0x100706e0200700070202002000007000),
([c8,c7,c6,m9,b0,a0,c0],0x1002a902a90002a90002a9002002a900000000),
([n7,c7,c6,c5,b0,a0,c0],0x1004be04be0004be0004be00004be000004be000),
([l8,c7,c6,c5,b0,a0,c0],0x1004ca04ca0004ca0004ca00004ca000004ca000),
([c8,c7,p9,c5,b0,a0,c0],0x1003c903c90003c90003c900003c9000003c9000),
([c8,k1,c6,c5,b0,a0,c0],0x1003c803c80003c80003c800003c8000003c8000),
([k0,c7,c6,c5,b0,a0,c0],0x1003bf03bf0003bf0003bf00003bf000003bf000),
([c7,p8,c6,c5,b0,a0,c0],0x1004040004000400000002004000),
([c8,n0,c6,c5,b0,a0,c0],0x1007070007000700200200000000),
([g0,f8,c6,c5,b0,a0,c0],0x100404000400040000000004000),
([c8,A1,c6,c5,b0,a0,c0],0x100706e0200700070202002000007000),
([c7,A6,c6,c5,b0,a0,c0],0x100404000400040000000004000),
([c8,c7,q5,c5,b0,a0,c0],0x1003f803f80003f80003f800200200000000),
([c7,c6,A8,c5,b0,a0,c0],0x100404000400000004000004000),
([c8,c7,t8,c5,b0,a0,c0],0x100489048900048900048900200200000000),
([c8,c6,A9,c5,b0,a0,c0],0x1007070200702002000070200007000),
([c7,c6,c5,B0,b0,a0,c0],0x1004040000004000040002004000),
([c8,c6,c5,B1,b0,a0,c0],0x1007070200200070000700000000),
([c8,c7,c6,j1,b0,a0,c0],0x1001cd01cd0001cd0001cd00001cd000001cd000),
([c8,c7,c5,l7,b0,a0,c0],0x1004c904c90004c90004c9002004c900000000),
([c8,c7,f9,c9,b0,a0,c0],0x1003bc03bc0003bc0003bc002003bc00000000),
([c8,e7,c5,c9,b0,a0,c0],0x10019b019b00019b00019b000019b00029b0019b000),
([c8,c7,c5,r6,b0,a0,c0],0x1003aa03aa0003aa0003aa002003aa00000000),
([c8,d4,c5,c9,b0,a0,c0],0x1001cf01cf0001cf0001cf00001cf0003b001cf000),
([e6,c7,c5,c9,b0,a0,c0],0x10019a019a00019a00019a002c90019a0000019a000),
([d3,c7,c5,c9,b0,a0,c0],0x1001cb01cb0001cb0001cb004a001cb000001cb000),
([c8,c7,c6,c5,i9,a0,c0],0x1006e06e0003ad00000200200000000),
([c8,c7,c6,c5,j0,a0,c0],0x1001a901a900038a0000020038a00000000),
([c8,c7,c6,c5,h8,a0,c0],0x1002dd010000002dd000000000000),
([c8,c7,c6,c5,m0,a0,c0],0x1003be010003be00000200200000000),
([c7,c6,c5,b0,e3,a0,c0],0x100002fc02fc02fc00002fc00002fc0000042fc00),
([c8,c6,c5,b0,e4,a0,c0],0x100002fb02fb02fb0020202fb00002fb02000072fb020),
([c7,c6,c5,b0,a0,j2,c0],0x100004004000040000400000400),
([c8,c6,c5,b0,a0,j3,c0],0x1020020702070202020700007020000700),
([c8,c7,c6,c5,b0,n9,c0],0x1004c804c80004c80004c800004c8000004c8000),
([c8,c7,c6,c5,b0,o0,c0],0x10018bf018bf00018bf00018bf00200200000000),
([c8,c7,c5,b0,a0,e5,c0],0x100001d801d801d800001d800001d8000001d800),
([c8,c7,c6,b0,a0,d8,c0],0x1000018901890189000018900001890000018900),
([c8,c7,c6,c5,a0,d9,c0],0x1029d0029d0010001000010000010000),
([c7,c6,c5,b0,a0,c0,d5],0x1000019f019f019f000019f000019f0000019f00),
([d4,c6,c5,b0,a0,c0,d1],0x100001fa01fa01fa03b003b01fa00001fa000001fa00),
([c7,f6,c5,b0,a0,c0,d1],0x100000404000040000400000400),
([c7,c5,c9,b0,a0,c0,d1],0x1000002db02db00002db00002db0005a05a02db00),
([c8,c6,c5,b0,a0,c0,d6],0x100001a801a801a800001a800001a8000001a800),
([d3,c6,c5,b0,a0,c0,d2],0x100001c901c901c904a004a01c900001c9000001c900),
([c8,f7,c5,b0,a0,c0,d2],0x1002002070702020207000070202000700),
([c8,c5,c9,b0,a0,c0,d2],0x1002002a802a802a8020002a802020202a800202b02b02a8002b),
([c6,c5,b0,a0,c0,d1,d2],0x100000004ad04ad04ad04ad02b02b002b04ad000002f4ad02b),
([c8,c7,c9,b0,a0,c0,d0],0x100001be01be01be00001be02020201be000001be00),
([i5,c8,d4,c6,c5,b0,a0,c0],0x10302cb02cb0002cb0002cb00002cb0003b002cb0000002cb0000),
([d3,c8,d4,c6,c5,b0,a0,c0],0x10019801980001980001980000198000001980000001980000),
([p3,c8,d4,c6,c5,b0,a0,c0],0x10000005ef0005ef00005ef000005ef0000005ef0000),
([d3,i8,c7,c6,c5,b0,a0,c0],0x10302cd02cd0002cd0002cd004a002cd000002cd0000002cd0000),
([d3,d4,c7,c6,c5,b0,a0,c0],0x10019801980001980001980000198000001980000001980000),
([d3,p4,c7,c6,c5,b0,a0,c0],0x10000005ee0005ee00005ee000005ee0000005ee0000),
([c8,c7,v6,c6,c5,b0,a0,c0],0x1030404000400040000400020040000000000),
([c8,d4,A4,c6,c5,b0,a0,c0],0x10304e04e0004e0004e0000000004e0000000000),
([d3,c7,z9,c6,c5,b0,a0,c0],0x10305c05c0005c0005c0000000000000005c0000),
([c8,d4,f8,c6,c5,b0,a0,c0],0x10307070007000700000000070000000000),
([c8,c7,M8,c6,c5,b0,a0,c0],0x10000004000000040000040000000000),
([d3,c7,f8,c6,c5,b0,a0,c0],0x10304040004000400000000000000040000),
([c8,d4,c6,o5,c5,b0,a0,c0],0x1004e00004e0000000000004e0000000000),
([d3,c7,c6,r5,c5,b0,a0,c0],0x1005c00005c0000000000000000005c0000),
([c8,d4,c6,f9,c5,b0,a0,c0],0x1004b904b90004b90004b900004b9000004b900003b003b0000),
([d3,c7,c6,f9,c5,b0,a0,c0],0x1003ae03ae0003ae0003ae00003ae0004a003ae0000003ae0000),
([c8,d4,c6,u2,c5,b0,a0,c0],0x10000005be0005be00005be000005be0000003b0000),
([d3,c7,c6,u2,c5,b0,a0,c0],0x10000003fd0003fd00003fd000003fd0000003fd0000),
([c8,c7,c6,c5,t0,b0,a0,c0],0x1030189e0189e000000189e0000189e000000000000000),
([c8,c7,c6,c5,m5,b0,a0,c0],0x10039b039b00039b00039b000039b0000039b0000000000),
([c8,c7,c6,c5,z8,b0,a0,c0],0x103040400040004000040000040000000000),
([d3,c7,c6,c5,l5,b0,a0,c0],0x103028902890002890002890000289000002890000002890000),
([c8,c7,c6,c5,l5,b0,a0,c0],0x103028902890002890002890000289000002890000000000),
([c8,c7,c6,c5,M9,b0,a0,c0],0x100000040004000000000402000000000),
([c8,c7,c6,c5,v7,b0,a0,c0],0x1004ab04ab0004ab0004ab00004ab000004ab0000000000),
([c8,d4,c6,c5,g9,b0,a0,c0],0x10304e04e0000004e00004e000004e0000000000),
([d3,c7,c6,c5,g9,b0,a0,c0],0x103040400000040000400000400000040000),
([c8,c7,c6,c5,m6,b0,a0,c0],0x1002fd02fd0002fd0002fd00002fd0002002fd0000002fd0000),
([c8,c7,c6,c5,A3,b0,a0,c0],0x10307070007000700007000200200000070000),
([c8,d4,c6,c5,l6,b0,a0,c0],0x10301fd01fd0001fd0001fd00001fd000001fd0000001fd0000),
([c8,c7,c6,c5,l6,b0,a0,c0],0x10301fd01fd0001fd0001fd00001fd0002001fd0000001fd0000),
([c8,c7,c6,c5,N2,b0,a0,c0],0x100000070007000000000200000070000),
([c8,c7,c6,c5,v8,b0,a0,c0],0x1003ba03ba0003ba0003ba00003ba0002003ba0000003ba0000),
([c8,d4,c6,c5,h9,b0,a0,c0],0x10307070200200070000700000700000070000),
([d3,c7,c6,c5,h9,b0,a0,c0],0x10305c05c0000005c00005c000000000005c0000),
([c8,c7,c6,c5,n6,b0,a0,c0],0x10038b000000038b00000000038b00000038b0000),
([c8,c7,c6,c5,l7,b0,a0,c0],0x10000000004c900000000020000000000),
([c8,c7,c6,c5,o9,b0,a0,c0],0x10018b9000000018b900000000018b900000018b90000),
([g0,c8,c7,c5,c9,b0,a0,c0],0x10304a804a80004a80004a8002004a8000000000004a80000),
([f4,c8,c7,c5,c9,b0,a0,c0],0x1004aa04aa0004aa0004aa00004aa000000000004aa0000),
([e6,c8,c7,c5,c9,b0,a0,c0],0x10019a019a00019a00019a000019a0000000000019a0000),
([d3,c8,c7,c5,c9,b0,a0,c0],0x1001cb01cb0001cb0001cb00001cb000000000001cb0000),
([p3,c8,c7,c5,c9,b0,a0,c0],0x100018a900000018a9000018a90000000000018a900020),
([c8,f5,c7,c5,c9,b0,a0,c0],0x1003b803b80003b80003b8002003b8000003b80000003b80000),
([c8,e7,c7,c5,c9,b0,a0,c0],0x10019b019b00019b00019b0020019b02000019b00000019b0000),
([c8,d4,c7,c5,c9,b0,a0,c0],0x1001cf01cf0001cf0001cf002001cf000001cf0000001cf0000),
([c8,p4,c7,c5,c9,b0,a0,c0],0x10005fa0000005fa00005fa000005fa0000005fa0000),
([c8,c7,c6,f9,c9,b0,a0,c0],0x1003bc00000003bc000000020020000000000),
([c8,c7,c6,c5,u3,b0,a0,c0],0x1000000100010000000001020000010000),
([c8,c7,c6,c5,r6,b0,a0,c0],0x10000000003aa00000000020000000000),
([c8,c7,h7,c5,c9,b0,a0,c0],0x10018af000000018af00000000018af00000018af0000),
([c8,c7,c6,c5,j1,b0,a0,c0],0x1001cd01cd0001cd0001cd00001cd000001cd0000001cd0000),
([c8,e7,c6,c5,c9,b0,a0,c0],0x100000000019b00000000019b00000019b0000),
([c8,d4,c6,c5,c9,b0,a0,c0],0x1001cf00000001cf0000000001cf0000001cf0000),
([e6,c7,c6,c5,c9,b0,a0,c0],0x100000000019a00000000019a00000019a0000),
([c8,c7,p5,c5,c9,b0,a0,c0],0x10005fd0000005fd00005fd000005fd00020005fd0000),
([d3,c7,c6,c5,c9,b0,a0,c0],0x1001cb00000001cb0000000001cb0000001cb0000),
([c8,c7,c5,n6,c9,b0,a0,c0],0x10038b0000000000038b0000038b00000038b0000),
([c8,c7,c5,u3,c9,b0,a0,c0],0x10005fe0000005fe00005fe000005fe00200005fe0000),
([c8,d4,c6,c5,b0,e0,a0,c0],0x10000002bf00002bf00002bf000002bf0000002bf000),
([d3,c7,c6,c5,b0,e0,a0,c0],0x10000002be00002be00002be000002be0000002be000),
([c8,c7,c6,c5,b0,e3,a0,c0],0x1003004040400004000040000040000004000),
([c8,c7,c6,c5,b0,e4,a0,c0],0x1003900707070200207000070202002070202000070002),
([c8,c7,c6,c5,b0,w0,a0,c0],0x1000018bd006b01c00018bd0000001900018bd00000018bd000),
([c8,c7,c6,c5,b0,e9,a0,c0],0x1001b001fe01fe01fe01fe0001fe00001fe001e0001fe0000001fe000),
([c8,c7,c5,c9,b0,e0,a0,c0],0x10000049e049e0000000049e00002049e00000049e000),
([c8,c7,c6,c5,b0,a0,y7,c0],0x1000006b0000018000000000000000000),
([c8,c7,c6,c5,b0,a0,y8,c0],0x1000006b00000180000000001800000018000),
([c8,c7,c6,c5,b0,a0,v4,c0],0x1000006b00000180000000002000000000),
([c8,c7,c6,c5,b0,a0,N0,c0],0x100000400000400000002004000000000),
([c8,c7,c6,c5,b0,a0,N1,c0],0x1000006b00000180000000001800000018000),
([c8,d4,c6,c5,b0,a0,j7,c0],0x10000018f000004e0000000004e000000000),
([d3,c7,c6,c5,b0,a0,j7,c0],0x10000018a00000400000000040000004000),
([c7,c6,c5,b0,e0,a0,j2,c0],0x100000000100100000100000000000100),
([c8,c7,c6,c5,b0,a0,z0,c0],0x1000006b00000180000000001800000018000),
([c8,c7,c6,c5,b0,a0,v5,c0],0x1000006b00000180000000002000000000),
([c8,c7,c6,c5,b0,a0,N3,c0],0x10000070002007000000020020000007000),
([c8,c7,c6,c5,b0,a0,N4,c0],0x1000006b00000180000000001800000018000),
([c8,d4,c6,c5,b0,a0,j8,c0],0x10000018f00000700000000070000007000),
([d3,c7,c6,c5,b0,a0,j8,c0],0x10000018a000005c0000000000000005c000),
([c8,c6,c5,b0,e0,a0,j3,c0],0x100000000100100000100000000000100),
([c8,c7,c6,c5,b0,a0,z2,c0],0x1000006b00000180000000002000000000),
([c8,c7,c6,c5,b0,a0,v9,c0],0x10000010000010000000200101af00000101af001af),
([c8,c7,c6,c5,b0,a0,e5,c0],0x1000006b000001d800001d8000001d80000001d8000),
([f4,c8,c7,c5,b0,a0,e8,c0],0x100003ac03ac03ac01c0003ac00003ac000003ac0000003ac000),
([c8,f5,c7,c5,b0,a0,e8,c0],0x100003b903b903b901c0003b900003b9000003b90000003b9000),
([c8,c7,c6,c5,b0,a0,n9,c0],0x1000006b0180000180000000001800000018000),
([c8,c7,h7,c5,b0,a0,e8,c0],0x10000000000180000000001800000018000),
([c8,d4,c6,c5,b0,a0,e8,c0],0x10000018f00000180000000001800000018000),
([c8,n8,c6,c5,b0,a0,e8,c0],0x1000001a900000180000000001800000018000),
([d3,c7,c6,c5,b0,a0,e8,c0],0x10000018a00000180000000001800000018000),
([n7,c7,c6,c5,b0,a0,e8,c0],0x1000006e00000180000000001800000018000),
([c8,c7,c5,c9,b0,a0,e8,c0],0x10000019e0000000001acc000001acc0000001acc000),
([c8,c7,c5,b0,e0,a0,e5,c0],0x100000000001d8000001d8000001d80000001d800),
([c8,c7,c6,c5,b0,a0,N9,c0],0x1000001000001000000020010000001000),
([c8,c7,c6,c5,b0,a0,d8,c0],0x101c0001890189018901c0001890000189001e000189000000189000),
([c8,c7,c6,f9,b0,a0,f2,c0],0x10000000000180000000002000000000),
([c8,c7,c6,c5,b0,a0,o0,c0],0x1000006b0180000180000000002000000000),
([c8,d4,c6,c5,b0,a0,f2,c0],0x10000018f00000180000000001800000018000),
([c8,l9,c6,c5,b0,a0,f2,c0],0x1000001a900000180000000001800000018000),
([d3,c7,c6,c5,b0,a0,f2,c0],0x10000018a00000180000000001800000018000),
([l8,c7,c6,c5,b0,a0,f2,c0],0x1000006e00000180000000001800000018000),
([c8,c7,c5,c9,b0,a0,f2,c0],0x100001b8d019e0000000001b8d0020002000000000),
([c8,c7,c6,b0,e0,a0,d8,c0],0x10000000018900189000000000018900000018900),
([c8,c7,c6,c5,b0,a0,m8,c0],0x1000006b00000180000000001800000018000),
([c8,c7,c5,c9,b0,a0,m8,c0],0x10000019e0000000001ace000001ace0000001ace000),
([c8,c7,c6,c5,e0,a0,d9,c0],0x10000000010000000001000000100000),
([c8,c7,c6,c5,b0,a0,c0,i7],0x100006b058d058d006c059058d000058d002000000000000),
([c8,c7,c6,c5,b0,a0,c0,p6],0x10004d03ab03ab03ab005003ab00003ab000003ab0000003ab000),
([c8,c7,c6,c5,b0,a0,c0,j5],0x1006c002f902f902f900002f900002f900202002000000000),
([d3,c7,c6,c5,b0,a0,c0,d5],0x10030019f019f019f03050019f000019f0000019f00000019f000),
([c8,c7,c6,c5,b0,a0,c0,d5],0x10030019f019f019f03050019f000019f0000019f00000019f000),
([g0,c7,c6,c5,b0,a0,c0,d1],0x1000300404000040000400000000000000),
([f4,c7,c6,c5,b0,a0,c0,d1],0x10004d0040400004000040000040000004000),
([c8,d4,c6,c5,b0,a0,c0,d1],0x1000018f04e04e003b004e00004e03b00004e0000004e03b00),
([d3,c7,c6,c5,b0,a0,c0,d1],0x1000018a0406e00004000040000040000004000),
([p3,c7,c6,c5,b0,a0,c0,d1],0x10000000000400000000040000004000),
([f5,c7,c6,c5,b0,a0,c0,d1],0x10006d004ac04ac005004ac00004ac000004ac0000004ac000),
([d4,c7,c6,c5,b0,a0,c0,d1],0x1000001fa01fa005001fa00001fa000001fa0000001fa000),
([p4,c7,c6,c5,b0,a0,c0,d1],0x10000000000100000000010000001000),
([A2,c7,c6,c5,b0,a0,c0,d1],0x1000300404000040000400000000000000),
([c7,h7,c6,c5,b0,a0,c0,d1],0x1000004ae04ae005004ae00004ae000004ae0000004ae000),
([c7,p5,c6,c5,b0,a0,c0,d1],0x10000000000100000000010000001000),
([c7,f6,c6,c5,b0,a0,c0,d1],0x10004d0040400004000040000040000004000),
([c7,c6,r5,c5,b0,a0,c0,d1],0x10000003e00003e000000000000000000),
([c7,c6,c5,h9,b0,a0,c0,d1],0x10003003e03e00001b800003e000003e000000000),
([c7,c6,c5,c9,b0,a0,c0,d1],0x10000002db00001b800002db000002db0000005a2db000),
([c7,c6,c5,b0,e0,a0,c0,d1],0x100000001000100000100000000000100),
([c7,c6,c5,b0,e3,a0,c0,d1],0x1000003004040404000004000004000000400),
([c7,c6,c5,b0,a0,j8,c0,d1],0x10000000001b80000003e000003e05a0000000),
([c7,c6,c5,b0,a0,e8,c0,d1],0x100000001abe001b80000001abe000000000001abe00),
([c7,c6,c5,b0,a0,f2,c0,d1],0x10000000001b80000001abf000001abf0000005a1abf00),
([c8,c7,c6,c5,b0,a0,c0,p7],0x1001906d03af03af03af0190506d03af00003af0020003af0000003af000),
([c8,c7,c6,c5,b0,a0,c0,j6],0x1006c002fe02fe02fe00002fe00002fe00202002000000000),
([c8,d4,c6,c5,b0,a0,c0,d6],0x10039001a801a801a803905001a800001a8000001a80000001a8000),
([c8,c7,c6,c5,b0,a0,c0,d6],0x100239001a801a801a803905001a800001a80020001a80000001a8000),
([g0,c8,c6,c5,b0,a0,c0,d2],0x1000193900707002020700007020000000000000),
([f4,c8,c6,c5,b0,a0,c0,d2],0x10004d004a904a900504d04a900004a9000004a90000004a9000),
([d3,c8,c6,c5,b0,a0,c0,d2],0x1000001c901c9005001c900001c9000001c90000001c9000),
([p3,c8,c6,c5,b0,a0,c0,d2],0x10000000000100000000010000001000),
([A7,c8,c6,c5,b0,a0,c0,d2],0x10001939007070020207000070202000000000000),
([c8,f5,c6,c5,b0,a0,c0,d2],0x10006d00707002020700007020000702000007000),
([c8,d4,c6,c5,b0,a0,c0,d2],0x10020070701a9020200700007020000702000007000),
([d3,c7,c6,c5,b0,a0,c0,d2],0x1000018a01c901c9004a001c900001c904a00001c904a000001c9000),
([c8,p4,c6,c5,b0,a0,c0,d2],0x1000020000007000000000702000007000),
([c8,h7,c6,c5,b0,a0,c0,d2],0x1000004ba04ba005004ba00004ba000004ba0000004ba000),
([c8,p5,c6,c5,b0,a0,c0,d2],0x10000000000100000000010000001000),
([c8,f7,c6,c5,b0,a0,c0,d2],0x10006d00707002020700007020000702000007000),
([c8,c6,o5,c5,b0,a0,c0,d2],0x10000002f0002b02f000000000000000000),
([c8,c6,c5,g9,b0,a0,c0,d2],0x10004d002f02f00001ce002b02b02f000504d02f002b0000002b0),
([c8,c6,c5,c9,b0,a0,c0,d2],0x1002002a8002a8020001ce000202a80020002a8002b0002b02b2a8000),
([c8,c6,c5,b0,e0,a0,c0,d2],0x100000001000101e000010000000190000101e4d0),
([c8,c6,c5,b0,e4,a0,c0,d2],0x1000003900707070702020202070201900190702020000700),
([c8,c6,c5,b0,a0,j7,c0,d2],0x10000000001ce00002b002f000002f02b0000000),
([c8,c6,c5,b0,a0,e8,c0,d2],0x100000001ac9001ce001df002b001ac9000000000001ac904d0),
([c8,c6,c5,b0,a0,f2,c0,d2],0x10020000018ae001ce002000018ae02000018ae020200002b18ae02b04d),
([c8,c6,c5,b0,a0,c0,d1,d2],0x1000000001ce02f02f002b02b02b02f000002f02b000002f02b0),
([c7,c6,c5,b0,a0,c0,d1,d2],0x100000001b8003e02f0005a02b03e000003e05a000002f02b0),
([c8,c7,c6,c5,b0,a0,c0,N5],0x1001c04d05fc05fc05fc00005fc00005fc0002002000000000),
([c8,c7,c6,c5,b0,a0,c0,u5],0x100006b018ba00050018ba00000000018ba00000018ba000),
([c8,d4,c6,c5,b0,a0,c0,f3],0x1000018f018ac0001c0018ac00000000018ac00000018ac000),
([c8,c7,p5,c5,b0,a0,c0,f3],0x100000000001000010000010000001000),
([d3,c7,c6,c5,b0,a0,c0,f3],0x1000018a018a80001c0018a800000000018a800000018a8000),
([c8,c7,c5,c9,b0,a0,c0,f3],0x1000019e00000000001acd000001acd0000001acd000),
([c8,c7,c5,b0,a0,e8,c0,f3],0x10000000000000001ad8000001ad80000001ad800),
([c7,c6,c5,b0,a0,c0,d1,f3],0x100000001b8018aa0018aa0000018aa0000000000018aa00),
([c8,c6,c5,b0,a0,c0,d2,f3],0x10000019001ce018ad0018ad02b028f0028f018ad0000000000018ad050),
([c8,c7,c6,c5,b0,a0,c0,i0],0x1001b005ff05ff05ff00005ff0505005ff00202002000000000),
([c8,c7,c6,u2,b0,a0,c0,d0],0x100001000000100000020002000000000),
([c8,d4,c6,c5,b0,a0,c0,d0],0x1001c0028a028a028a000028a01c01c0028a001c050028a0003b03b0028a000),
([d3,c7,c6,c5,b0,a0,c0,d0],0x1001c0029802980298000029801c01c00298004a04a002980001c0500298000),
([c8,c7,c6,c9,b0,a0,c0,d0],0x1001c001be001be000000001be00200201be0000001be000),
([c8,c7,c5,c9,b0,a0,c0,d0],0x1001c01b01be01be01be00001be00001be002020201be0020000000),
([c8,c7,c6,c5,b0,a0,c0,u4],0x100006b0000004bc0000000004bc0000004bc000),
([c8,c7,c5,c9,b0,a0,c0,u4],0x1000019e00000000004bc000004bc0000004bc000),
([c8,c7,c6,c5,b0,e0,c0,d7],0x10000010100001000000000101a3d00000103d1a001a),
([c8,d4,c6,c5,b0,a0,c0,d7],0x1000018f01800000180000000001803000001803003),
([d3,c7,c6,c5,b0,a0,c0,d7],0x1000018a01800000180000000001803000001803003),
([c8,c7,c6,m9,b0,a0,c0,d7],0x100002a902a9000002a90000000002a901d000002a906003),
([c8,c7,p9,c5,b0,a0,c0,d7],0x10000183c901800000180000000001803000001803003),
([c8,k1,c6,c5,b0,a0,c0,d7],0x100001a93c801800000180000000001803000001803003),
([k0,c7,c6,c5,b0,a0,c0,d7],0x100006e3bf01800000180000000001803000001803003),
([c8,c7,c6,c5,b0,a0,c0,N7],0x100006b000000180000000001800000018000),
([c8,c7,c6,c5,b0,a0,c0,w1],0x100006b000000180000000001800000018000),
([c8,c7,c5,c9,b0,a0,c0,d7],0x1000019e018b800000001b0018b80001d0018b8001d00600618b800603),
([c8,c7,c6,b0,a0,f2,c0,d0],0x100000003bd00001c00003bd01c00003bd01c01c00003bd01c01c),
([c7,c6,c5,b0,a0,c0,d1,d0],0x100001b0004af004af04af000004af05000504af006c005a0505a14af005),
([c8,c6,c5,b0,a0,c0,d2,d0],0x1020001b02003bb03bb03bb03bb002002b03bb050200503bb0206c0202b0502b13bb02b05),
([c8,c7,c6,c5,b0,e8,c0,d7],0x1000001800000180000000001804c3d000001802a1a001a),
([c8,c7,c6,c5,b0,f2,c0,d7],0x1000001800000180000000001801d000001806003),
([c7,c6,c5,b0,a0,c0,d1,d7],0x100000001b805f805f800060005f8004d0005f806003000295f80306d),
([c8,c6,c5,b0,a0,c0,d2,d7],0x100000001ce05fb05fb00201d0005fb006d0005fb01d00390002d5fb03904d),
([g0,c8,c7,c6,c5,b0,e0,a0,c0],0x101a000005eb00005eb00005eb00190005eb00000000000005eb0000),
([f4,c8,c7,c6,c5,b0,e0,a0,c0],0x1000000189f0000189f000000000189f0000000000000189f0000),
([i5,c8,c7,c6,c5,b0,e0,a0,c0],0x103d000003f900003f900003f9001e0003f900000000000003f90000),
([d3,c8,c7,c6,c5,b0,e0,a0,c0],0x10000002be00002be00002be000002be00000000000002be0000),
([c8,f5,c7,c6,c5,b0,e0,a0,c0],0x100000018ab000018ab00000000018ab00000018ab00000000000),
([c8,i8,c7,c6,c5,b0,e0,a0,c0],0x101a000003a800003a800003a8001e00203a80000003a800000000000),
([c8,d4,c7,c6,c5,b0,e0,a0,c0],0x10000002bf00002bf00002bf0000202bf00000202bf00000000000),
([c8,c7,f8,c6,c5,b0,e0,a0,c0],0x101a000005f00005f00005f000000001e0005f00000000000),
([c8,c7,k4,c6,c5,b0,e0,a0,c0],0x10000001aca00001aca0000000001aca0000001e00000000000),
([c8,c7,h7,c6,c5,b0,e0,a0,c0],0x10000001acf00001acf0000000000000001acf00000000000),
([c8,c7,c6,f9,c5,b0,e0,a0,c0],0x100000018be000018be000018be0000018be00000201e00000000000),
([c8,c7,c6,c5,g9,b0,e0,a0,c0],0x101a000005f000000005f000005f0004d0005f00000000000),
([c8,c7,c6,c5,h9,b0,e0,a0,c0],0x103d000007c01e0001e00007c000007c0001e0001e00000000000),
([c8,c7,c6,c5,b0,e0,a0,j2,c0],0x100000000005f000005f000000000005f0000000000),
([c8,c7,c6,c5,b0,e0,a0,j3,c0],0x1000000001e007c000007c000000000001e0000000000),
([c8,c7,f8,c6,c5,b0,a0,e8,c0],0x101af01a0005e000005e00005e0000000000000000000000),
([c8,c7,c6,f9,c5,b0,a0,e8,c0],0x10000038c0000018000018000000000001df00000000000),
([c8,c7,c6,N6,c5,b0,a0,e8,c0],0x100000180000018000018000000000001df00000000000),
([c8,c7,c6,c5,g9,b0,a0,e8,c0],0x101af01a0005e0000000005e000005e0004d0005e00000000000),
([c8,c7,c6,c5,h9,b0,a0,e8,c0],0x101af03d0006f0000000006f000006f00000000000000000),
([g0,c8,c7,c6,c5,b0,a0,f2,c0],0x10030005e9001c0005e900005e90020005e90000000000590005e90000),
([f4,c8,c7,c6,c5,b0,a0,f2,c0],0x1000002d8001c0001abd0000004d0001abd00000000000001abd0000),
([d3,c8,c7,c6,c5,b0,a0,f2,c0],0x10000018a0000018000000000180000000000000180000),
([l8,c8,c7,c6,c5,b0,a0,f2,c0],0x1000006e0000018000000000180000000000000180000),
([c8,f5,c7,c6,c5,b0,a0,f2,c0],0x1000002dc001c0001ac800000020001ac80006d0001ac800000000000),
([c8,d4,c7,c6,c5,b0,a0,f2,c0],0x10000018f000001800000000020000001800000000000),
([c8,l9,c7,c6,c5,b0,a0,f2,c0],0x1000001a9000001800000000020000001800000000000),
([c8,c7,c6,c5,b0,e0,a0,d8,c0],0x10000000010010000010000000000010000000000),
([c8,c7,c6,c5,b0,e0,a0,c0,d1],0x1000000029d0005f000005f000000000005f0000000000),
([c8,c7,c6,c5,b0,a0,e8,c0,d1],0x100000002d9001b80000005e000000000005e0000000000),
([c8,c7,c6,c5,b0,e0,a0,c0,d2],0x100000007c0007c01e0001e07c01e00000000007c01e0000007c00019),
([c8,c7,c6,c5,b0,a0,e8,c0,d2],0x100000002d9001ce0000006f0000000000000000006f000),
([c8,c7,f8,c6,c5,b0,a0,c0,f3],0x1000040000001e800001e80000000000000000000000),
([c8,c7,c6,f9,c5,b0,a0,c0,f3],0x1000038c0000001b8e005001b8e00000000028f0028f00000000000),
([c8,c7,c6,N8,c5,b0,a0,c0,f3],0x100001ad90000001ad900001ad90000000000028f00000000000),
([c8,c7,c6,c5,g9,b0,a0,c0,f3],0x100006e00000000001e8000001e800005001e800000000000),
([c8,c7,c6,c5,h9,b0,a0,c0,f3],0x100001a900000000001fc000001fc00000000000000000),
([c8,c7,c6,c5,b0,a0,c0,d1,f3],0x100000001b802da00000001e8000000000001e80000000000),
([c8,c7,c6,c5,b0,a0,c0,d2,f3],0x10000190001ce02da00000001fc0000000000000000001fc000),
([g0,c8,c7,c6,c5,b0,a0,c0,d0],0x100005ea000001c05ea00005ea0002005ea00000000006c06c005ea0000),
([f4,c8,c7,c6,c5,b0,a0,c0,d0],0x100005ec000001c05ec0001c05ec0005005ec00000000001c05005ec0000),
([d3,c8,c7,c6,c5,b0,a0,c0,d0],0x10000298000000298000029800050029800000000006c05002980000),
([p3,c8,c7,c6,c5,b0,a0,c0,d0],0x100001000000100000000010000000000000100020),
([B2,c8,c7,c6,c5,b0,a0,c0,d0],0x10000688000001c068800006880006c00688000000000000068800020),
([c8,f5,c7,c6,c5,b0,a0,c0,d0],0x100004b8000001c04b80001c04b80002004b80001c05004b8000005004b80000),
([c8,d4,c7,c6,c5,b0,a0,c0,d0],0x1000028a00000028a000028a002020028a0006c050028a0000050028a0000),
([c8,p4,c7,c6,c5,b0,a0,c0,d0],0x100001000000100000000020000001000000010000),
([c8,B3,c7,c6,c5,b0,a0,c0,d0],0x100004cc000001c04cc00004cc00202004cc0000004cc000006c004cc0000),
([c8,c7,h7,c6,c5,b0,a0,c0,d0],0x100004bd0000004bd00004bd001c05004bd00005004bd000005004bd0000),
([c8,c7,p5,c6,c5,b0,a0,c0,d0],0x1000010000001000000000100000010002000010000),
([c8,c7,w2,c6,c5,b0,a0,c0,d0],0x1001c004cd000001c04cd01c01c004cd000004cd00005004cd000005004cd0000),
([c8,c7,c6,c5,c9,b0,a0,c0,d0],0x100001be0000000002801be00000000000200000000000),
([c8,c7,c6,c5,b0,e0,a0,c0,d0],0x100000001000100001c0100000001e00020100000001000),
([c8,c7,c6,c5,b0,e9,a0,c0,d0],0x10001b00001fe0001fe00001c01fe01c0001c01fe01c01e01b01c0201fe00001b01c001fe000),
([g0,c8,c7,c6,c5,b0,a0,c0,d7],0x10001a03890389038903003038902a002a03890304c03904c038904c002a0302a038902a002a4c02a002a02bd3890302a00),
([f4,c8,c7,c6,c5,b0,a0,c0,d7],0x100002d805ed000005ed002a000004d005ed00004d005ed02a004c004d002bd5ed02a004c0),
([i5,c8,c7,c6,c5,b0,a0,c0,d7],0x10003d02ae02ae02ae0600602ae02a002a02ae060301d0302ae0002a0602a02ae0602a02a02a02a02a02a2ae002a01d0),
([d3,c8,c7,c6,c5,b0,a0,c0,d7],0x1000018a018000001800000000018000000180300300001803002a1d0),
([k0,c8,c7,c6,c5,b0,a0,c0,d7],0x100006e018000001800000000018000000180300300001803002a1d0),
([c8,f5,c7,c6,c5,b0,a0,c0,d7],0x100002dc05f9000005f9002a000006d005f904c0006d005f902a00006d005f90002a02a),
([c8,i8,c7,c6,c5,b0,a0,c0,d7],0x10001a02ce02ce02ce0600602ce04c004c02ce0604c01d04c02ce0604c060606062ce006003060306000606),
([c8,d4,c7,c6,c5,b0,a0,c0,d7],0x1000018f0180000018000000000180300000180300000018000302a6),
([c8,k1,c7,c6,c5,b0,a0,c0,d7],0x100001a90180000018000000000180300000180300000018000302a6),
([c8,c7,f8,c6,c5,b0,a0,c0,d7],0x10001a0290290290600602903001a029060306030290602a0301d030290602a0030603060604c002a4c),
([c8,c7,k4,c6,c5,b0,a0,c0,d7],0x100004bb01acb000001acb00000004d002bd1acb00001d001d0004c0060060002a0),
([c8,c7,c6,f9,c5,b0,a0,c0,d7],0x1000038c0180000018000018000000000001d001d00000600600),
([c8,c7,c6,m9,c5,b0,a0,c0,d7],0x10000182a90180000018000018000000000001d01d01d000006060600),
([c8,c7,c6,c5,g9,b0,a0,c0,d7],0x10001a02902902903060302906006029003001a02902a060303903029064c0003060306006006),
([c8,c7,c6,c5,h9,b0,a0,c0,d7],0x10003d02d02d02d0301d0302d01d001d02d003003d02d02a01d0301d0301d006003030302d01d2a0006),
([c8,c7,c6,c5,b0,a0,e8,c0,d0],0x1001c0000018bb0028b00000018bb0000000000018bb001c0000018bb001c0),
([c8,c7,c6,c5,b0,a0,f2,c0,d0],0x1001c000003bd0028b0000003bd000003bd028020000202000000000),
([c8,c7,c6,c5,b0,a0,c0,f3,d0],0x1000001c0018bc028b000000018bc01c0000000001c018bc0000001c018bc000),
([c8,c7,c6,c5,b0,a0,c0,d0,u4],0x100001c00028b018c800000028018c8001c00000028f001c018c80000001c018c8000),
([c8,c7,c6,c5,b0,a0,c0,d1,d7],0x1000006001b80290290006060029002a600029060064c000290000000290604d03),
([c8,c7,c6,c5,b0,a0,c0,d2,d7],0x1000001d001ce02d02d00201d01d002d002a1d0002d01d000002d01d06d002a60002d00039),
([c8,c7,c6,c5,b0,a0,c0,d0,d7],0x1000001b0028b04ce04ce0000004ce002a0004ce01b004c1d01d004ce00002a606004ce000),
([c8,c7,c6,c5,b0,a0,c0,d0,w1],0x1000000028b06890000000689001c0006890286c001d0006890000000689000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b16_P b16_d 900 p.2 b16_d)
noncomputable def b16_D8 : List StD := ([
([c8,c5,i4,b0,a0,c0],0x1001ff01ff0001ff020201ff00299029901ff00),
([c7,c5,i3,b0,a0,c0],0x1001ee01ee0001ee0001ee003de03de01ee00),
([d3,B9,c6,c5,b0,a0,c0],0x10303fa03fa0003fa0003fa00003fa000003fa000),
([d3,k8,c6,c5,b0,a0,c0],0x10304040004000400004000004000),
([e6,e7,c6,c5,b0,a0,c0],0x100000049a000000049a0000049a000),
([d3,e7,c6,c5,b0,a0,c0],0x1002fa00002fa00000002fa000002fa000),
([C8,d4,c6,c5,b0,a0,c0],0x103048a048a00048a00048a000048a0000048a000),
([m7,d4,c6,c5,b0,a0,c0],0x10307070007000700007000007000),
([e6,d4,c6,c5,b0,a0,c0],0x1002ff00002ff00000002ff000002ff000),
([A5,d4,c6,c5,b0,a0,c0],0x1000000700000007000007000),
([c8,d4,c6,m9,b0,a0,c0],0x100000018000000018000003b000),
([n7,d4,c6,c5,b0,a0,c0],0x1000000180000000180000018000),
([l8,d4,c6,c5,b0,a0,c0],0x1000000180000000180000018000),
([k0,d4,c6,c5,b0,a0,c0],0x1000000180000000180000018000),
([d3,A0,c6,c5,b0,a0,c0],0x1000000400000004000004000),
([d3,n8,c6,c5,b0,a0,c0],0x1000000180000000180000018000),
([n7,n8,c6,c5,b0,a0,c0],0x1000000180000000180000018000),
([d3,l9,c6,c5,b0,a0,c0],0x1000000180000000180000018000),
([l8,l9,c6,c5,b0,a0,c0],0x1000000180000000180000018000),
([d3,c7,c6,m9,b0,a0,c0],0x10000001800000004a0000018000),
([d3,k1,c6,c5,b0,a0,c0],0x1000000180000000180000018000),
([c8,c7,p9,m9,b0,a0,c0],0x1000000180000000180000018000),
([c8,k1,c6,m9,b0,a0,c0],0x1000000180000000180000018000),
([k0,c7,c6,m9,b0,a0,c0],0x1000000180000000180000018000),
([k0,k1,c6,c5,b0,a0,c0],0x1000000180000000180000018000),
([c7,Q6,c6,c5,b0,a0,c0],0x103040400040004000040004a004000),
([c7,O9,c6,c5,b0,a0,c0],0x1030398039800039800039800003980004a004a000),
([c8,O3,c6,c5,b0,a0,c0],0x103070700070007000070003b003b000),
([c8,O4,c6,c5,b0,a0,c0],0x103038d038d00038d00038d000038d0003b003b000),
([g0,v6,c6,c5,b0,a0,c0],0x10304040004000400004000004000),
([c8,P4,c6,c5,b0,a0,c0],0x10000007000700007000007000),
([c8,P5,c6,c5,b0,a0,c0],0x10000007cb0007cb00007cb000007cb000),
([c7,R2,c6,c5,b0,a0,c0],0x10000004000400004000004000),
([c7,P0,c6,c5,b0,a0,c0],0x10000007bd0007bd00007bd000007bd000),
([c8,d4,q5,c5,b0,a0,c0],0x10019cd000019cd000000019cd0003b003b000),
([d3,c7,t8,c5,b0,a0,c0],0x1003db00003db000004a003db000003db000),
([c7,c6,c5,S9,b0,a0,c0],0x10000004000400004000004000),
([c7,c6,c5,P1,b0,a0,c0],0x10000004ed0004ed00004ed000004a000),
([c8,c6,c5,O6,b0,a0,c0],0x10302f02f0000002f00002f00000000),
([d4,c6,c5,B0,b0,a0,c0],0x10000000004e00004e000004e000),
([c8,c6,c5,T0,b0,a0,c0],0x10000007000700007000003b000),
([c8,c6,c5,R0,b0,a0,c0],0x10000004ff0004ff00004ff000003b000),
([d3,c6,c5,B1,b0,a0,c0],0x10000000005c00005c000005c000),
([c7,c6,c5,P6,b0,a0,c0],0x10303e03e0000003e00003e00000000),
([c8,S6,c5,l7,b0,a0,c0],0x10000000001b8a00001b8a0000029b000),
([c8,d4,c5,l7,b0,a0,c0],0x10019ff000000019ff000019ff0003b003b000),
([S5,c7,c5,l7,b0,a0,c0],0x10000000001aaf00001aaf000001aaf000),
([d3,c7,c5,l7,b0,a0,c0],0x1007ca00000007ca004a007ca000007ca000),
([c8,e7,f9,c9,b0,a0,c0],0x1001a9c00000001a9c00001a9c00029b0029b000),
([c8,d4,f9,c9,b0,a0,c0],0x10019fd000000019fd000019fd0003b003b000),
([e6,c7,f9,c9,b0,a0,c0],0x1007fb00000007fb002c9007fb000007fb000),
([d3,c7,f9,c9,b0,a0,c0],0x1007c800000007c8004a007c8000007c8000),
([c8,e7,c5,u3,b0,a0,c0],0x10005ce0005ce0005ce00005ce0200005ce000),
([c8,w4,c5,c9,b0,a0,c0],0x1007df00000007df00007df000007df000),
([e6,e7,c5,c9,b0,a0,c0],0x100000000049a000049a0000049a000),
([d3,e7,c5,c9,b0,a0,c0],0x1002fa00000002fa00002fa000002fa000),
([e6,c7,c5,u3,b0,a0,c0],0x10005cd0005cd0005cd00005cd000005cd000),
([c8,d4,c5,r6,b0,a0,c0],0x10000000006fc00006fc000003b000),
([d3,c7,c5,r6,b0,a0,c0],0x10000000004ee00004ee000004ee000),
([e6,d4,c5,c9,b0,a0,c0],0x1002ff00000002ff00002ff000002ff000),
([d3,d4,c5,c9,b0,a0,c0],0x1007bc00000007bc00007bc000007bc000),
([w3,c7,c5,c9,b0,a0,c0],0x1007bf00000007bf00007bf000007bf000),
([c8,n8,c5,c9,b0,a0,c0],0x10000000001a9a00001a9a000001a9a000),
([c8,l9,c5,c9,b0,a0,c0],0x1001a9d00000001a9d00001a9d0003b003b000),
([c8,S1,c5,c9,b0,a0,c0],0x10000000001a9f00001a9f000001a9f000),
([c8,c7,c5,u9,b0,a0,c0],0x100188a0000000188a0000188a00000188a000),
([n7,c7,c5,c9,b0,a0,c0],0x10000000001a9900001a99000001a99000),
([l8,c7,c5,c9,b0,a0,c0],0x1007fc00000007fc004a007fc000007fc000),
([c8,c7,c5,v1,b0,a0,c0],0x100189d0000000189d0000189d00000189d000),
([S0,c7,c5,c9,b0,a0,c0],0x10000000001a9e00001a9e000001a9e000),
([c8,D5,c5,c9,b0,a0,c0],0x10000000001aaa00001aaa000001aaa000),
([c8,k1,c5,c9,b0,a0,c0],0x10018890000000188900001889000001889000),
([D4,c7,c5,c9,b0,a0,c0],0x10000000001aa900001aa9000001aa9000),
([k0,c7,c5,c9,b0,a0,c0],0x10018880000000188800001888000001888000),
([c8,c6,c5,i4,b0,a0,c0],0x10001ff0001ff0001ff0000000001ff000),
([c7,c6,c5,i3,b0,a0,c0],0x10001ee0001ee0001ee0000000001ee000),
([c8,c7,t0,c9,b0,a0,c0],0x103019b8019b800019b801de001de00200200000000),
([c8,c7,v7,c9,b0,a0,c0],0x100019d900000019d9000019d900000000),
([c8,c7,v8,c9,b0,a0,c0],0x10007e80000007e800007e8000007e8000),
([c8,c7,j1,c9,b0,a0,c0],0x100039a00000039a000039a0000039a000),
([c8,c5,i4,c9,b0,a0,c0],0x10001ff0000001ff00001ff000001ff000),
([c7,c5,i3,c9,b0,a0,c0],0x10001ee0000001ee00001ee000001ee000),
([c8,d4,c6,c5,i9,a0,c0],0x103038e030002cb00000000003b002cb000),
([d3,c7,c6,c5,j0,a0,c0],0x10304de030002cd000004a002cd00000000),
([c8,c7,c5,c9,h8,a0,c0],0x10001ca5b000000000000000000),
([c8,c7,c5,i9,u6,a0,c0],0x101930191ba901906e06e001f801f801f803f807b80006e001f80003f801f80),
([c7,c6,c5,h8,q3,a0,c0],0x101000101001018ea001010001001000100),
([c8,c7,c5,j0,u7,a0,c0],0x101a01a1bab01a01a901a9001f801f801f8048907b800048901f801f80001f800),
([c8,c6,c5,h8,q4,a0,c0],0x101000101001068e001010001001000100),
([c8,d4,c6,c5,m0,a0,c0],0x10000005be0000000000003b000),
([d3,c7,c6,c5,m0,a0,c0],0x10000003fd00000004a00000000),
([c8,c7,c6,c5,j4,a0,c0],0x1000000100000001000001000),
([c8,c7,c5,c9,j4,a0,c0],0x10001ca5b000000000000000000),
([c8,c7,c6,h8,g7,a0,c0],0x1010101b01cd0100101c801c801cd0101db01db011db01c80101c801c801c8101c80),
([c8,c7,c5,m0,w6,a0,c0],0x10000010001f8003aa007b8007b80001f8001f800),
([d4,c6,c5,b0,e3,a0,c0],0x1000001cc01cc00001cc00001cc000001cc00),
([c7,f6,c5,b0,e3,a0,c0],0x106a030040404000040000400000400),
([c7,c6,c5,b0,e3,a0,c0],0x10000002af00002af00002af000002af00),
([d3,c6,c5,b0,e4,a0,c0],0x1000001ad01ad00001ad00001ad000001ad00),
([c8,f7,c5,b0,e4,a0,c0],0x10480483900707070202020701904801907020000700),
([c8,c6,c5,b0,e4,a0,c0],0x10000002bb00002bb00002bb0200002bb00),
([c8,c7,c9,b0,e9,a0,c0],0x102801b001bd01bd01bd0790001bd01e0001bd000001bd00),
([c7,c5,c9,b0,e3,a0,c0],0x1049030029e029e029e01f00029e000029e003dd00029e00),
([c8,c5,c9,b0,e4,a0,c0],0x102e039002cf02cf02cf02c0002cf0202002cf000002cf00),
([d4,c6,c5,b0,a0,j2,c0],0x100000000004e00004e03b00004e00),
([c8,c6,c5,b0,a0,P3,c0],0x100000000002f00002f02b000000),
([c7,c6,c5,b0,a0,P7,c0],0x100000000003e00003e05a000000),
([d3,c6,c5,b0,a0,j3,c0],0x100000000005c00005c04a00005c00),
([c6,c5,b0,a0,j2,j3,c0],0x10000000000000001000000),
([c8,c7,c5,c9,b0,n9,c0],0x10000000001a9b00001a9b000001a9b000),
([c8,d4,c6,c5,b0,o0,c0],0x100000018000000018000003b000),
([c8,T2,c6,c5,b0,o0,c0],0x100000018000000018000003b000),
([d3,c7,c6,c5,b0,o0,c0],0x10000001800000004a0000018000),
([T1,c7,c6,c5,b0,o0,c0],0x10000001800000004a0000018000),
([c8,c7,c6,c5,b0,u8,c0],0x1000000180000000180000018000),
([c8,c7,c5,c9,b0,u8,c0],0x10000000001aa800001aa8000001aa8000),
([c7,c6,c5,b0,a0,q0,c0],0x10000019ea0000019ea00000000019ea00),
([c8,c6,c5,b0,a0,q1,c0],0x1000001a890001af001a89000000019001a8901af0),
([c8,d4,c5,b0,a0,e5,c0],0x100000000002eb00002eb000002eb00),
([d3,c7,c5,b0,a0,e5,c0],0x100000000002e900002e9000002e900),
([c8,c7,c5,b0,a0,e5,c0],0x1000000000010000100000100),
([c8,c7,c5,b0,a0,s9,c0],0x1000000000029f000029f0000029f00),
([c8,e7,c5,b0,a0,e8,c0],0x100000000001a9800001a98000001a9800),
([e6,c7,c5,b0,a0,e8,c0],0x100000000001a8f00001a8f000001a8f00),
([c7,c5,b0,a0,j2,e5,c0],0x1000000000100000010000010),
([c8,c5,b0,a0,j3,e5,c0],0x1000000000100000010000010),
([c8,d4,c6,b0,a0,d8,c0],0x1000001ef000001ef00001ef000001ef00),
([d3,c7,c6,b0,a0,d8,c0],0x1000001dd000001dd00001dd000001dd00),
([c8,c7,c6,b0,a0,d8,c0],0x1000001000000000100000100),
([c7,c6,c5,b0,a0,P9,c0],0x1000007d9000007d900007d9000003dd7d900),
([c8,c6,c5,b0,a0,R4,c0],0x1000007ed000007ed00007ed0200007ed00),
([c8,c7,c9,b0,a0,d8,c0],0x1000002ef02ef000000002ef000002ef00),
([c7,c6,b0,a0,j2,d8,c0],0x1000000001010000000000010),
([c8,c6,b0,a0,j3,d8,c0],0x1000000001010000000000010),
([c8,c7,b0,a0,e5,d8,c0],0x1000000001000000010000010),
([c8,c7,c6,b0,a0,v0,c0],0x100000100000001c0010001c001001c),
([c8,c7,c5,b0,a0,S7,c0],0x1000000000010000100000100),
([c8,c7,c5,b0,a0,q2,c0],0x100000000001aab00001aab000001aab00),
([c8,e7,c5,b0,a0,m8,c0],0x1000000000049c000049c0000049c00),
([e6,c7,c5,b0,a0,m8,c0],0x1000000000049b000049b0000049b00),
([c8,c7,b0,a0,d8,q2,c0],0x10000000002ca02ca000002ca000002ca0),
([c8,d4,c6,c5,a0,d9,c0],0x1000001b0002c000019000000000),
([d3,c7,c6,c5,a0,d9,c0],0x1000001b0001f00001900000190000),
([c8,c7,c6,c5,a0,w5,c0],0x100000100000001001af0001001af001af),
([c8,c7,c6,c5,a0,S8,c0],0x1000001000000010000010000),
([c8,c7,c5,c9,a0,d9,c0],0x100049e000001b000038000000000),
([c7,c6,c5,a0,j2,d9,c0],0x1000100000100000000010000),
([c8,c6,c5,a0,j3,d9,c0],0x1000100000100000000010000),
([c8,c7,c5,a0,e5,d9,c0],0x1000000001000010000010000),
([c8,c7,c6,a0,d8,d9,c0],0x100018900000000010000010000),
([c7,c6,c5,a0,d9,k6,c0],0x10101001001010010010010001001000),
([c8,c6,c5,a0,d9,k7,c0],0x1010100101901010380103868e018c0190101903818c01019010190381a019),
([c8,c7,c5,a0,d9,w7,c0],0x10000001d8000101b000101901a1900010190191a019),
([c8,c7,c6,a0,d9,g6,c0],0x101018900101b018905801958010190101a1901019019010191a01019019019),
([f8,c6,c5,b0,a0,c0,i7],0x1000002f02f002b02b02f00002f02b000002b0),
([c7,c6,c5,b0,a0,c0,C7],0x10006d003e03e005a05a03e00003e05a000002b0),
([c7,c6,c5,b0,a0,c0,k2],0x1000028800288000028800000000028800),
([c7,c5,c9,b0,a0,c0,k2],0x1000028800288000000002880000028800),
([d4,c6,c5,b0,a0,c0,d5],0x100001b901b90030001b90490001b90030001b900),
([c7,r8,c5,b0,a0,c0,d5],0x100306a03fb03fb03fb030506a03fb00003fb000003fb00),
([c7,c6,c5,b0,a0,c0,d5],0x100005ac05ac0030005ac00005ac000005ac00),
([c7,c6,c5,b0,a0,c0,R1],0x100000000003e00003e05a000000),
([c7,c6,c5,b0,a0,c0,S2],0x100001aad0000001aad0000000001aad00),
([c7,c6,c5,b0,a0,c0,D6],0x10000188e000000188e0000188e00000188e00),
([e7,c6,c5,b0,a0,c0,d1],0x10000002b800002b80000000002b800),
([d4,f6,c5,b0,a0,c0,d1],0x10006a004e04e003b004e00004e03b00004e00),
([n8,c6,c5,b0,a0,c0,d1],0x100000000001afa0000000001afa00),
([l9,c6,c5,b0,a0,c0,d1],0x1000000000019ec000019ec03b000019ec00),
([c7,f7,c5,b0,a0,c0,d1],0x100048003e03e005a05a03e00003e05a000000),
([c7,p9,c5,b0,a0,c0,d1],0x1000000000019ee000019ee0000019ee00),
([k1,c6,c5,b0,a0,c0,d1],0x1000000000019ed000019ed0000019ed00),
([A1,c6,c5,b0,a0,c0,d1],0x100000000002f00000000000),
([c6,A9,c5,b0,a0,c0,d1],0x100000000003e00000000000),
([c7,c5,c9,b0,a0,c0,d5],0x10030491f01bb01bb01bb04904904901bb030504901bb003f03f03f01bb00),
([c7,c6,j1,b0,a0,c0,d1],0x100000000001000000000100),
([e7,c5,c9,b0,a0,c0,d1],0x100002b8002b8029b00000029b02b8000002b800),
([d4,c5,c9,b0,a0,c0,d1],0x10004901fb01fb01fb03b0001fb003b03b01fb0005001fb00),
([c7,c6,c5,h8,a0,c0,d1],0x100000000001000000000100),
([c6,c5,b0,e4,a0,c0,d1],0x100000007ce0007ce000007ce000002c7ce0),
([c6,c5,b0,a0,j3,c0,d1],0x10000000000000003e000000),
([c7,c6,c5,b0,n9,c0,d1],0x100000000001000000000100),
([c7,c5,b0,a0,e5,c0,d1],0x1000000010000000010000010),
([c7,c6,b0,a0,d8,c0,d1],0x1000000010010000000000010),
([c7,c6,c5,a0,d9,c0,d1],0x1001000000010000000001000),
([c8,c6,c5,b0,a0,c0,B8],0x10004d002f02f002b02b02f00002f02b000002b0),
([c8,c6,c5,b0,a0,c0,k3],0x10019001d9001d9019002e01d90000000001d900),
([c8,c5,c9,b0,a0,c0,k3],0x1002ed001d9001d90200005002e01d900699002e01d900),
([d3,c6,c5,b0,a0,c0,d6],0x100001990199003900019902e000199003900019900),
([c8,s0,c5,b0,a0,c0,d6],0x10039048048e048e048e03905048048e000048e0000048e00),
([c8,c6,c5,b0,a0,c0,d6],0x100005cc05cc00390005cc00005cc000005cc00),
([c8,c6,c5,b0,a0,c0,P2],0x100000000002f00002f02b000000),
([c8,c6,c5,b0,a0,c0,S3],0x100001aae000590001aae0000000001aae00),
([c8,c6,c5,b0,a0,c0,D7],0x10000188f00059000188f0000188f00000188f00),
([e6,c6,c5,b0,a0,c0,d2],0x10000002bc0002c902bc0000000002bc00),
([d3,f7,c5,b0,a0,c0,d2],0x100048005c05c004a04a05c00005c04a00005c00),
([n7,c6,c5,b0,a0,c0,d2],0x100000000001afc0000000001afc00),
([l8,c6,c5,b0,a0,c0,d2],0x100000000001a8a00001a8a04a00001a8a00),
([c8,f6,c5,b0,a0,c0,d2],0x10006a002f02f002b02b02f00002f02b000000),
([c8,p9,c5,b0,a0,c0,d2],0x100000000001a8c00001a8c000001a8c00),
([k0,c6,c5,b0,a0,c0,d2],0x100000000001a8b00001a8b000001a8b00),
([A6,c6,c5,b0,a0,c0,d2],0x100000000002f00000000000),
([c6,A8,c5,b0,a0,c0,d2],0x100000000002f00000000000),
([c8,c5,c9,b0,a0,c0,d6],0x10039202e2c018b018b018b02e02e02e018b0390502e018b003c03c03c018b00),
([c8,c6,j1,b0,a0,c0,d2],0x100000000001000000000100),
([e6,c5,c9,b0,a0,c0,d2],0x1002c9002bc002bc02c90000002c902bc00002e02bc00),
([d3,c5,c9,b0,a0,c0,d2],0x1004a02e1f01f901f901f904a02e02e01f9004a04a01f90005001f900),
([c8,c6,c5,h8,a0,c0,d2],0x100000000001000000000100),
([c6,c5,b0,e3,a0,c0,d2],0x10000590007cd0007cd02b0005907cd0190001902f1f7cd02b1f),
([c6,c5,b0,a0,j2,c0,d2],0x10000000000000002f000000),
([c8,c6,c5,b0,n9,c0,d2],0x100000000001000000000100),
([c8,c5,b0,a0,e5,c0,d2],0x10000000100006900001019000010694d),
([c8,c6,b0,a0,d8,c0,d2],0x1002ed00000100100000001900194d0010),
([c8,c6,c5,a0,d9,c0,d2],0x1001000003800100000001900100384d0),
([c6,c5,b0,a0,c0,d1,d6],0x1050000001e901e901e900503c0001e902c00001e902c),
([c6,c5,b0,a0,c0,d5,d2],0x1050000001ba01ba01ba003f050001ba001f0001ba01f),
([f6,c5,b0,a0,c0,d1,d2],0x10000006a0002f02f002b02b02b02f000506a02f02b),
([f7,c5,b0,a0,c0,d1,d2],0x1000000480003e03e05a005a05a03e000504803e05a),
([c5,c9,b0,a0,c0,d1,d2],0x101de0005a02b007cc07cc007cc05a02b00002b02b002b02b7cc0),
([c8,c7,c6,c5,d9,c0,d7],0x1000100010000000101a3d0000103d1a001a),
([c8,c7,j1,b0,a0,c0,f3],0x1000000000010000100000100),
([c8,c7,c5,h8,a0,c0,f3],0x1000000000010000100000100),
([c8,c7,c5,b0,n9,c0,f3],0x1000000000010000100000100),
([c8,c7,c9,b0,a0,c0,i0],0x1001b0287903a903a903a902802802803a902020203a90000000),
([c8,e7,c9,b0,a0,c0,d0],0x1001c001eb001eb000001c002801eb0029b0029b01eb00),
([c8,d4,c9,b0,a0,c0,d0],0x1001c0282c01ae01ae01ae02802802801ae01c05001ae003b03b03b01ae00),
([e6,c7,c9,b0,a0,c0,d0],0x1001c001ea001ea000002c9002c901ea001c002801ea00),
([c8,c7,r6,b0,a0,c0,d0],0x1000010000000200020000000),
([d3,c7,c9,b0,a0,c0,d0],0x1001c0281f01bc01bc01bc02802802801bc04a04a04a01bc001c05001bc00),
([c7,c6,c5,b0,a0,d5,d0],0x10501c0301ac01ac01ac003001ac01c03001ac003f03f001ac00),
([c8,c6,c5,b0,a0,d6,d0],0x10501c03901aa01aa01aa0039001aa01c039001aa003c03c001aa00),
([c8,c7,c6,m0,a0,c0,d0],0x1000010000000200020000000),
([c7,c6,c5,b0,e3,c0,d7],0x1000005ab05ab000305ab0001a05ab064900030295ab0301a),
([c8,c6,c5,b0,e4,c0,d7],0x1000005cb05cb000305cb0001a05cb01d2e000302d5cb0301a),
([c8,c7,c6,b0,o0,c0,d0],0x1000010000000200020000000),
([c7,c9,b0,a0,c0,d1,d0],0x100001b00019e800019e80000006c000505a19e80),
([c8,c9,b0,a0,c0,d2,d0],0x1020001b02007e907e9007e900200006c0200502b7e90),
([c8,c7,c5,b0,e5,c0,d7],0x10000010000010000101a3d0000103d1a01a),
([c8,c7,c6,b0,d8,c0,d7],0x10000010100000001a3d0100003d1a01001a),
([c8,c7,c6,c5,h8,g7,a0,c0],0x100101af01cd010010198c0001001b01cd001000100010001000),
([c8,k8,c6,c5,b0,e0,a0,c0],0x101a000005f00005f00005f004d0005f000000000),
([m7,c7,c6,c5,b0,e0,a0,c0],0x103d000007c00007c00007c001e0001e0006d0007c000),
([c8,c7,f6,c5,b0,e0,a0,c0],0x10000005f00005f00005f000005f000000000),
([c8,c7,f7,c5,b0,e0,a0,c0],0x10000007c0001e07c0001ab07c01e0029a001e029a0001ab007c0001ab),
([c7,p8,c6,c5,b0,e0,a0,c0],0x101a000005f00005f00005f000000001e0005f000),
([c8,n0,c6,c5,b0,e0,a0,c0],0x103d000007c00007c00007c001e0001e000000000),
([g0,f8,c6,c5,b0,e0,a0,c0],0x101a000005f00005f00005f000000000005f000),
([c8,c7,c6,c5,b0,B4,a0,c0],0x1030000019ba000019ba000019ba00000000000000),
([c8,c7,c6,c5,b0,O1,a0,c0],0x101a000007ae00007ae01ab0007ae00190007ae000000000),
([c8,c7,c6,c5,b0,B7,a0,c0],0x103d0000019cf000019cf000019cf001e0001e000000000),
([g0,c7,c6,c5,b0,e3,a0,c0],0x103000004000040000400000000000000),
([f4,c7,c6,c5,b0,e3,a0,c0],0x101a0000040000400004001900040000004000),
([c8,d4,c6,c5,b0,e3,a0,c0],0x1000004e04e00004e00004e000004e000000000),
([d3,c7,c6,c5,b0,e3,a0,c0],0x1000000400004000040000040000004000),
([f5,c7,c6,c5,b0,e3,a0,c0],0x101a0000059e000059e000059e001900059e0001900059e000),
([C3,c7,c6,c5,b0,e3,a0,c0],0x103000005ad00005ad00005ad00590005ad0000005ad000),
([d4,c7,c6,c5,b0,e3,a0,c0],0x1000001cc01cc00001cc00001cc000001cc0000001cc000),
([A2,c7,c6,c5,b0,e3,a0,c0],0x103000004000040000400000000000000),
([c7,Q0,c6,c5,b0,e3,a0,c0],0x101a000005ae00005ae00005ae004d0005ae000190005ae000),
([c7,h7,c6,c5,b0,e3,a0,c0],0x10000005a800005a800005a8000005a80000005a8000),
([c7,f6,c6,c5,b0,e3,a0,c0],0x101a00000400004000040000040004d0004000),
([c8,c7,c6,c5,b0,Q4,a0,c0],0x101a000007dd00007dd01ab0007dd00190007dd000000000),
([c8,c7,c6,c5,b0,C6,a0,c0],0x101a0000019fb000019fb000019fb001e0001e000000000),
([g0,c8,c6,c5,b0,e4,a0,c0],0x103000007000070000700000000000000),
([f4,c8,c6,c5,b0,e4,a0,c0],0x101a000007af00007af00007af000000000007af000),
([D2,c8,c6,c5,b0,e4,a0,c0],0x103000007ee00007ee00007ee000000000007ee000),
([d3,c8,c6,c5,b0,e4,a0,c0],0x1000001ad01ad00001ad00001ad000000000001ad000),
([A7,c8,c6,c5,b0,e4,a0,c0],0x103000007000070000700000000000000),
([c8,f5,c6,c5,b0,e4,a0,c0],0x101a000007000070000700190007000000000),
([c8,d4,c6,c5,b0,e4,a0,c0],0x100000070000700007000007000000000),
([d3,c7,c6,c5,b0,e4,a0,c0],0x1000001ad01ad00001ad00001ad000000000001ad000),
([c8,R5,c6,c5,b0,e4,a0,c0],0x101a000007ef00007ef00007ef006d0007ef000000000),
([c8,h7,c6,c5,b0,e4,a0,c0],0x10000001afb00001afb00002e000002e000000000),
([c8,f7,c6,c5,b0,e4,a0,c0],0x103d000007000070190480190702019000702006d0007000),
([c8,c7,c6,c5,b0,R8,a0,c0],0x101a000001a8e00001a8e00001a8e001e0001e000000000),
([c8,d4,c6,c5,b0,e9,a0,c0],0x1000005bf05bf00005bf00005bf000005bf000000000),
([d3,c7,c6,c5,b0,e9,a0,c0],0x1000003fe03fe00003fe00003fe000003fe0000003fe000),
([c8,c7,c6,c5,b0,e9,a0,c0],0x10000001ab800001ab800001ab8000001e000000000),
([c8,c6,o5,c5,b0,e4,a0,c0],0x102e000007b00007b0000000002e000000000),
([c7,c6,r5,c5,b0,e3,a0,c0],0x10490000018d000018d00000000049000000000),
([c8,c6,c5,g9,b0,e4,a0,c0],0x103000007b000000007b000007b000000000),
([c7,c6,c5,h9,b0,e3,a0,c0],0x1030000018d0000000018d0000018d000000000),
([c8,c7,c6,c9,b0,e9,a0,c0],0x1028000001bd00001bd0790001bd00790001bd000000000),
([c8,c7,f9,c9,b0,e0,a0,c0],0x10000001b8900000790001b89001e00201e000000000),
([c8,d4,c5,c9,b0,e0,a0,c0],0x100000019fe000002c00019fe002c002019fe000003b0000),
([d3,c7,c5,c9,b0,e0,a0,c0],0x10000007c9000001f0007c9001f004a07c90001f0007c9000),
([c7,c6,c5,c9,b0,e3,a0,c0],0x10490000029e000029e01f00029e001f00029e0001f00029e000),
([c8,c6,c5,c9,b0,e4,a0,c0],0x102e000002cf00002cf02c0002cf002c0002e000000000),
([c8,c7,c5,c9,b0,e9,a0,c0],0x101b000001bd00001bd01bd0001bd001e0001bd000000000),
([c8,c7,c6,c5,i9,e0,a0,c0],0x103d000001900003f9000019001e0001e000000000),
([c8,c7,c6,c5,j0,e0,a0,c0],0x101a000001a00003a800001a001e00203a8000000000),
([c8,c7,c6,c5,b0,a0,O2,c0],0x10000019ca0000019ca00000000019ca000000000),
([c8,c7,c6,c5,b0,a0,O5,c0],0x1003d00019d80000019d8000019d8001e0001e000000000),
([c8,c6,c5,b0,e4,a0,D3,c0],0x1003000000007b000007b000007b00000000),
([c8,c7,c6,c5,b0,a0,Q5,c0],0x10000019f80000019f800000000019f8000000000),
([c8,c7,c6,c5,b0,a0,Q7,c0],0x1001a00019fc0000019fc000019fc001e0001e000000000),
([c7,c6,c5,b0,e3,a0,C4,c0],0x10030000000018d0000018d0000018d00000000),
([c8,c7,c6,c5,b0,a0,R9,c0],0x1000001afe000001afe0000000001e000000000),
([f4,c8,c7,c5,b0,a0,v9,c0],0x10000019d0001c0019d00029a019d00001ab019d01ab029a0001ab019d01af01ab0),
([c8,f5,c7,c5,b0,a0,v9,c0],0x10000018e0001c0018e00029a018e029a001ab01ab018e01af00001ab018e001ab01ab),
([c8,c7,c6,c5,b0,a0,q0,c0],0x1000005e000005e0000000005e000000000),
([c8,c7,c6,c5,b0,a0,q1,c0],0x1000006f0001df006f00000000029a029a000006f000),
([g0,c8,c7,c5,b0,a0,e5,c0],0x1001a0007aa000007aa0190007aa000000000007aa000),
([f4,c8,c7,c5,b0,a0,e5,c0],0x1000000000019cb000019cb0000000000019cb000),
([i5,c8,c7,c5,b0,a0,e5,c0],0x1003d0004da000004da0690004da000000000004da000),
([d3,c8,c7,c5,b0,a0,e5,c0],0x100000000002e900002e9000000000002e9000),
([T4,c8,c7,c5,b0,a0,e5,c0],0x100000000001aba00001aba000000000001aba000),
([c8,f5,c7,c5,b0,a0,e5,c0],0x1000000000019f9000019f90000019f9000000000),
([c8,i8,c7,c5,b0,a0,e5,c0],0x1001a0003e9000003e90690003e9000003e9000000000),
([c8,d4,c7,c5,b0,a0,e5,c0],0x100000000002eb00002eb000002eb000000000),
([c8,T5,c7,c5,b0,a0,e5,c0],0x100000000001abb00001abb000001abb000000000),
([c8,c7,f8,c5,b0,a0,e5,c0],0x1001a00019c0000019c0000006900019c000000000),
([c8,c7,k4,c5,b0,a0,e5,c0],0x100000000001aff00001aff0000069000000000),
([c8,c7,f9,c5,b0,a0,e5,c0],0x100000000001b8b00001b8b0000069000000000),
([c8,c7,T6,c5,b0,a0,e5,c0],0x100000000001b8c00001b8c0000069000000000),
([c8,c7,c5,g9,b0,a0,e5,c0],0x1001a00019c00000000019c004d00019c000000000),
([c8,c7,c6,c5,b0,a0,S4,c0],0x100000188d00000188d000000000188d001c0000188d001c0),
([c8,c7,c5,h9,b0,a0,e5,c0],0x1003d0001dc00690006900001dc006900069000000000),
([c8,c7,c5,m5,b0,a0,e8,c0],0x101af00007ac000007ac01c0007ac0019bc0007ac000000000),
([c8,c7,c5,m6,b0,a0,e8,c0],0x101af000019ef001900019ef01c00019ef001df0001df000000000),
([c7,c6,c5,b0,e3,a0,Q1,c0],0x10049004900005af005af000005af000005af001f00005af00),
([c8,c6,c5,b0,e4,a0,R6,c0],0x1002e002e00001a8d001a8d000001a8d000002e00000000),
([c8,c7,c5,b0,e9,a0,s9,c0],0x1001b001b000029f0029f0000029f01b000029f00000000),
([c8,c7,c5,b0,a0,j2,e5,c0],0x100000000000000019c0000019c00000000),
([c8,c7,c5,b0,a0,j3,e5,c0],0x1000000000690000001dc000006900000000),
([g0,c8,c7,c6,b0,a0,d8,c0],0x1001a0007ab000007ab0190007ab000000000007ab000),
([f4,c8,c7,c6,b0,a0,d8,c0],0x10000019cc00000000019cc0000000000019cc000),
([i5,c8,c7,c6,b0,a0,d8,c0],0x1003d0004db000004db01e0004db000000000004db000),
([d3,c8,c7,c6,b0,a0,d8,c0],0x1000001dd000001dd00001dd000000000001dd000),
([T7,c8,c7,c6,b0,a0,d8,c0],0x1003d00058c0000058c01900058c0000000000058c000),
([c8,f5,c7,c6,b0,a0,d8,c0],0x10000019fa00000000019fa0000019fa000000000),
([c8,i8,c7,c6,b0,a0,d8,c0],0x1001a0003ea000003ea01e0003ea000003ea000000000),
([c8,d4,c7,c6,b0,a0,d8,c0],0x1000001ef000001ef00001ef000001ef000000000),
([c8,T9,c7,c6,b0,a0,d8,c0],0x1001a0003ef000003ef02ed0003ef000003ef000000000),
([c8,c7,f8,c6,b0,a0,d8,c0],0x1001a0006800000680000001e0001e000000000),
([c8,c7,k4,c6,b0,a0,d8,c0],0x1000001b880000000001b88000001e000000000),
([c8,c7,h7,c6,b0,a0,d8,c0],0x1000001aac0000000001aac000001aac000000000),
([c8,c7,U1,c6,b0,a0,d8,c0],0x1000001abc0000000001abc000001abc000000000),
([c8,c7,c6,f9,b0,a0,d8,c0],0x1000001ab9000001ab900001ab9000001e000000000),
([c8,d4,c6,c5,b0,a0,d8,c0],0x1000001ef000001ef00001ef000001ef000000000),
([d3,c7,c6,c5,b0,a0,d8,c0],0x1000001dd000001dd00001dd000001dd0000001dd000),
([c8,c7,c6,c5,b0,a0,d8,c0],0x10000010000010000000001e000000000),
([c8,c7,c6,g9,b0,a0,d8,c0],0x1001a0006800000000068004d00068000000000),
([c8,c7,c6,h9,b0,a0,d8,c0],0x1003d0007e001e0001e00007e001e0001e000000000),
([c8,c7,c5,c9,b0,a0,d8,c0],0x1000002ef0000000002ef000001e000000000),
([c8,c7,c6,b0,e9,a0,d8,c0],0x100000000189c00189c00000189c00000189c00000000),
([c7,c6,c5,b0,e3,a0,Q2,c0],0x100300300005b8005b801c00005b8000005b8005900005b800),
([c8,c6,c5,b0,e4,a0,R7,c0],0x105903003900007f8007f801c00007f8000007f800000000),
([c8,c7,c6,b0,a0,j2,d8,c0],0x100000000680000000000006800000000),
([c7,c6,c5,b0,a0,j2,d8,c0],0x10000000010000000100000000000100),
([c8,c7,c6,b0,a0,j3,d8,c0],0x1000000007e01e000000000001e00000000),
([c8,c6,c5,b0,a0,j3,d8,c0],0x100000000101e00000010000000000000),
([c8,c7,c5,b0,a0,e5,d8,c0],0x10000000010000000100000100000000),
([c8,c7,c6,b0,a0,d8,T8,c0],0x100001a00000680000006804d00006800000000),
([c8,c7,c6,b0,a0,d8,U0,c0],0x101e0003d00001e07e0000007e01e00001e00000000),
([c8,c7,c6,c5,b0,a0,v0,c0],0x1000001000001000000000101c01c0000101c01c0),
([f4,c8,c7,c5,b0,a0,m8,c0],0x100000000002f800002f8000000000002f8000),
([e6,c8,c7,c5,b0,a0,m8,c0],0x1000000000049b000049b0000000000049b000),
([c8,f5,c7,c5,b0,a0,m8,c0],0x1000000000039f00001df0000039f000000000),
([c8,e7,c7,c5,b0,a0,m8,c0],0x1000000000049c000049c0000049c000000000),
([c8,c7,c5,b0,a0,d8,q2,c0],0x10000000002ca0000002ca000002ca00000000),
([g0,c8,c7,c6,c5,a0,d9,c0],0x1001a000190001900019019000000000001900000),
([f4,c8,c7,c6,c5,a0,d9,c0],0x10000019000000019000000000001900000),
([i5,c8,c7,c6,c5,a0,d9,c0],0x1003d000190001900038038000000000001900000),
([d3,c8,c7,c6,c5,a0,d9,c0],0x1000001900019000019000000000001900000),
([c8,f5,c7,c6,c5,a0,d9,c0],0x10000019000000019000001900000000000),
([c8,i8,c7,c6,c5,a0,d9,c0],0x1001a0001a0001a00038038000001a00000000000),
([c8,d4,c7,c6,c5,a0,d9,c0],0x1000001900019000019000001900000000000),
([c8,c7,f8,c6,c5,a0,d9,c0],0x1001a0001900019000000007c07c00000000000),
([c8,c7,k4,c6,c5,a0,d9,c0],0x10000019000000019000003800000000000),
([c8,c7,h7,c6,c5,a0,d9,c0],0x1000001900000001ca000001900000000000),
([c8,c7,c6,f9,c5,a0,d9,c0],0x1000001b0001b00001b000003800000000000),
([c8,c7,c6,c5,g9,a0,d9,c0],0x1001a0000001a00001a00004d01a00000000000),
([c8,c7,c6,c5,h9,a0,d9,c0],0x1003d00380380001900001900003803800000000000),
([c8,c7,c6,c5,a0,j2,d9,c0],0x1000000001000000000100000000000),
([c8,c7,c6,c5,a0,j3,d9,c0],0x1000380000010000000003800000000000),
([c8,c7,c6,c5,a0,d8,d9,c0],0x100018900000189000000000100000000000),
([c8,c7,c6,c5,i9,a0,B6,c0],0x10190300006e0029c006e001baa006e029c019ce030306e00029c06e06e029c029c06e06e),
([c8,c7,c6,c5,a0,d9,k6,c0],0x1000010000010000100010010000000000),
([c8,c7,c6,c5,j0,a0,C5,c0],0x101a0300001a90029c001a9001bac001a9029c019ce01a901a9019ce029c01a9029c0303029c00029c),
([c8,c7,c6,c5,a0,d9,k7,c0],0x10380001019000380381000010038010010190380190100101900019),
([c8,c7,c6,c5,a0,d9,g6,c0],0x101018900101c01890100101b001b01001b01038038101b01a1900100101b0191a00),
([c8,c7,c5,c9,b0,a0,c0,i7],0x1000019b900000019b901de06c0019b9001de01de001de0001de01de001de0002b),
([c8,c7,c5,c9,b0,a0,c0,p6],0x1000019e00000000001aef000001aef000000000),
([c8,c7,c5,b0,a0,e8,c0,p6],0x10000000000000001af8000001af800000000),
([c8,d4,c6,c5,b0,a0,c0,j5],0x1000307ba0000007ba00007ba006c05007ba0003b03b003b000),
([e6,c7,c5,c9,b0,a0,c0,k2],0x1000019a000000000028800000288000000288000),
([c8,c7,c5,c9,b0,a0,c0,k2],0x1000019e000000000028800000288000000000),
([d3,d4,c6,c5,b0,a0,c0,d5],0x1000019801b9000001b900001b9000001b90000001b9000),
([c8,d4,c6,c5,b0,a0,c0,d5],0x1000018f01b9000001b900001b9000001b90000001b9000),
([i8,c7,c6,c5,b0,a0,c0,d5],0x10000038f0000038f000038f0003f0038f0003050038f000),
([d4,c7,c6,c5,b0,a0,c0,d5],0x1000001b9000001b900001b90030001b900030001b9000),
([C0,c7,c6,c5,b0,a0,c0,d5],0x1000005980000059800005980030500598000000598000),
([c7,z9,c6,c5,b0,a0,c0,d5],0x10000018800000188000018800000000000000),
([c7,f8,c6,c5,b0,a0,c0,d5],0x10000029000002900002900000000000000),
([c7,c6,r5,c5,b0,a0,c0,d5],0x10000018800000188000000000188000000000),
([c7,c6,f9,c5,b0,a0,c0,d5],0x1000007bb000007bb030007bb000007bb0000003f000),
([c7,c6,C2,c5,b0,a0,c0,d5],0x1000004dd0005004dd00004dd000004dd00003f003f000),
([d3,d4,c6,c5,b0,a0,c0,d1],0x100001980000004e00004e000004e0000004e000),
([c7,c6,c5,l5,b0,a0,c0,d5],0x10000058f003030058f0050058f0000058f000050058f000),
([c7,c6,c5,g9,b0,a0,c0,d5],0x10000029006060060000290000029000050029000),
([c7,c6,c5,m6,b0,a0,c0,d1],0x10000000050019da0050019da0000019da00005a005a000),
([c7,c6,c5,h9,b0,a0,c0,d5],0x10000018800000000018800000188000000000),
([c7,c6,c5,A3,b0,a0,c0,d1],0x1000000005003e00003e000003e000000000),
([d4,c6,c5,l6,b0,a0,c0,d1],0x100000000590039e0050039e0000039e000050039e000),
([c7,c6,c5,l6,b0,a0,c0,d1],0x100000000590039e006c0039e0000039e00005a005a000),
([c7,c6,c5,v8,b0,a0,c0,d1],0x10000000000100001000000000005a000),
([d4,c6,c5,h9,b0,a0,c0,d1],0x1000000000000003e000003e00005003e000),
([d3,c7,c5,c9,b0,a0,c0,d5],0x100001cb01bb000001bb005001bb0005001bb0000001bb000),
([c8,c7,c5,c9,b0,a0,c0,d5],0x1000019e01bb000001bb005001bb0005001bb0006060606000),
([c7,c6,c5,c9,b0,a0,c0,d5],0x1000001bb0049049001bb001f001bb004904904901bb00001f001bb000),
([c7,c6,c5,n6,b0,a0,c0,d1],0x100000000003ff00003ff000000000003ff000),
([c7,c6,c5,o9,b0,a0,c0,d1],0x100000000007cf005007cf000007cf00005007cf000),
([f5,c7,c5,c9,b0,a0,c0,d1],0x10000000000000019dc0000019dc00000019dc000),
([e7,c7,c5,c9,b0,a0,c0,d1],0x1000000000000002b8000002b80000002b8000),
([d4,c7,c5,c9,b0,a0,c0,d1],0x100000000001fb005001fb0005a001fb00005001fb000),
([c7,h7,c5,c9,b0,a0,c0,d1],0x10000000000000019df0000019df00000019df000),
([c7,c6,c5,j1,b0,a0,c0,d1],0x10000000000100001000000000001000),
([d4,c6,c5,c9,b0,a0,c0,d1],0x100000000001fb002c001fb000001fb00002c001fb000),
([c7,c5,n6,c9,b0,a0,c0,d1],0x1000000000000003ff000003ff0000003ff000),
([c7,c6,c5,b0,e3,a0,c0,d5],0x100000002af02af002af00300302af030004902af03000002af00),
([c7,f6,c5,b0,e0,a0,c0,d1],0x100000000005f000005f000005f0000005f00),
([d4,c6,c5,b0,e3,a0,c0,d1],0x100000001cc001cc01cc000001cc000001cc0000001cc00),
([c8,c6,c5,b0,e4,a0,c0,d1],0x100000002fb0007b000007b000007b00000000),
([c7,c6,c5,b0,e4,a0,c0,d1],0x100000000003e000003e000003e00000000),
([c7,c6,c5,b0,w0,a0,c0,d1],0x1000000000019eb0000019eb0000000000019eb00),
([c7,c6,c5,b0,e9,a0,c0,d1],0x100000000007da000007da000007da0000007da00),
([c7,c6,c5,b0,a0,q0,c0,d1],0x100000005e005e0000005e000000000005e00),
([c8,c7,c5,b0,a0,e5,c0,d1],0x100000001d80000000019c0000019c00000000),
([f4,c7,c5,b0,a0,e8,c0,d1],0x10000000000000005e000005e0000005e00),
([f5,c7,c5,b0,a0,e8,c0,d1],0x100000000000000019dd0000019dd00000019dd00),
([c7,f6,c5,b0,a0,P8,c0,d1],0x1000006a00005e0000005e000005e0006a0005e00),
([c7,f6,c5,b0,a0,e8,c0,d1],0x100000000040000005e000005e0000005e00),
([c8,c7,c6,b0,a0,d8,c0,d1],0x100000001890068000000000006800000000),
([c7,c6,c5,b0,a0,d8,c0,d1],0x10000000001000000100000000000100),
([c8,c7,c6,c5,a0,d9,c0,d1],0x10029d0000000100000000010000000000),
([c7,f6,c5,b0,a0,c0,p6,d1],0x100000000400000001e8000001e800005001e800),
([c7,c6,c5,b0,a0,c0,p6,d1],0x1000000001b800000001e8000000000001e800),
([c7,c6,c5,b0,a0,c0,d5,d1],0x100000002901b80290060060029000002906000002900),
([c8,c7,c5,c9,b0,a0,c0,p7],0x100007db00000000007db000007db0000007db000),
([c8,c7,c5,b0,a0,e8,c0,p7],0x10019000007dc00001900007dc000007dc0000007dc00),
([c7,c6,c5,b0,a0,c0,d1,p7],0x1000001906d019db00005000019db0000000000019db00),
([d3,c7,c6,c5,b0,a0,c0,j6],0x1000303dc0000003dc00003dc004a04a003dc0006c05003dc000),
([c8,e7,c5,c9,b0,a0,c0,k3],0x100001d900000000001d900002e01d90000001d9000),
([c8,c7,c5,c9,b0,a0,c0,k3],0x100001d900000000001d9000028f01d90000001d9000),
([i5,c8,c6,c5,b0,a0,c0,d6],0x100002de02de000002de00002de0003c002de0003905002de000),
([d3,c8,c6,c5,b0,a0,c0,d6],0x100001990199000001990000199003900019900039000199000),
([C9,c8,c6,c5,b0,a0,c0,d6],0x1000048c048c0000048c000048c0039050048c00000048c000),
([d3,d4,c6,c5,b0,a0,c0,d6],0x10000199019900000199000019900000199000000199000),
([d3,c7,c6,c5,b0,a0,c0,d6],0x10000199019900000199000019900000199000000199000),
([c8,A4,c6,c5,b0,a0,c0,d6],0x100005d05d000005d00005d00000000000000),
([c8,f8,c6,c5,b0,a0,c0,d6],0x100002d02d000002d00002d00000000000000),
([c8,c6,o5,c5,b0,a0,c0,d6],0x100005d05d000005d0000000002e000000000),
([c8,c6,f9,c5,b0,a0,c0,d6],0x100005bc05bc000005bc0390005bc000005bc0000003c000),
([c8,c6,D1,c5,b0,a0,c0,d6],0x10000399039900050039900003990000039900003c003c000),
([d3,d4,c6,c5,b0,a0,c0,d2],0x100001980000005c00005c000005c0000005c000),
([c8,c6,c5,m5,b0,a0,c0,d2],0x10000000050019bb0050019bb000019bc019bb00002b002b000),
([c8,c6,c5,g9,b0,a0,c0,d6],0x100005d05d0000000005d000005d000000000),
([c8,c6,c5,z8,b0,a0,c0,d2],0x1000000005002f00002f000002f000000000),
([d3,c6,c5,l5,b0,a0,c0,d2],0x100000000590039c0050039c0000039c000050039c000),
([c8,c6,c5,l5,b0,a0,c0,d2],0x100000000590039c006c0039c0000039c00002b002b000),
([c8,c6,c5,v7,b0,a0,c0,d2],0x10000000000100001000000000002b000),
([d3,c6,c5,g9,b0,a0,c0,d2],0x1000000000000002f000002f00005002f000),
([c8,c6,c5,l6,b0,a0,c0,d6],0x1000048b048b00390390048b0050048b0000048b000050048b000),
([c8,c6,c5,h9,b0,a0,c0,d6],0x100002d02d001d01d001d00002d000002d00005002d000),
([c8,d4,c5,c9,b0,a0,c0,d6],0x1000018b018b0000018b0050018b0000018b000050018b000),
([c8,c7,c5,c9,b0,a0,c0,d6],0x1000018b018b0000018b0050018b001d01d01d018b000050018b000),
([c8,c6,c5,c9,b0,a0,c0,d6],0x1000018b018b002e02e0018b002c0018b002e02e02e018b00002c0018b000),
([c8,c6,c5,n6,b0,a0,c0,d2],0x10000388000000388000038800000000000388000),
([c8,c6,c5,o9,b0,a0,c0,d2],0x1000000002e007ea005007ea00002e07ea00005007ea000),
([f4,c8,c5,c9,b0,a0,c0,d2],0x10000000000000019bf0000019bf000002e019bf000),
([e6,c8,c5,c9,b0,a0,c0,d2],0x1000000000000002bc00002b02bc000002e02bc000),
([d3,c8,c5,c9,b0,a0,c0,d2],0x100000000001f9005001f90002b02b01f900005001f9000),
([c8,h7,c5,c9,b0,a0,c0,d2],0x1000000000000001a88000001a880000001a88000),
([c8,c6,c5,j1,b0,a0,c0,d2],0x10000000000100001000000000001000),
([d3,c6,c5,c9,b0,a0,c0,d2],0x1000000002e001f9001f001f90002e02e01f900001f001f9000),
([c8,c5,n6,c9,b0,a0,c0,d2],0x10000388000000000038800000388002b0000388000),
([c8,c6,c5,b0,e4,a0,c0,d6],0x100000002bb02bb002bb059039003902bb0390002e02bb039000002bb00),
([c8,f7,c5,b0,e0,a0,c0,d2],0x10048000001e0007c01e0001e07c00001907c01e01e0048007c00),
([c8,c6,c5,b0,e3,a0,c0,d2],0x100000000002f00002b02f000002f02b000002f02b019),
([c7,c6,c5,b0,e3,a0,c0,d2],0x100000002fc00018d0000018d0000018d03dd00005902f02b019),
([d3,c6,c5,b0,e4,a0,c0,d2],0x100000001ad001ad01ad00004a01ad000001ad04a000001ad00),
([c8,c6,c5,b0,w0,a0,c0,d2],0x10000190007ec0007ec00002e07ec01900000000007ec00),
([c8,c6,c5,b0,e9,a0,c0,d2],0x100001e01e005ca0005ca01e00005ca01e0001b05ca01e79000005ca00),
([c8,c6,c5,b0,a0,q1,c0,d2],0x100000006f006f001df001df006f000000000006f00),
([c8,c7,c5,b0,a0,e5,c0,d2],0x10069000001dc00006900001dc000001dc069000001dc0019),
([f4,c8,c5,b0,a0,e8,c0,d2],0x100000000000000019c80000019c800000019c8019bc0),
([c8,f5,c5,b0,a0,e8,c0,d2],0x10000000000000006f000006f01df000006f00),
([c8,f7,c5,b0,a0,R3,c0,d2],0x1004804804804800006f00001df006f00480006f01df00480006f00),
([c8,f7,c5,b0,a0,e8,c0,d2],0x10000480000070000006f000006f01df000006f00),
([c8,c7,c6,b0,a0,d8,c0,d2],0x1001e000007e007e001e00000001e2ed007e0000007e0019),
([c8,c6,c5,b0,a0,d8,c0,d2],0x1001e000001e001001e0000101e0000000000101e4d0),
([c8,c7,c6,c5,a0,d9,c0,d2],0x10010000038001003800000001003800001000019),
([c8,c6,c5,b0,a0,c0,p6,d2],0x1000001904d0019be0000500019be0000000000019be00),
([c8,c6,c5,b0,a0,c0,d1,d6],0x100000005d01a805d00003c005d000005d03c0500005d03c0),
([d4,c6,c5,b0,a0,c0,d1,d6],0x100000001e9001e90059005001e9000001e905000001e9050),
([c7,c6,c5,b0,a0,c0,d1,d6],0x100000001e9001e90059005001e9000001e905000001e9050),
([d3,c6,c5,b0,a0,c0,d5,d2],0x1000000001ba01ba0005905001ba000001ba05000001ba050),
([c8,c6,c5,b0,a0,c0,d5,d2],0x1000000001ba01ba0005905001ba000001ba05000001ba050),
([c7,c6,c5,b0,a0,c0,d5,d2],0x1000000019f01ba01ba00003f001ba000001ba03f0050001ba03f0),
([f4,c6,c5,b0,a0,c0,d1,d2],0x1000001900000000002f000000000002f02b0),
([d3,c6,c5,b0,a0,c0,d1,d2],0x1000000001c900000002f000002f02b000002f02b0),
([f5,c6,c5,b0,a0,c0,d1,d2],0x1000001900000000003e000000000003e05a0),
([d4,c6,c5,b0,a0,c0,d1,d2],0x100000001fa000000003e000003e05a000003e05a0),
([h7,c6,c5,b0,a0,c0,d1,d2],0x10000000000000001af9000000000001af9050),
([f6,c6,c5,b0,a0,c0,d1,d2],0x1000004d00000000002f000000000002f02b0),
([f7,c6,c5,b0,a0,c0,d1,d2],0x100006d01900000000003e000000000003e05a0),
([c6,c5,b0,e3,a0,c0,d1,d2],0x10000000000002f0002f002b0002b02f004d00002f02b),
([c6,c5,b0,e4,a0,c0,d1,d2],0x1000000000007b00003e000005a03e06d000003e05a),
([c8,f7,c5,b0,a0,c0,p7,d2],0x10000190190001fc000028f0001fc00004801fc028f0005001fc00),
([c8,c6,c5,b0,a0,c0,p7,d2],0x10000190190001fc000028f0001fc000000000001fc00),
([c8,c6,c5,b0,a0,c0,d6,d2],0x100000002d02d02d001d01d01d002d000002d01d000002d00),
([c8,c7,c6,c5,b0,a0,c0,B5],0x100006b02900000290000290001d002900006006000),
([c7,c6,c5,b0,a0,c0,d5,C1],0x10000300019f0018800003f001880000018803f003003000),
([c8,c6,c5,b0,a0,c0,d6,D0],0x10000390001a805d05d0003c03c005d000005d03c00390039000),
([c8,c7,c5,j1,b0,a0,c0,f3],0x100000000001000010000010000001000),
([c7,c6,c5,b0,e3,a0,c0,f3],0x100000002fc0007d8000007d8000007d80000007d800),
([c8,c6,c5,b0,e4,a0,c0,f3],0x100000002fb0001afd000001afd000002e00000000),
([c7,c6,c5,b0,a0,c0,d1,u5],0x100000001b80019e9000050019e90000000000019e900),
([c7,c6,c5,b0,a0,c0,d5,f3],0x10000000599005990049001c00599000005990490000059900),
([d4,c6,c5,b0,a0,c0,d1,f3],0x100000001fa0000000019de0000019de00000019de00),
([c7,f6,c5,b0,a0,c0,d1,f3],0x100000004000000001e8000001e80000001e800),
([c8,c6,c5,b0,a0,c0,d2,u5],0x100000007eb007eb002e005007eb000000000007eb00),
([c8,c6,c5,b0,a0,c0,d6,f3],0x1000000048d048d048d002e001c0048d0000048d02e0000048d00),
([d3,c6,c5,b0,a0,c0,d2,f3],0x100000007be00002e00007be000007be02e000007be00),
([c8,f7,c5,b0,a0,c0,d2,f3],0x1000019019007000000001fc000001fc028f000001fc00),
([c7,c6,c5,b0,a0,c0,d5,O8],0x100004900059a0059a00490030059a0000059a0490001f049059a00),
([c8,c6,c5,b0,a0,c0,d6,Q9],0x100002e00048f048f048f002e00390048f0000048f02e0002c02e048f00),
([c8,d4,c6,c5,b0,a0,c0,i0],0x100005bd05bd000005bd00005bd000005bd00003b003b000),
([d3,c7,c6,c5,b0,a0,c0,i0],0x100003fc03fc000003fc00003fc0004a003fc0000003fc000),
([c8,e7,c6,c5,b0,a0,c0,d0],0x100001eb000002801eb0000000001eb00000029b000),
([d3,d4,c6,c5,b0,a0,c0,d0],0x1000059c00000059c000059c0000059c00000059c000),
([e6,c7,c6,c5,b0,a0,c0,d0],0x100001ea000002801ea0000000001ea0000001ea000),
([c8,n8,c6,c5,b0,a0,c0,d0],0x10000188c000000188c000000000188c000000188c000),
([c8,l9,c6,c5,b0,a0,c0,d0],0x1000018980000001898000018980000018980000003b000),
([n7,c7,c6,c5,b0,a0,c0,d0],0x10000188b000000188b000000000188b000000188b000),
([l8,c7,c6,c5,b0,a0,c0,d0],0x100005da0000005da00005da000005da0000005da000),
([c8,c7,p9,c5,b0,a0,c0,d0],0x100005dd0000005dd00005dd000005dd0000005dd000),
([c8,D5,c6,c5,b0,a0,c0,d0],0x10000189b00000280189b000000000189b000000189b000),
([c8,c7,T3,c5,b0,a0,c0,d0],0x100005e80000005e800005e8000005e80000005e8000),
([c8,k1,c6,c5,b0,a0,c0,d0],0x100005dc0000005dc00005dc000005dc0000005dc000),
([D4,c7,c6,c5,b0,a0,c0,d0],0x10000189a00000280189a000000000189a000000189a000),
([c8,D9,c6,c5,b0,a0,c0,d0],0x100005df0000005df00005df000005df0000005df000),
([k0,c7,c6,c5,b0,a0,c0,d0],0x100005db0000005db00005db000005db0000005db000),
([D8,c7,c6,c5,b0,a0,c0,d0],0x100005de0000005de00005de000005de0000005de000),
([c8,c7,c6,m5,b0,a0,c0,d0],0x100007ad0000007ad0001c07ad0005007ad000000000),
([d3,c7,c6,l5,b0,a0,c0,d0],0x100002cc0000002cc00002cc0005002cc00005002cc000),
([c8,c7,c6,l5,b0,a0,c0,d0],0x100002cc0000002cc00002cc0006c002cc000000000),
([c8,c7,c6,m6,b0,a0,c0,d0],0x100005b90000005b90001c05b90002005b900005005b9000),
([c8,d4,c6,l6,b0,a0,c0,d0],0x100002b90000002b900002b90005002b900005002b9000),
([c8,c7,c6,l6,b0,a0,c0,d0],0x100002b90000002b900002b90002002b900006c002b9000),
([c8,c7,c6,c9,b0,a0,c0,i0],0x100003a903a900000280280280280280002002000000000),
([g0,c8,c7,c9,b0,a0,c0,d0],0x100007a90000007a9002007a9000000001de6c06c02807a9000),
([f4,c8,c7,c9,b0,a0,c0,d0],0x1000019c9000000000019c9000000001c0028019c9000),
([e6,c8,c7,c9,b0,a0,c0,d0],0x100001ea00000000001ea000000001c002801ea000),
([d3,c8,c7,c9,b0,a0,c0,d0],0x100001bc0000001bc005001bc000000006c05001bc000),
([B2,c8,c7,c9,b0,a0,c0,d0],0x100007fd0000007fd006c007fd00000000002807fd0020),
([c8,f5,c7,c9,b0,a0,c0,d0],0x100007de00000000007de001c002807de0000007de000),
([c8,e7,c7,c9,b0,a0,c0,d0],0x100001eb0000000200201eb001c002801eb0000001eb000),
([c8,d4,c7,c9,b0,a0,c0,d0],0x100001ae0000001ae02020201ae006c05001ae00005001ae000),
([c8,B3,c7,c9,b0,a0,c0,d0],0x100005cf0000005cf0202005cf00002805cf00006c005cf000),
([c8,c7,c6,o9,b0,a0,c0,d0],0x100005d90000005d90002805d90005005d900005005d9000),
([c8,c7,h7,c9,b0,a0,c0,d0],0x100007f90000000280007f9000007f90000007f9000),
([c8,c7,c6,j1,b0,a0,c0,d0],0x100001000000100000000010000001000),
([c8,d4,c6,c9,b0,a0,c0,d0],0x100001ae0000001ae02802802801ae0002c001ae00002c001ae000),
([c8,c7,w2,c9,b0,a0,c0,d0],0x1001c007fa0000000002807fa000007fa0000007fa000),
([d3,c7,c6,c9,b0,a0,c0,d0],0x100001bc0000001bc02802802801bc0001f001bc00001f001bc000),
([c8,e7,c5,c9,b0,a0,c0,d0],0x100001eb0000000002801eb000001eb0000001eb000),
([c8,d4,c5,c9,b0,a0,c0,d0],0x100001ae0000001ae0002801ae0005001ae00003b001ae000),
([e6,c7,c5,c9,b0,a0,c0,d0],0x100001ea0000000002801ea000001ea0000001ea000),
([d3,c7,c5,c9,b0,a0,c0,d0],0x100001bc0000001bc0002801bc0004a001bc00005001bc000),
([c8,c7,n6,c9,b0,a0,c0,d0],0x100007fe0000000280007fe000007fe0000007fe000),
([c8,c7,j1,c9,b0,a0,c0,d0],0x1001c007ff0000000002807ff000007ff0000007ff000),
([d3,c7,c6,c5,b0,a0,d5,d0],0x100001ac0000001ac00001ac000001ac00030001ac000),
([c8,c7,c6,c5,b0,a0,d5,d0],0x100001ac0000001ac00001ac000001ac000606006000),
([c8,d4,c6,c5,b0,a0,d6,d0],0x100001aa0000001aa00001aa00390001aa0000001aa000),
([c8,c7,c6,c5,b0,a0,d6,d0],0x100001aa0000001aa00001aa001d01d001aa0000001aa000),
([c8,c7,c6,c5,h8,a0,c0,d0],0x100001000000100000000010000001000),
([c7,c6,c5,b0,e3,a0,c0,d0],0x1000003005aa0005aa00001c05aa000005aa01f000005aa00),
([c8,c6,c5,b0,e4,a0,c0,d0],0x1000059039005c90005c900001c05c9000005c9022c000005c900),
([c8,c7,c9,b0,e9,a0,c0,d0],0x10001b00001bd0001bd01c0001c01bd01e01b01c0201bd01c001b01c001bd01c0),
([c8,c7,c6,c5,b0,a0,c0,O0],0x100006b00000019bd000019bd00050019bd000000000),
([c8,c7,c6,c5,b0,a0,c0,O7],0x100006b02900000290000290005002900006006000),
([d3,c7,c6,c5,b0,a0,c0,s7],0x1000018a00000039d000039d000590039d000030039d000),
([c8,c7,c6,c5,b0,a0,c0,s7],0x100006b00000039d000039d000590039d000000000),
([c8,c7,c6,c5,b0,a0,c0,Q3],0x100005ba0000005ba0001905ba00028f005ba00005005ba000),
([c8,c7,c6,c5,b0,a0,c0,Q8],0x100002d02d000002d00002d0001d001d00005002d000),
([c8,d4,c6,c5,b0,a0,c0,s8],0x100002ba0000002ba00002ba00039002ba000059002ba000),
([c8,c7,c6,c5,b0,a0,c0,s8],0x100002ba0000002ba00002ba0001d002ba000059002ba000),
([c8,c7,w2,c5,b0,a0,c0,u4],0x1001c000000001899000018990000018990000001899000),
([c8,c7,c6,c5,b0,e3,c0,d7],0x10000029029000602900002906000029000000290601a03),
([c8,c7,c6,c5,b0,e4,c0,d7],0x1000002d02d0001d02d00002d01d00002d01d01a00002d0003),
([c8,c7,c6,c5,b0,e9,c0,d7],0x10000049f049f000049f0001b049f01b000049f00000049f000),
([c8,k8,c6,c5,b0,a0,c0,d7],0x10001a0290290290600602904c004c0290604c04d04c029000306030606006),
([m7,c7,c6,c5,b0,a0,c0,d7],0x10003d02d02d02d01d001d02d02a002a02d01d0301d0301d06002a06d02a02d0002a),
([c8,c7,f6,c5,b0,a0,c0,d7],0x10000290290290600602902a002a0290604c06a04c0290002a0602a0602a02a06),
([c8,c7,f7,c5,b0,a0,c0,d7],0x100002d02d02d01d001d02d02a002a02d01d04c01d04c01d04c02a02a04802a02d0002a),
([c7,p8,c6,c5,b0,a0,c0,d7],0x10001a0290290290600602904c004c02906030603060004c01d04c0290604c06),
([c8,n0,c6,c5,b0,a0,c0,d7],0x10003d02d02d02d0600602d02a002a02d060301d0301d0002a0602a060602a02a),
([g0,f8,c6,c5,b0,a0,c0,d7],0x10001a0290290290600602902a002a029060306030606002a002a0290602a0),
([c8,c7,c6,c5,b0,a0,j5,d7],0x102a003d058e058e058e06006058e02a002a058e060301d0301d0002a0602a060602a02a),
([c8,c7,c6,c5,b0,a0,j6,d7],0x106001a05bb05bb05bb0600605bb04c004c05bb0604c01d04c01d0604c030603060006),
([c8,c7,c6,c5,b0,n9,c0,d0],0x100001000000100000000010000001000),
([c8,c7,c6,c5,i9,a0,c0,r7],0x1001903006e0028e0002f900006e69b028e07b907b9006e00028e028e06e02f9028e06e06e),
([c8,c7,c6,c5,i9,a0,c0,d7],0x10003d06e303030600602ae02a002a03060301d0301d0002a0602a02ae0602a02a),
([c8,c7,c6,c5,j0,a0,c0,r9],0x1001a03001a90028e0002fe00001a9199c028e07b907b901a902fe028e01a9028e028e0028e00028e),
([c8,c7,c6,c5,j0,a0,c0,d7],0x10001a01a9303030600602ce04c004c030604c01d04c02ce0604c030603060006),
([c8,c7,c5,b0,a0,e5,c0,d0],0x10000000100000000106900001000000100),
([c8,c7,c5,b0,a0,s9,c0,d0],0x1000000029f000000028029f0690001c029f000001c029f00),
([c8,c7,c6,b0,a0,d8,c0,d0],0x10000000100100000001e00001000000100),
([c8,c7,c9,b0,a0,f2,c0,d0],0x100280280028001bad001be2800000028002028028020280002802800280),
([c8,c7,c6,c5,a0,d9,c0,d0],0x10010000000100000003800100000010000),
([c7,c6,c5,b0,a0,c0,d5,d0],0x1030000001ac01ac01ac00050001ac0490501c001ac050003f001ac00),
([d4,c6,c5,b0,a0,c0,d1,d0],0x103b00000059f059f00003b00059f003b00059f03b2c0590050059f050),
([c8,c6,c5,b0,a0,c0,d6,d0],0x10390000001aa01aa01aa00050001aa02e0501c001aa050003c001aa00),
([d3,c6,c5,b0,a0,c0,d2,d0],0x104a00000059d059d00004a00059d02e04a00059d04a1f0590050059d050),
([c6,c5,b0,a0,c0,d1,d2,d0],0x102b02b000000000105a02b00002b02b0001005a02b0000),
([c7,c6,c5,b0,a0,c0,d5,s7],0x10000300059b0059b000030059b030300059b030300503059b00),
([c8,c6,c5,b0,a0,c0,d6,s8],0x100003905900498049804980000390049803903900049803903903c05039049800),
([f4,c8,c7,c5,b0,e8,c0,d7],0x1000002f8000002f800002f8000002f802a04c00002f8002a0),
([c8,f5,c7,c5,b0,e8,c0,d7],0x10000039f0000039f000039f04c000039f00000039f002a02a),
([c8,c7,c6,c5,b0,d8,c0,d7],0x10000010100001000000000101a3d00000103d1a00),
([c7,c6,c5,b0,e3,c0,d1,d7],0x1000000002902902900606060290061a00029060030002900),
([c7,f6,c5,b0,a0,c0,d1,d7],0x106a000066a0029060290290606060602906a0006a0290606a0606a06a02900),
([c7,c5,c9,b0,a0,c0,d1,d7],0x106490000649004880488048804880490600006006060488004900049048800),
([c8,c6,c5,b0,e4,c0,d2,d7],0x1000000002d02d02d001d01d01d02d001d3d0002d01d0030002d00),
([c8,f7,c5,b0,a0,c0,d2,d7],0x104800001d48002d01d02d02d01d01d01d01d02d0480004802d01d04801d04804802d00),
([c8,c5,c9,b0,a0,c0,d2,d7],0x101d2e00001d2e0049904990499049902e01d00001d001d01d0499002e0002e049900),
([c8,c7,c9,b0,a0,c0,d0,d7],0x102800001b0049d049d049d049d0280000028001d028049d0028006028049d00),
([c7,c6,c5,b0,a0,d1,d0,d7],0x100606001b06005a905a900006005a90006005a906000005a900),
([c8,c6,c5,b0,a0,d2,d0,d7],0x102b01d01d001b01d005c805c800001d005c80001d005c801d000005c800),
([c8,c7,c9,b0,a0,c0,d0,w1],0x100000005d805d8000280280005d8028003a02805d8028028003a02805d80280),
([c8,c7,c6,c5,b0,e0,a0,c0,i7],0x10001a00000000000001ab00000000000000000000),
([c8,c7,c6,c5,b0,e0,a0,c0,j5],0x10003d00000000000000000001e00000000000000),
([c8,c7,c6,c5,b0,B7,a0,c0,j5],0x10003d00000000000000000001e00000000000000),
([c8,c7,c6,c5,b0,e0,a0,c0,j6],0x10001a0000000000000000000000200000000000),
([c8,c7,c6,c5,b0,C6,a0,c0,j6],0x10001a00000000000000000001e000200000000000),
([c8,c7,c6,c5,m5,b0,a0,c0,d7],0x1000039b00000000000000000000004c000000002a00),
([c8,c7,c6,c5,m6,b0,a0,c0,d7],0x100002fd000000000000000000000004c0000002a000),
([c8,c7,c6,c5,b0,a0,c0,i7,d7],0x100000301a058d00000000002a0000000000000000000),
([c8,c7,c6,c5,b0,a0,c0,j5,d7],0x1000003d03d02f900000000000000001d01d0000000600000),
([c8,c7,c6,c5,b0,a0,c0,j6,d7],0x1000001a01a02fe000000000000000001d00000060600000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b16_P b16_d 900 p.2 b16_d)
noncomputable def b16_D7 : List StD := ([
([e6,c5,i4,b0,a0,c0],0x10006fd0006fd0006fd00006fd00),
([d3,c5,i4,b0,a0,c0],0x102e1f04e904e90004e90004e900004e900),
([c8,c5,s2,b0,a0,c0],0x102aa02ad02ad0002ad0002ad00002ad00),
([e7,c5,i3,b0,a0,c0],0x10006d90006d90006d900006d900),
([d4,c5,i3,b0,a0,c0],0x104904f804f80004f80004f800004f800),
([c7,c5,s1,b0,a0,c0],0x104902ab02ab0002ab0002ab00002ab00),
([c8,e7,c5,j4,a0,c0],0x10001ca1ec000000000000),
([e6,c7,c5,j4,a0,c0],0x10001ca1da000000000000),
([c7,c6,q3,g7,a0,c0],0x1010101b01bf01bf01c80101c801c801c80101bf01bf01bf01c8),
([c8,c6,q4,g7,a0,c0],0x1010101b01ed01ed01db0101db01db01db0101bf1ed01bf01bf01db),
([c8,e7,c5,b0,u8,c0],0x100000019ac00019ac000019ac00),
([e6,c7,c5,b0,u8,c0],0x100000019a900019a9000019a900),
([c7,c6,a0,k6,g6,c0],0x101010190101b007a07a0001019000),
([c8,c6,a0,k7,g6,c0],0x101010381a0101b01907807819019019010191a019019019),
([c5,i4,b0,a0,c0,d1],0x100299006cf006cf01de002aa06cf01de0029902996cf0),
([c5,i3,b0,a0,c0,d2],0x1003de006cd006cd01de006ce06cd01de002b02b6cd0),
([c8,i4,b0,a0,c0,d0],0x1001b006fe006fe05002aa06fe02990029902996fe0),
([c7,i3,b0,a0,c0,d0],0x1001b006da006da05006ce06da03de003de03de6da0),
([c7,c9,b0,a0,d5,d0],0x10501c0307f07f07f01f01f01f07f03f03f03f07f0),
([c8,c9,b0,a0,d6,d0],0x10501c03907d07d07d02c02c02c07d03c03c03c07d0),
([c7,c6,c5,j0,V3,a0,c0],0x100006c04de0000039800004de00198900039800),
([c8,c6,c5,i9,U3,a0,c0],0x10059006c038e0000038d000038e0018f800038d00),
([c8,d4,c5,i9,u6,a0,c0],0x10000038e0000038e03900038e0018f900038e00),
([c7,c6,c5,h8,F5,a0,c0],0x1004f000000001b04f0004f01b04f0004f00),
([c7,c5,c9,h8,q3,a0,c0],0x10001b00005b0005b05b0005b005b0005b00),
([d3,c7,c5,j0,u7,a0,c0],0x1000004de000003db0198a0003db0030004de00),
([c8,c6,c5,h8,F6,a0,c0],0x1004b000000001b04b0004b01b04b0004b00),
([c8,c5,c9,h8,q4,a0,c0],0x10001b000018c00018c018c0005b0018c0005b00),
([c7,c6,c5,m0,V4,a0,c0],0x100004ed04f004f0004ed00004f001989000198900),
([c8,c6,c5,m0,W6,a0,c0],0x1004b0204ff04b004b0004ff00004b0018f800018f800),
([c8,c7,c9,h8,g7,a0,c0],0x1005801af039a05b00580039a039a0580005b01db0580005b01c80),
([c7,c6,c5,q3,g7,a0,c0],0x10000101b00101add001c801001b000100000),
([c8,c6,c5,q4,g7,a0,c0],0x10000101b001018eb001db01001b000100000),
([c8,d4,c5,m0,w6,a0,c0],0x100006fc04b002c0006fc02c0004b0018f900018f900),
([d3,c7,c5,m0,w6,a0,c0],0x100004ee04f001f0004ee0198a000198a001f0004f00),
([c8,c7,c9,j4,g7,a0,c0],0x1005801b05805b005800580580580005b00580005b00),
([c8,c7,h8,g7,x2,a0,c0],0x1005801b05801b005805b0005801db01db001db5b05801c801c8001c85b0),
([c7,c5,c9,j4,s3,a0,c0],0x1005b01b00005b0005b05b0005b005b0005b00),
([c8,c5,c9,j4,s4,a0,c0],0x10018c01b000018c00018c018c0005b0018c0005b00),
([f8,c6,c5,b0,B4,a0,c0],0x103000007b00007b00007b0000000),
([c7,c6,c5,b0,W0,a0,c0],0x1030000018d000018d000018d0000000),
([c7,c6,c5,b0,F3,a0,c0],0x1049000002ee00002ee01ab0002ee001f0002ee00),
([e7,c6,c5,b0,e3,a0,c0],0x1049000002ea00002ea00002ea001f0002ea00),
([d4,f6,c5,b0,e3,a0,c0],0x106a00004e04e00004e00004e006a0004e00),
([V6,c6,c5,b0,e3,a0,c0],0x103000006df00006df00006df00590006df00),
([c7,r8,c5,b0,e3,a0,c0],0x106a000006af00006af00006af006a0006af00),
([c7,f7,c5,b0,e3,a0,c0],0x10480000018d000018d000018d03dd000000),
([c8,c6,c5,b0,U7,a0,c0],0x103000007b00007b00007b0000000),
([c8,c6,c5,b0,F4,a0,c0],0x102e0000058a000058a029a0002e0000000),
([e6,c6,c5,b0,e4,a0,c0],0x102e000002ec00002ec00002ec000002ec00),
([d3,f7,c5,b0,e4,a0,c0],0x104800005c05c00005c00005c04a0480005c00),
([W8,c6,c5,b0,e4,a0,c0],0x1030000078d000078d000078d005900078d00),
([c8,f6,c5,b0,e4,a0,c0],0x106a000007b00007b00007b0000000),
([c8,s0,c5,b0,e4,a0,c0],0x1048000006ec00006ec00006ec0590480006ec00),
([c8,e7,c9,b0,e9,a0,c0],0x10280000019ab07900019ab07900019ab0000000),
([c8,d4,c9,b0,e9,a0,c0],0x102800006fb06fb00006fb03a0006fb0000000),
([e6,c7,c9,b0,e9,a0,c0],0x10280000078f07900078f07900078f0000078f00),
([d3,c7,c9,b0,e9,a0,c0],0x102800004ec04ec00004ec03a0004ec003a0004ec00),
([c8,c7,c9,b0,e9,a0,c0],0x1028000001ba800002801e0001e0000000),
([c7,c5,c9,b0,F3,a0,c0],0x1049000002ee01f0002ee01f0002ee001f0002ee00),
([e7,c5,c9,b0,e3,a0,c0],0x1049000002ea01f0002ea01f0002ea001f0002ea00),
([d4,c5,c9,b0,e3,a0,c0],0x104900004f904f900004f903a0004f9003a0004f900),
([c8,c5,c9,b0,F4,a0,c0],0x102e0000058a02c00058a02c00058a0000000),
([e6,c5,c9,b0,e4,a0,c0],0x102e000002ec02c0002ec02c0002ec000002ec00),
([d3,c5,c9,b0,e4,a0,c0],0x102e00004ea04ea00004ea03a0004ea003a0004ea00),
([D2,c6,c5,b0,a0,D3,c0],0x100000000007b00007b000007b00),
([C3,c6,c5,b0,a0,C4,c0],0x1000000000018d000018d0000018d00),
([c8,c7,c5,b0,a0,E0,c0],0x10000019d0000019d000019d0000000),
([f4,c7,c5,b0,a0,q0,c0],0x1000005e000005e00005e000005e00),
([f5,c7,c5,b0,a0,q0,c0],0x1000006c9000006c900006c9000006c900),
([c7,f6,c5,b0,a0,q0,c0],0x1000005e000005e00005e000005e00),
([c8,c7,c5,b0,a0,E7,c0],0x10000018e0001c0018e00029a018e029a0001ab018e001ab),
([f4,c8,c5,b0,a0,q1,c0],0x10000069a0000069a00190069a0000069a01af0),
([c8,f5,c5,b0,a0,q1,c0],0x1000006f000006f00006f01df00006f00),
([c8,f7,c5,b0,a0,q1,c0],0x1000006f000006f00006f01df00006f00),
([c8,k8,c5,b0,a0,e5,c0],0x1001a00019c0000019c04d00019c0000000),
([m7,c7,c5,b0,a0,e5,c0],0x1003d0001dc000001dc06900069006d0001dc00),
([c7,p8,c5,b0,a0,e5,c0],0x1001a00019c0000019c0000006900019c00),
([c8,n0,c5,b0,a0,e5,c0],0x1003d0001dc000001dc069000690000000),
([g0,f8,c5,b0,a0,e5,c0],0x1001a00019c0000019c00000000019c00),
([c8,c7,c5,i9,a0,e5,c0],0x1003d00019000004da069000690000000),
([c8,c7,c5,j0,a0,e5,c0],0x1001a0001a000003e90690003e90000000),
([c8,k8,c6,b0,a0,d8,c0],0x1001a00068000006804d000680000000),
([m7,c7,c6,b0,a0,d8,c0],0x1003d0007e000007e01e0001e006d0007e00),
([c8,X1,c6,b0,a0,d8,c0],0x1001a00068000006804d000680000000),
([c8,c7,f6,b0,a0,d8,c0],0x1000006800000680000680000000),
([c8,c7,f7,b0,a0,d8,c0],0x1000007e0001c007e003d903d901e000028c07e0028c),
([X4,c7,c6,b0,a0,d8,c0],0x1003d0007e000007e01e0001e006d0007e00),
([c7,p8,c6,b0,a0,d8,c0],0x1001a0006800000680000001e0006800),
([c8,n0,c6,b0,a0,d8,c0],0x1003d0007e000007e01e0001e0000000),
([g0,f8,c6,b0,a0,d8,c0],0x1001a0006800000680000000006800),
([c8,W9,c6,b0,a0,d8,c0],0x1003d0007e000007e01e0001e0000000),
([c7,X2,c6,b0,a0,d8,c0],0x1001a0006800000680000002ed0006800),
([c8,d4,c9,b0,a0,d8,c0],0x10028000199d00000199d02c000199d0000000),
([d3,c7,c9,b0,a0,d8,c0],0x100280006bf000006bf01f0006bf001f0006bf00),
([c8,c7,c6,i9,a0,d8,c0],0x1003d0004db000001901e0001e0000000),
([c8,c7,c6,X0,a0,d8,c0],0x1003d00058c0000019019000190000000),
([c8,c7,c6,j0,a0,d8,c0],0x1001a0003ea000001a01e0003ea0000000),
([c8,c7,c6,X3,a0,d8,c0],0x1001a0003ef000001a02ed0003ef0000000),
([f4,c8,c7,b0,a0,v0,c0],0x10000019d00003d9019d0028c028c019d03d9001c028c019d028c0),
([c8,f5,c7,b0,a0,v0,c0],0x10000018e0003d903d9018e001c028c018e000028c018e028c028c),
([c7,c5,i3,b0,a0,V5,c0],0x100490006dc000006dc06ce0006dc006ce0006dc00),
([c8,c5,i4,b0,a0,W7,c0],0x102e02e000789002e00078902aa000789002aa00078900),
([c8,c7,b0,e9,a0,q2,c0],0x100280028000019af0019af079000019af000000),
([c8,d4,b0,a0,d8,q2,c0],0x1002800280000199e0199e002c0000199e000000),
([d3,c7,b0,a0,d8,q2,c0],0x10028002800006c806c8001f00006c801f00006c80),
([c8,k8,c6,c5,a0,d9,c0],0x1001a0001a0001a0004d01a000000000),
([m7,c7,c6,c5,a0,d9,c0],0x1003d00019000190003803800006d0190000),
([c8,c7,f6,c5,a0,d9,c0],0x10000019d00019d000019d000000000),
([c8,c7,f7,c5,a0,d9,c0],0x10000018e00018e0038003803da03da00018e028d00028d),
([c7,p8,c6,c5,a0,d9,c0],0x1001a0001a0001a00000000380380000),
([c8,n0,c6,c5,a0,d9,c0],0x1003d000190001900038038000000000),
([g0,f8,c6,c5,a0,d9,c0],0x1001a0001900019000000000190000),
([c8,c7,c6,c5,a0,E1,c0],0x1003d000190001900038038000000000),
([c8,c7,c6,c5,a0,E8,c0],0x1001a0001a0001a00038038000000000),
([c8,c7,c6,c5,a0,U4,c0],0x1003d000190001900038038000000000),
([c8,c7,c6,c5,a0,V8,c0],0x1001a0001a0001a00038038000000000),
([f4,c8,c7,c5,a0,w5,c0],0x10000019d00019d03da00019d028d028d03da0019d028d01af028d0),
([c8,f5,c7,c5,a0,w5,c0],0x10000018e00018e03da03da0018e028d01af00018e028d0028d028d),
([c8,c7,f9,c9,a0,d9,c0],0x1001ca0001ca007901b00038038000000000),
([c8,d4,c5,c9,a0,d9,c0],0x1001ca0001ca002c01b0002c01b000000000),
([d3,c7,c5,c9,a0,d9,c0],0x1001ca0001ca001f01b0001f01b00001f01b0000),
([c8,c6,c5,v3,a0,d9,c0],0x1004b004b04b0001b0380004b0001b04b04b019000),
([c7,c6,c5,v2,a0,d9,c0],0x1004f004f04f0004f00004f00004f04f0000),
([c7,c6,c5,a0,d9,E5,c0],0x1004004f004f0001b00004f001b04f004f018ea00),
([c8,c6,c5,a0,d9,F2,c0],0x104b07004b04b04b0001b00004b001b04b004b068e00),
([d4,c6,c5,a0,d9,k6,c0],0x100004b000004b00004b0004b004b000),
([c7,c5,c9,a0,d9,k6,c0],0x100005b000005b005b005b0005b005b000),
([d3,c6,c5,a0,d9,k7,c0],0x104f0004f01900001b00004f001b04f004f000),
([c8,c5,c9,a0,d9,k7,c0],0x103800018c01b000018c0018c00385b0380018c005b01b018c0),
([c8,d4,c5,a0,d9,w7,c0],0x1002eb001ca002eb001ca04b002c004b0002c004b01ca00),
([d3,c7,c5,a0,d9,w7,c0],0x1002e9001ca002e9001ca04f001f004f01ca001f004f000),
([c8,d4,c6,a0,d9,g6,c0],0x1001ef004b01b01ef001b04b004b00190004b004b0198c00),
([d3,c7,c6,a0,d9,g6,c0],0x1001dd004f01b01dd001b04f004f00190198c004f0019000),
([c8,c7,c6,a0,k6,g6,c0],0x1000190100001aed00010000000000),
([c8,c7,c6,a0,k7,g6,c0],0x1003801a010019001aee00010381a001901901000190019),
([c7,c6,c5,a0,k6,g6,c0],0x1000010001000001b0000100000),
([c8,c6,c5,a0,k7,g6,c0],0x1003803801001b01003803818eb001b0003878010001b0381a0),
([c8,c7,c9,a0,d9,g6,c0],0x105802ef005801c02ef0058058005800385b01b058058005b01b0580),
([c8,c7,a0,d9,g6,x3,c0],0x1058058002ca0005805801b02ca058058001aee01b058058001aed01b0),
([v6,c6,c5,b0,a0,c0,i7],0x100000000002f00002f0005002f00),
([d4,c6,c5,b0,a0,c0,W2],0x100006e80000006e800006e8005905006e800),
([d4,c6,c5,b0,a0,c0,C7],0x100000000003e00003e0005003e00),
([d4,c6,c5,b0,a0,c0,k2],0x100000000003eb00003eb0002c003eb00),
([c7,c5,c9,b0,a0,c0,w8],0x1000006bc00004906bc001f006bc0001f006bc00),
([c7,f9,c9,b0,a0,c0,k2],0x100000000001aeb0079001aeb00018ee0018ee00),
([c7,c5,i3,b0,a0,c0,k2],0x100001ee00000019980000199800000199800),
([d4,c5,c9,b0,a0,c0,k2],0x100000000003eb002c003eb0002c003eb00),
([B9,c6,c5,b0,a0,c0,d5],0x10000069d0000069d000069d00050069d00),
([k8,c6,c5,b0,a0,c0,d5],0x1000002900000290000290005002900),
([e7,c6,c5,b0,a0,c0,d5],0x1000002df000002df0004902df0001f002df00),
([c7,c6,V0,b0,a0,c0,d5],0x1000001880000018800001880000000),
([d4,r8,c5,b0,a0,c0,d5],0x1000006a9000006a900006a90006a006a900),
([V2,c6,c5,b0,a0,c0,d5],0x1000006b8000006b800006b80005006b800),
([c7,t8,c5,b0,a0,c0,d5],0x1000001ae8000001ae80000490003f003f00),
([c6,c5,V1,b0,a0,c0,d5],0x1000001880000000001880000018800),
([c7,c5,l7,b0,a0,c0,d5],0x10000018fe0000018fe000018fe0003f003f00),
([c7,f9,c9,b0,a0,c0,d5],0x10000018fd0000018fd003a0018fd0003f003f00),
([e7,c5,c9,b0,a0,c0,d5],0x1000002df00004902df001f002df0001f002df00),
([c7,c5,s1,b0,a0,c0,d5],0x10049002ab02ab000002ab005002ab0005002ab00),
([c7,c5,E3,b0,a0,c0,d5],0x1000001988000001988001f0019880003f003f00),
([d4,c5,c9,b0,a0,c0,d5],0x1000006a8000006a8003a006a80003a006a800),
([c7,c5,E2,b0,a0,c0,d5],0x1000006ad000006ad005006ad0005006ad00),
([c7,c5,c9,b0,a0,c0,d5],0x1000006dd000006dd001f006dd0001f006dd00),
([c7,c5,c9,b0,a0,c0,D6],0x100000000001aec003a001aec0003f003f00),
([w4,c5,c9,b0,a0,c0,d1],0x10000000000198d002c00198d0002c00198d00),
([c7,c5,u9,b0,a0,c0,d1],0x10000000000199a0000199a00000199a00),
([c7,c5,v1,b0,a0,c0,d1],0x10000000000199b003a00199b0003a00199b00),
([k1,c5,c9,b0,a0,c0,d1],0x100000000001999002c0019990002c00199900),
([c7,c6,c5,j0,a0,c0,d5],0x10000030000038f000030003f0038f00),
([c7,c6,c5,E4,a0,c0,d5],0x10000030005004dd000030003f003f00),
([f6,c5,b0,e4,a0,c0,d1],0x10006a00000007b000007b000007b0),
([f7,c5,b0,e4,a0,c0,d1],0x1004804800000003e000003e000003e05a),
([c7,c9,b0,e9,a0,c0,d1],0x1000790000000198f00000198f0079000198f0),
([c5,c9,b0,e4,a0,c0,d1],0x10002c002c00000198e00000198e002c000198e0),
([c7,c5,b0,a0,E0,c0,d1],0x100000000019c00000019c0000019c0),
([c7,f6,b0,a0,d8,c0,d1],0x1000000000680000006800000680),
([c7,f6,c5,a0,d9,c0,d1],0x100000000019d000019d0000019d000),
([c7,c6,c5,b0,a0,d5,j6],0x1000018fc00000018fc000018fc003f0003f00),
([d3,c6,c5,b0,a0,c0,U8],0x1000069f00000069f000069f0059050069f00),
([d3,c6,c5,b0,a0,c0,B8],0x100000000002f00002f0005002f00),
([d3,c6,c5,b0,a0,c0,k3],0x100002e80000002e80002e02e80001f002e800),
([c8,c5,c9,b0,a0,c0,w9],0x100004fe04fe00002e04fe002c004fe0002c004fe00),
([c8,f9,c9,b0,a0,c0,k3],0x1000019aa000002e019aa00790019aa0006990069900),
([c8,c5,i4,b0,a0,c0,k3],0x1006d0078a000002e078a000078a0000078a00),
([d3,c5,c9,b0,a0,c0,k3],0x100002e8000002e02e8001f002e80001f002e800),
([C8,c6,c5,b0,a0,c0,d6],0x100004fb04fb000004fb00004fb0005004fb00),
([m7,c6,c5,b0,a0,c0,d6],0x100002d02d000002d00002d0005002d00),
([e6,c6,c5,b0,a0,c0,d6],0x100002ac02ac000002ac0002e02ac0002c002ac00),
([c8,c6,W3,b0,a0,c0,d6],0x100005d05d000005d00005d0000000),
([d3,s0,c5,b0,a0,c0,d6],0x100004e804e8000004e800004e800048004e800),
([W5,c6,c5,b0,a0,c0,d6],0x100004fd04fd000004fd00004fd0005004fd00),
([c8,q5,c5,b0,a0,c0,d6],0x1000018ef018ef0000018ef00002e0003c003c00),
([c6,c5,W4,b0,a0,c0,d6],0x100005d05d0000000005d000005d00),
([c8,c5,l7,b0,a0,c0,d6],0x100006ed06ed000006ed00006ed0003c003c00),
([c8,f9,c9,b0,a0,c0,d6],0x100006ea06ea000006ea003a006ea0003c003c00),
([e6,c5,c9,b0,a0,c0,d6],0x100002ac02ac00002e02ac002c002ac0002c002ac00),
([c8,c5,s2,b0,a0,c0,d6],0x10039002ad02ad000002ad005002ad0005002ad00),
([c8,c5,F0,b0,a0,c0,d6],0x100006ef06ef000006ef002c006ef0003c003c00),
([d3,c5,c9,b0,a0,c0,d6],0x100004df04df000004df003a004df0003a004df00),
([c8,c5,E9,b0,a0,c0,d6],0x10059004fc04fc000004fc005004fc0005004fc00),
([c8,c5,c9,b0,a0,c0,d6],0x10000589058900000589002c005890002c0058900),
([c8,c5,c9,b0,a0,c0,D7],0x1000019ad00000019ad003a0019ad0003c003c00),
([w3,c5,c9,b0,a0,c0,d2],0x10000000002e0198b001f00198b0001f00198b00),
([c8,c5,u9,b0,a0,c0,d2],0x1000078b00000078b000078b0000078b00),
([c8,c5,v1,b0,a0,c0,d2],0x1000000000019a8003a0019a80003a0019a800),
([k0,c5,c9,b0,a0,c0,d2],0x10000000000199f001f00199f0001f00199f00),
([c8,c6,c5,b0,a0,j5,d6],0x10000018fa0000018fa000018fa0003c003c00),
([c8,c6,c5,i9,a0,c0,d6],0x1000059039000002de0000390003c002de00),
([c8,c6,c5,F1,a0,c0,d6],0x100003990390005003990000390003c003c00),
([f6,c5,b0,e3,a0,c0,d2],0x10006a00000002f000002f000002f02b),
([f7,c5,b0,e3,a0,c0,d2],0x10048048000000018d0299000018d0000018d03dd),
([c8,c9,b0,e9,a0,c0,d2],0x100079001e0078800078801e79000790788007903a00788079),
([c5,c9,b0,e3,a0,c0,d2],0x10001f001f006d80006d803dd1f00006d8001f02b006d80),
([c8,c5,b0,a0,E7,c0,d2],0x100004800069001dc00690069001dc0690004801dc0),
([c8,f7,b0,a0,d8,c0,d2],0x1002ed00480001e007e00002ed007e01e0004807e0),
([c8,f7,c5,a0,d9,c0,d2],0x100380048000380018e000018e00380380018e04800),
([f6,c5,b0,a0,c0,d1,d6],0x1000006a005d005d00003c005d000005d03c),
([s0,c5,b0,a0,c0,d1,d6],0x100004804804806ca006ca00005006ca000006ca05),
([c5,c9,b0,a0,c0,d1,d6],0x1000003a004ef04ef04ef00503c0004ef0003c2c03c04ef0),
([r8,c5,b0,a0,c0,d5,d2],0x100006a06a06a006ab06ab00005006ab000006ab05),
([f7,c5,b0,a0,c0,d5,d2],0x1000048004800188018800003f001880000018803f),
([c5,c9,b0,a0,c0,d5,d2],0x100003a02b01f04dc04dc04dc003f0501f004dc0003f1f03f04dc0),
([c7,c6,c5,b0,a0,c0,V7],0x1000002900000290000290003f002900),
([c7,c6,c5,b0,a0,c0,U9],0x100000000001ae900001ae90003f003f00),
([c8,c6,c5,b0,a0,c0,U2],0x100002d02d000002d00002d0003c003c00),
([c8,c6,c5,b0,a0,c0,U5],0x1000018fb00000018fb000018fb0003c003c00),
([g0,c6,c5,b0,a0,c0,B5],0x1000002900000290000290005002900),
([C9,c6,c5,b0,a0,c0,D0],0x100000000005d00005d000005d00),
([C0,c6,c5,b0,a0,c0,C1],0x1000000000018800001880000018800),
([c6,c5,b0,a0,d1,d2,u5],0x10000000000000001b9f000000),
([c6,c5,b0,a0,d1,d6,f3],0x10000000000000001b9e000002c0),
([c6,c5,b0,a0,d5,d2,f3],0x100000001aea00001f00001aea000001f01f),
([c8,e7,c9,b0,a0,c0,i0],0x100007980798000028079800790079800029b0029b00),
([c8,d4,c9,b0,a0,c0,i0],0x100006fa06fa000006fa003a006fa0003b003b00),
([e6,c7,c9,b0,a0,c0,i0],0x1000058b058b000028058b002c90058b000790058b00),
([d3,c7,c9,b0,a0,c0,i0],0x100004eb04eb000004eb004a004eb0003a004eb00),
([c8,w4,c9,b0,a0,c0,d0],0x100006f9000002806f9002c006f90002c006f900),
([c8,e7,j1,b0,a0,c0,d0],0x1001c007990000028079900007990000079900),
([d3,e7,c9,b0,a0,c0,d0],0x100006be000002806be001f006be0001f006be00),
([e6,d4,c9,b0,a0,c0,d0],0x100006f8000002806f8002c006f80002c006f800),
([d3,d4,c9,b0,a0,c0,d0],0x100006ba0000006ba003a006ba0003a006ba00),
([e6,c7,j1,b0,a0,c0,d0],0x1001c0078e0000028078e000078e0000078e00),
([w3,c7,c9,b0,a0,c0,d0],0x100006bd000002806bd001f006bd0001f006bd00),
([c8,l9,c9,b0,a0,c0,d0],0x1000019ae00000019ae003a0019ae0003b003b00),
([l8,c7,c9,b0,a0,c0,d0],0x1000079a00000079a004a0079a0003a0079a00),
([c8,c7,u9,b0,a0,c0,d0],0x1000079d00000079d000079d0000079d00),
([c8,c7,v1,b0,a0,c0,d0],0x100007a80000007a8003a007a80003a007a800),
([c8,k1,c9,b0,a0,c0,d0],0x1000079c00000079c002c0079c0002c0079c00),
([c8,D9,c9,b0,a0,c0,d0],0x1000079f00000079f003a0079f0003a0079f00),
([k0,c7,c9,b0,a0,c0,d0],0x1000079b00000079b001f0079b0001f0079b00),
([D8,c7,c9,b0,a0,c0,d0],0x1000079e00000079e003a0079e0003a0079e00),
([c7,c6,c5,b0,a0,d5,i0],0x1000018ff00000018ff000018ff000003f00),
([c7,c6,C2,b0,a0,d5,d0],0x1000068d00000068d000068d000003f00),
([d4,c6,c5,b0,a0,d5,d0],0x100006aa0000006aa00006aa000006aa00),
([c7,r8,c5,b0,a0,d5,d0],0x100006ae000006a06ae00006ae000006ae00),
([c7,c6,c5,b0,a0,d5,d0],0x100006de0000006de00006de000006de00),
([c7,c6,l5,b0,a0,d5,d0],0x1000069e00000069e000069e0000069e00),
([d3,c7,c9,b0,a0,d5,d0],0x100007f0000007f00007f0030007f00),
([c8,c7,c9,b0,a0,d5,d0],0x100007f0000007f00007f00606060600),
([c7,c6,c9,b0,a0,d5,d0],0x100007f0000007f01f01f01f07f000007f00),
([c7,c5,c9,b0,a0,d5,d0],0x100007f0000007f00303a07f000007f00),
([c8,c6,c5,b0,a0,d6,i0],0x100006ee06ee000006ee00006ee000003c00),
([c8,c6,D1,b0,a0,d6,d0],0x100006980000006980000698000003c00),
([d3,c6,c5,b0,a0,d6,d0],0x100006b90000006b900006b9000006b900),
([c8,s0,c5,b0,a0,d6,d0],0x100006eb000004806eb00006eb000006eb00),
([c8,c6,c5,b0,a0,d6,d0],0x1000078c00000078c000078c0000078c00),
([c8,c6,l6,b0,a0,d6,d0],0x100006e90000006e900006e9000006e900),
([c8,d4,c9,b0,a0,d6,d0],0x100007d0000007d0390007d000007d00),
([c8,c7,c9,b0,a0,d6,d0],0x100007d0000007d01d01d01d07d000007d00),
([c8,c6,c9,b0,a0,d6,d0],0x100007d0000007d02c02c02c07d000007d00),
([c8,c5,c9,b0,a0,d6,d0],0x100007d0000007d003903a07d000007d00),
([c8,c9,b0,e4,a0,c0,d0],0x10002c002c39006ff0006ff02c00006ff002c03a006ff02c),
([c7,c9,b0,e3,a0,c0,d0],0x10001f001f3006db0006db01f00006db001f03a006db01f),
([c7,f6,c5,b0,e3,c0,d7],0x1000029029029060002906a000290606a06a002900),
([c8,f7,c5,b0,e4,c0,d7],0x100002d02d02d01d0002d0480002d01d048048002d00),
([c8,c7,c9,b0,e9,c0,d7],0x100003ee03ee03ee028002803ee028079003ee028028079003ee0280),
([c7,c5,c9,b0,e3,c0,d7],0x100003e803e803e80490003e80601f003e8004901f003e80490),
([c8,c5,c9,b0,e4,c0,d7],0x100003ed03ed03ed02e0003ed01d02c003ed002e02c003ed02e0),
([c8,c5,i4,b0,a0,c0,d7],0x100003ec03ec03ec02e002e03ec01d001d03ec002e002e03ec00),
([c7,c5,i3,b0,a0,c0,d7],0x100003df03df03df049004903df0600603df0049004903df00),
([c8,c7,c5,u6,a0,c0,r7],0x100190300000002c8069c069c00002c802c8069b069b02c8069b),
([c8,c7,c5,u7,a0,c0,r9],0x1001a0300000002c8069c069c0199c0199c02c802c802c800002c8),
([c7,c9,b0,a0,c0,d5,d0],0x100003a003a07f07f07f000501f007f0003f1f03a07f01f),
([d4,c9,b0,a0,c0,d1,d0],0x1000003a03a06cc06cc00003b0006cc0005006cc02c),
([c8,c9,b0,a0,c0,d6,d0],0x100003a0203a07d07d07d000502c007d0003c2c03a07d02c),
([d3,c9,b0,a0,c0,d2,d0],0x100003a03a03a06bb06bb00004a0006bb0005006bb01f),
([c6,c5,b0,a0,d1,d6,d0],0x1003c000006cb006cb0003c03c006cb00503c006cb03c2c),
([c6,c5,b0,a0,d5,d2,d0],0x103f0000006ac06ac00003f03f006ac01f03f05006ac03f1f),
([c7,c9,b0,a0,d1,d0,d7],0x106063a0001b0604fa04fa04fa04fa03a0060003a0003a04fa0),
([c8,c9,b0,a0,d2,d0,d7],0x101d01d3a0001b01d058805880588058803a001d0003a0003a05880),
([c7,c6,c5,b0,e3,a0,c0,E6],0x10000000000000000000000000000),
([c8,c6,c5,b0,e4,a0,c0,E6],0x10000000000000000000000000000),
([f8,c6,c5,b0,e0,a0,c0,i7],0x10001a00000000000001ab000000000000),
([c8,c7,c5,b0,a0,e5,c0,i7],0x1001ab0001a00000000000000000000000),
([c8,c7,c6,b0,a0,d8,c0,i7],0x1000001a00000028c00000000000000000),
([c8,c7,c6,c5,a0,d9,c0,i7],0x1000001a00000028d00000000000000000),
([c8,c7,c5,b0,a0,e5,c0,j5],0x1000003d0000000000069000000000000),
([c8,c7,c5,b0,a0,U6,c0,j5],0x1000003d0000000000069000000000000),
([c8,c7,c6,b0,a0,d8,c0,j5],0x1000003d000000000001e000000000000),
([c8,c7,c6,c5,a0,d9,c0,j5],0x1000003d0000000000038000000000000),
([c8,c7,c6,c5,a0,E1,c0,j5],0x1000003d0000000000038000000000000),
([c8,c7,c5,b0,a0,e5,c0,j6],0x1000001a00000000000000000000000),
([c8,c7,c5,b0,a0,V9,c0,j6],0x1000001a00000000000000000000000),
([c8,c7,c6,b0,a0,d8,c0,j6],0x1000001a00000000000000000000000),
([c8,c7,c6,c5,a0,d9,c0,j6],0x1000001a00000000000000000000000),
([c8,c7,c6,c5,a0,E8,c0,j6],0x1000001a0000000000038000000000000),
([c8,d4,c6,c5,i9,a0,c0,r7],0x10019000000001b9d00000059039006c000000000),
([d3,c7,c6,c5,j0,a0,c0,r9],0x1001a000000003dc0000004a00000003006c000),
([c8,c7,c5,m5,b0,e8,c0,d7],0x1000000000000000000004c00000002a0),
([c8,c7,c5,m6,b0,e8,c0,d7],0x10000000000000000000004c000002a00),
([c8,c7,c6,c5,a0,B6,c0,r7],0x100000300000000000000000000000),
([c8,c7,c6,c5,a0,C5,c0,r9],0x100000300000000000000000000000),
([f8,c6,c5,b0,a0,c0,i7,d7],0x100000301a06e00000000002a00000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b16_P b16_d 900 p.2 b16_d)
noncomputable def b16_D6 : List StD := ([
([c7,c6,F5,g7,a0,c0],0x100004f0004f01bf01b01bf04f01bf0001bf),
([c7,c9,q3,g7,a0,c0],0x100001bf01b007a001c8007a00001bf),
([c8,c6,F6,g7,a0,c0],0x100004b0004b01ed01b01ed04b01ed0001ed),
([c8,e7,j4,g7,a0,c0],0x1005806d05801ec00580001ec0580001ec0),
([e6,c7,j4,g7,a0,c0],0x1005804d05801da00580001da0580001da0),
([c8,c9,q4,g7,a0,c0],0x100001ed01b0078001db007800001ed),
([c8,c5,j4,x5,a0,c0],0x10018c06d018c01ec0018c0001ec018c0001ec0),
([c7,c5,j4,x4,a0,c0],0x1001da04d01da01da001da0001da01da0001da0),
([c8,q4,g7,x2,a0,c0],0x1007801b078059001ed01b01db007801ed01ed00),
([c7,q3,g7,x2,a0,c0],0x1007a01b07a03001bf01b01c8007a01bf01bf00),
([e7,c5,j4,s3,a0,c0],0x1001ec06d00001ec0001ec01ec0001ec0),
([c7,c9,g7,s3,a0,c0],0x1007a01b00007a0007a07a0000),
([e6,c5,j4,s4,a0,c0],0x10018c04d000018c0001da018c0001da0),
([c8,c9,g7,s4,a0,c0],0x1007801b000078000780780000),
([c8,i4,b0,e9,a0,c0],0x10790000018ec000018ec07902aa0018ec0),
([c7,i3,b0,e9,a0,c0],0x10790000018dc000018dc07900018dc0),
([c5,i4,b0,e3,a0,c0],0x101f0000018db000018db01f02990018db0),
([c5,i3,b0,e4,a0,c0],0x102c0000018da000018da02c00018da0),
([d3,c6,c5,v3,d9,c0],0x10068a0001b00068a001b068e0000),
([d4,c6,c5,v2,d9,c0],0x1004cf0004cf0004cf00018ea0000),
([c8,c6,v3,a0,g6,c0],0x1004b01b04b00001b0004b001900),
([c7,c6,v2,a0,g6,c0],0x1004f01b04f00001b0004f0000),
([c8,c6,a0,F2,g6,c0],0x1004b004b004b001b0004b00018eb0),
([c7,c6,a0,E5,g6,c0],0x100004f00001b0004f0001add0),
([d4,c6,a0,k6,g6,c0],0x100004b01b0001b0004b0000),
([d3,c6,a0,k7,g6,c0],0x1004f004f01b019001b0004f0000),
([c7,c9,a0,k6,g6,c0],0x100007a00007a0007a0000),
([c8,c9,a0,k7,g6,c0],0x100380078001b0078000780001b078),
([c8,a0,k7,g6,x3,c0],0x10780780078078007807801b01b0780780001b),
([c7,a0,k6,g6,x3,c0],0x107a07a007a07a007a07a01b01b07a07a0001b),
([c5,i4,b0,a0,c0,d5],0x10029901f068b068b0000068b001f0068b0),
([c5,s2,b0,a0,c0,d1],0x1002aa0018d800000018d8002c0018d80),
([c7,c6,X5,a0,c0,d5],0x1000003000003001ed001ed0),
([c6,c5,b0,a0,d5,k3],0x100004d80000004d80001f01f0),
([c5,c9,b0,a0,d1,w9],0x100000000001ade00001ade0),
([c5,c9,b0,a0,d5,k3],0x100004d8000001f04d800004d80),
([c5,i3,b0,a0,c0,d6],0x1000068f068f0000068f002c0068f0),
([c5,s1,b0,a0,c0,d2],0x1000018ca00000018ca001f0018ca0),
([c6,c5,b0,a0,k2,d6],0x1000000000018de00002c0),
([c5,c9,b0,a0,k2,d6],0x1000000000018de000018de0),
([c5,c9,b0,a0,w8,d2],0x10000000001f01adc00001adc0),
([c8,c6,X6,a0,c0,d6],0x10000590390000039001bf001bf0),
([d3,i4,b0,a0,c0,d0],0x1002aa0018ce00000018ce001f0018ce0),
([c8,s2,b0,a0,c0,d0],0x1002aa003d80000003d8002c003d80),
([d4,i3,b0,a0,c0,d0],0x1000018d900000018d9002c0018d90),
([c7,s1,b0,a0,c0,d0],0x100003cf0000003cf001f003cf0),
([c7,c9,b0,a0,k2,i0],0x1000000000068c000018ee0),
([c7,c9,b0,a0,d5,i0],0x100001b9800000068c00003f0),
([c7,c9,b0,a0,w8,d0],0x1000018cf0000068c018cf000018cf0),
([e7,c9,b0,a0,d5,d0],0x1000018cb000001f018cb000018cb0),
([d4,c9,b0,a0,d5,d0],0x1000018c900000018c9000018c90),
([c7,s1,b0,a0,d5,d0],0x100003cf0000003cf00003cf0),
([c7,E3,b0,a0,d5,d0],0x100001b9900000068c00003f0),
([c7,E2,b0,a0,d5,d0],0x1000018cc00000018cc000018cc0),
([c7,c9,b0,a0,d5,d0],0x1000018dd00000018dd000018dd0),
([c8,c9,b0,a0,k3,i0],0x1000001b9c00004d904d900006990),
([c8,c9,b0,a0,d6,i0],0x100001adf01adf000004d900003c0),
([c8,c9,b0,a0,w9,d0],0x1000018e9000004d9018e9000018e90),
([e6,c9,b0,a0,d6,d0],0x1000018df000002c018df000018df0),
([d3,c9,b0,a0,d6,d0],0x1000018cd00000018cd000018cd0),
([c8,s2,b0,a0,d6,d0],0x100003d80000003d800003d80),
([c8,F0,b0,a0,d6,d0],0x100001b9b0000004d900003c0),
([c8,E9,b0,a0,d6,d0],0x1000018e800000018e8000018e80),
([c8,c9,b0,a0,d6,d0],0x1000018ed00000018ed000018ed0),
([c7,c6,E4,a0,d5,d0],0x1000068d000000300003f0),
([c8,c6,F1,a0,d6,d0],0x100006980000003900003c0),
([c9,b0,a0,d1,d6,d0],0x10000003a01b9a003c000503c002c),
([c9,b0,a0,d5,d2,d0],0x100003a03a001b8f03f00003f05001f),
([f8,c5,b0,a0,e5,c0,i7],0x1001ab0001a0000000000000000),
([f8,c6,b0,a0,d8,c0,i7],0x1000001a00000028c0000000000),
([f8,c6,c5,a0,d9,c0,i7],0x1000001a00000028d0000000000),
([c8,d4,c5,u6,a0,c0,r7],0x10019000000000039000000000),
([d3,c7,c5,u7,a0,c0,r9],0x1001a00000000000000030000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b16_P b16_d 900 p.2 b16_d)
noncomputable def b16_D5 : List StD := ([
([c8,x5,g7,a0,c0],0x1007805907806d0078000),
([c7,x4,g7,a0,c0],0x1007a0307a04d007a000),
([e7,g7,s3,a0,c0],0x1007a06d00007a000),
([c5,x5,s3,a0,c0],0x1001ec05900001ec000),
([e6,g7,s4,a0,c0],0x1007804d000078000),
([c5,x4,s4,a0,c0],0x1001da0300001da000),
([d3,c6,v3,g6,c0],0x10068a0001b0068a000),
([d4,c6,v2,g6,c0],0x1004cf0001b004cf000),
([i4,b0,a0,d5,d0],0x1002aa001ada0000001ada),
([i3,b0,a0,d6,d0],0x100001adb0000001adb)] : List (List Nat × Nat)).map fun p => (p.1, rdS b16_P b16_d 900 p.2 b16_d)
def b16_D4 : List StD := []
theorem b16_I4 : LevelN false b16_T 4 b16_D4 := by intro s h; cases h
theorem b16_C5x0:lv false b16_T b16_t 4 b16_D4 b16_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_I5 : LevelN false b16_T 5 b16_D5 := levelStep b16_B b16_W b16_I4 (chunks 24 b16_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b16_C5x0
  ))
theorem b16_C6x0:lv false b16_T b16_t 5 b16_D5 b16_D6 0:=lF (by decide +kernel)
theorem b16_C6x1:lv false b16_T b16_t 5 b16_D5 b16_D6 1:=lF (by decide +kernel)
theorem b16_C6x2:lv false b16_T b16_t 5 b16_D5 b16_D6 2:=lF (by decide +kernel)
theorem b16_C6x3:lv false b16_T b16_t 5 b16_D5 b16_D6 3:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_I6 : LevelN false b16_T 6 b16_D6 := levelStep b16_B b16_W b16_I5 (chunks 24 b16_D6 4 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b16_C6x0
  · exact b16_C6x1
  · exact b16_C6x2
  · exact b16_C6x3
  ))
theorem b16_C7x0:lv false b16_T b16_t 6 b16_D6 b16_D7 0:=lF (by decide +kernel)
theorem b16_C7x1:lv false b16_T b16_t 6 b16_D6 b16_D7 1:=lF (by decide +kernel)
theorem b16_C7x2:lv false b16_T b16_t 6 b16_D6 b16_D7 2:=lF (by decide +kernel)
theorem b16_C7x3:lv false b16_T b16_t 6 b16_D6 b16_D7 3:=lF (by decide +kernel)
theorem b16_C7x4:lv false b16_T b16_t 6 b16_D6 b16_D7 4:=lF (by decide +kernel)
theorem b16_C7x5:lv false b16_T b16_t 6 b16_D6 b16_D7 5:=lF (by decide +kernel)
theorem b16_C7x6:lv false b16_T b16_t 6 b16_D6 b16_D7 6:=lF (by decide +kernel)
theorem b16_C7x7:lv false b16_T b16_t 6 b16_D6 b16_D7 7:=lF (by decide +kernel)
theorem b16_C7x8:lv false b16_T b16_t 6 b16_D6 b16_D7 8:=lF (by decide +kernel)
theorem b16_C7x9:lv false b16_T b16_t 6 b16_D6 b16_D7 9:=lF (by decide +kernel)
theorem b16_C7x10:lv false b16_T b16_t 6 b16_D6 b16_D7 10:=lF (by decide +kernel)
theorem b16_C7x11:lv false b16_T b16_t 6 b16_D6 b16_D7 11:=lF (by decide +kernel)
theorem b16_C7x12:lv false b16_T b16_t 6 b16_D6 b16_D7 12:=lF (by decide +kernel)
theorem b16_C7x13:lv false b16_T b16_t 6 b16_D6 b16_D7 13:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_I7 : LevelN false b16_T 7 b16_D7 := levelStep b16_B b16_W b16_I6 (chunks 24 b16_D7 14 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b16_C7x0
  · exact b16_C7x1
  · exact b16_C7x2
  · exact b16_C7x3
  · exact b16_C7x4
  · exact b16_C7x5
  · exact b16_C7x6
  · exact b16_C7x7
  · exact b16_C7x8
  · exact b16_C7x9
  · exact b16_C7x10
  · exact b16_C7x11
  · exact b16_C7x12
  · exact b16_C7x13
  ))
theorem b16_C8x0:lv false b16_T b16_t 7 b16_D7 b16_D8 0:=lF (by decide +kernel)
theorem b16_C8x1:lv false b16_T b16_t 7 b16_D7 b16_D8 1:=lF (by decide +kernel)
theorem b16_C8x2:lv false b16_T b16_t 7 b16_D7 b16_D8 2:=lF (by decide +kernel)
theorem b16_C8x3:lv false b16_T b16_t 7 b16_D7 b16_D8 3:=lF (by decide +kernel)
theorem b16_C8x4:lv false b16_T b16_t 7 b16_D7 b16_D8 4:=lF (by decide +kernel)
theorem b16_C8x5:lv false b16_T b16_t 7 b16_D7 b16_D8 5:=lF (by decide +kernel)
theorem b16_C8x6:lv false b16_T b16_t 7 b16_D7 b16_D8 6:=lF (by decide +kernel)
theorem b16_C8x7:lv false b16_T b16_t 7 b16_D7 b16_D8 7:=lF (by decide +kernel)
theorem b16_C8x8:lv false b16_T b16_t 7 b16_D7 b16_D8 8:=lF (by decide +kernel)
theorem b16_C8x9:lv false b16_T b16_t 7 b16_D7 b16_D8 9:=lF (by decide +kernel)
theorem b16_C8x10:lv false b16_T b16_t 7 b16_D7 b16_D8 10:=lF (by decide +kernel)
theorem b16_C8x11:lv false b16_T b16_t 7 b16_D7 b16_D8 11:=lF (by decide +kernel)
theorem b16_C8x12:lv false b16_T b16_t 7 b16_D7 b16_D8 12:=lF (by decide +kernel)
theorem b16_C8x13:lv false b16_T b16_t 7 b16_D7 b16_D8 13:=lF (by decide +kernel)
theorem b16_C8x14:lv false b16_T b16_t 7 b16_D7 b16_D8 14:=lF (by decide +kernel)
theorem b16_C8x15:lv false b16_T b16_t 7 b16_D7 b16_D8 15:=lF (by decide +kernel)
theorem b16_C8x16:lv false b16_T b16_t 7 b16_D7 b16_D8 16:=lF (by decide +kernel)
theorem b16_C8x17:lv false b16_T b16_t 7 b16_D7 b16_D8 17:=lF (by decide +kernel)
theorem b16_C8x18:lv false b16_T b16_t 7 b16_D7 b16_D8 18:=lF (by decide +kernel)
theorem b16_C8x19:lv false b16_T b16_t 7 b16_D7 b16_D8 19:=lF (by decide +kernel)
theorem b16_C8x20:lv false b16_T b16_t 7 b16_D7 b16_D8 20:=lF (by decide +kernel)
theorem b16_C8x21:lv false b16_T b16_t 7 b16_D7 b16_D8 21:=lF (by decide +kernel)
theorem b16_C8x22:lv false b16_T b16_t 7 b16_D7 b16_D8 22:=lF (by decide +kernel)
theorem b16_C8x23:lv false b16_T b16_t 7 b16_D7 b16_D8 23:=lF (by decide +kernel)
theorem b16_C8x24:lv false b16_T b16_t 7 b16_D7 b16_D8 24:=lF (by decide +kernel)
theorem b16_C8x25:lv false b16_T b16_t 7 b16_D7 b16_D8 25:=lF (by decide +kernel)
theorem b16_C8x26:lv false b16_T b16_t 7 b16_D7 b16_D8 26:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_I8 : LevelN false b16_T 8 b16_D8 := levelStep b16_B b16_W b16_I7 (chunks 24 b16_D8 27 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b16_C8x0
  · exact b16_C8x1
  · exact b16_C8x2
  · exact b16_C8x3
  · exact b16_C8x4
  · exact b16_C8x5
  · exact b16_C8x6
  · exact b16_C8x7
  · exact b16_C8x8
  · exact b16_C8x9
  · exact b16_C8x10
  · exact b16_C8x11
  · exact b16_C8x12
  · exact b16_C8x13
  · exact b16_C8x14
  · exact b16_C8x15
  · exact b16_C8x16
  · exact b16_C8x17
  · exact b16_C8x18
  · exact b16_C8x19
  · exact b16_C8x20
  · exact b16_C8x21
  · exact b16_C8x22
  · exact b16_C8x23
  · exact b16_C8x24
  · exact b16_C8x25
  · exact b16_C8x26
  ))
theorem b16_C9x0:lv false b16_T b16_t 8 b16_D8 b16_D9 0:=lF (by decide +kernel)
theorem b16_C9x1:lv false b16_T b16_t 8 b16_D8 b16_D9 1:=lF (by decide +kernel)
theorem b16_C9x2:lv false b16_T b16_t 8 b16_D8 b16_D9 2:=lF (by decide +kernel)
theorem b16_C9x3:lv false b16_T b16_t 8 b16_D8 b16_D9 3:=lF (by decide +kernel)
theorem b16_C9x4:lv false b16_T b16_t 8 b16_D8 b16_D9 4:=lF (by decide +kernel)
theorem b16_C9x5:lv false b16_T b16_t 8 b16_D8 b16_D9 5:=lF (by decide +kernel)
theorem b16_C9x6:lv false b16_T b16_t 8 b16_D8 b16_D9 6:=lF (by decide +kernel)
theorem b16_C9x7:lv false b16_T b16_t 8 b16_D8 b16_D9 7:=lF (by decide +kernel)
theorem b16_C9x8:lv false b16_T b16_t 8 b16_D8 b16_D9 8:=lF (by decide +kernel)
theorem b16_C9x9:lv false b16_T b16_t 8 b16_D8 b16_D9 9:=lF (by decide +kernel)
theorem b16_C9x10:lv false b16_T b16_t 8 b16_D8 b16_D9 10:=lF (by decide +kernel)
theorem b16_C9x11:lv false b16_T b16_t 8 b16_D8 b16_D9 11:=lF (by decide +kernel)
theorem b16_C9x12:lv false b16_T b16_t 8 b16_D8 b16_D9 12:=lF (by decide +kernel)
theorem b16_C9x13:lv false b16_T b16_t 8 b16_D8 b16_D9 13:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_I9 : LevelN false b16_T 9 b16_D9 := levelStep b16_B b16_W b16_I8 (chunks 24 b16_D9 14 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b16_C9x0
  · exact b16_C9x1
  · exact b16_C9x2
  · exact b16_C9x3
  · exact b16_C9x4
  · exact b16_C9x5
  · exact b16_C9x6
  · exact b16_C9x7
  · exact b16_C9x8
  · exact b16_C9x9
  · exact b16_C9x10
  · exact b16_C9x11
  · exact b16_C9x12
  · exact b16_C9x13
  ))
theorem b16_C10x0:lv false b16_T b16_t 9 b16_D9 b16_D10 0:=lF (by decide +kernel)
theorem b16_C10x1:lv false b16_T b16_t 9 b16_D9 b16_D10 1:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_I10 : LevelN false b16_T 10 b16_D10 := levelStep b16_B b16_W b16_I9 (chunks 24 b16_D10 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b16_C10x0
  · exact b16_C10x1
  ))
theorem b16_C11x0:lv false b16_T b16_t 10 b16_D10 b16_D11 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_I11 : LevelN false b16_T 11 b16_D11 := levelStep b16_B b16_W b16_I10 (chunks 24 b16_D11 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b16_C11x0
  ))
theorem b16_L : LowN false b16_R b16_T 12 := lowSearch b16_B b16_I11 (by decide +kernel)

open PEqualNP.MetaComplexity
def gfun (x : Fin 7 → Bool) : Bool := Nat.testBit b16_T (tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5,6]
def graph : Sig := W b16_T
theorem graph_proper : proper graph := (baseOK_ok b16_B).prop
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
  have b := baseOK_ok b16_B
  unfold Repr at out
  have pg : bit 0 graph = false := by
    change bit 0 (W b16_T) = false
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
theorem excludes {u : Bool} {L : Nat} (low : LowN u [0,1,2,3,4,5,6] b16_T L) : ∀ k, k < L → ¬Live u graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
def ffun (x : Fin 7 → Bool) : Bool := (340282366920938463186673427084671451136 : ℕ).testBit (tableIndex x)
def wg : List Gate := [⟨GateOp.and, [0, 1]⟩, ⟨GateOp.and, [7, 2]⟩, ⟨GateOp.or, [8, 3]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.and, [10, 9]⟩, ⟨GateOp.or, [11, 4]⟩, ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.or, [13, 12]⟩, ⟨GateOp.and, [12, 5]⟩, ⟨GateOp.or, [15, 6]⟩, ⟨GateOp.or, [14, 5]⟩, ⟨GateOp.and, [17, 16]⟩]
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
  exact excludes b16_L k (lt_of_le_of_lt (hk.trans le) small) run

theorem sameFn : ∀ x : Fin 7 → Bool, ffun x = gfun x := by decide +kernel
theorem lower (gs : List Gate) (o : ℕ) (hg : FanInTwo ⟨gs, o⟩)
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = ffun x) : 12 ≤ gs.length := by
  by_cases hn : ∃ g ∈ gs, g.op = GateOp.not
  · have hb : 11 ≤ gs.countP (fun q => !isNot q) := by
      obtain ⟨k,hk,run⟩ := physical true ⟨gs, o⟩ hg (by simp) (fun x => (he x).trans (sameFn x))
      by_contra! small
      exact excludes b10_L k (lt_of_le_of_lt hk small) run
    have := bc_lt gs hn
    omega
  · exact mono_low gs o hg (no_nots gs o hg hn) (fun x => (he x).trans (sameFn x))

end PEqualNP.Outside.V_meta_110347__k12

theorem PEqualNP.Outside.V_meta_110347__k12 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463186673427084671451136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463186673427084671451136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  constructor
  · exact ⟨⟨PEqualNP.Outside.V_meta_110347__k12.wg, 18⟩, PEqualNP.Outside.V_meta_110347__k12.wfits, by decide, fun x => PEqualNP.Outside.V_meta_110347__k12.weval x⟩
  · rintro t ⟨C, hfan, hsize, heval⟩
    have hb := PEqualNP.Outside.V_meta_110347__k12.lower C.gates C.output hfan heval
    have hsz : C.size = C.gates.length := rfl
    omega
