import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_96646__k12_aux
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
def mk128 (hi lo : Nat) : Nat := hi * 2^64 + lo
def dup64 (x : Nat) : Nat := mk128 x x
def W (a : Nat) : Sig := BitVec.ofNat 128 a
def full : Nat := mk128 0xffffffffffffffff 0xffffffffffffffff
def xN : Nat → Nat
  | 0 => dup64 0xaaaaaaaaaaaaaaaa
  | 1 => dup64 0xcccccccccccccccc
  | 2 => dup64 0xf0f0f0f0f0f0f0f0
  | 3 => dup64 0xff00ff00ff00ff00
  | 4 => dup64 0xffff0000ffff0000
  | 5 => dup64 0xffffffff00000000
  | _ => mk128 0xffffffffffffffff 0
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
def posOK (T : Nat) (pm : Nat × Nat) : Bool :=
  Nat.blt pm.1 128 && T.testBit pm.1 && Nat.beq pm.2 (Nat.shiftLeft 1 pm.1)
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
theorem full_testBit (n : Nat) : full.testBit n = decide (n < 128) := by
  by_cases h : n < 128
  · have : ∀ r : Fin 128, full.testBit r.val = true := by decide +kernel
    simp [h, this ⟨n, h⟩]
  · have hlt : full < 2 ^ 128 := by decide
    have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt h)))
    simp [h, this]
theorem sepStep_bit {p acc w n : Nat} {ub : Bool} (hn : n < 128)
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
theorem sepStep_le {ub : Bool} {pm acc w : Nat} (ha : acc < 2 ^ 128) : sepStep ub pm acc w < 2 ^ 128 := by
  unfold sepStep
  cases ub
  · cases Nat.beq (Nat.land w pm) 0
    · exact Nat.lt_of_le_of_lt Nat.and_le_left ha
    · exact ha
  · exact Nat.lt_of_le_of_lt Nat.and_le_left ha
theorem sepFold_lt {ub : Bool} {pm : Nat} (l : List Nat) (acc : Nat) (ha : acc < 2 ^ 128) :
    sepFold ub pm acc l < 2 ^ 128 := by
  induction l generalizing acc with
  | nil => exact ha
  | cons w l ih =>
    unfold sepFold
    cases Nat.beq acc 0
    · exact ih _ (sepStep_le ha)
    · exact Nat.two_pow_pos 128
theorem sepFold_bit {ub : Bool} {p n : Nat} (hn : n < 128) (l : List Nat) (acc : Nat)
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
theorem sepAuto_sound {u T posRows k rest a b o ka kb} (hTlt : T < 2 ^ 128)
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
  have hlt_m : sepMask u T rest a b (nb o a b) ka kb (Nat.shiftLeft 1 p) < 2 ^ 128 := by
    unfold sepMask
    have h0 : Nat.xor full T < 2 ^ 128 := Nat.xor_lt_two_pow (by decide) hTlt
    let m0 := sepStep u (Nat.shiftLeft 1 p) (Nat.xor full T) (nb o a b)
    have h1 : m0 < 2 ^ 128 := sepStep_le h0
    let m1 := bif ka then sepStep u (Nat.shiftLeft 1 p) m0 a else m0
    have h2 : m1 < 2 ^ 128 := by cases ka <;> [exact h1; exact sepStep_le h1]
    let m2 := bif kb then sepStep u (Nat.shiftLeft 1 p) m1 b else m1
    have h3 : m2 < 2 ^ 128 := by cases kb <;> [exact h2; exact sepStep_le h2]
    exact sepFold_lt rest m2 h3
  have hn64 : n < 128 := by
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
def sepPair (u : Bool) (T : Nat) (posRows : List (Nat × Nat)) (rest : List Nat) : List (Nat × Nat × Nat) :=
  posRows.filterMap fun pm =>
    let m := sepFold u pm.2 (Nat.xor full T) rest
    bif Nat.beq m 0 then none else some (pm.1, pm.2, m)
def sepFast (u : Bool) (pm m a b z : Nat) (ka kb : Bool) : Bool :=
  let m0 := sepStep u pm m z
  bif Nat.beq m0 0 then false else
    let m1 := bif ka then sepStep u pm m0 a else m0
    bif Nat.beq m1 0 then false else
      let m2 := bif kb then sepStep u pm m1 b else m1
      !(Nat.beq m2 0)
theorem sepFast_sound {u T posRows k rest a b o ka kb} (hTlt : T < 2 ^ 128)
    (hpos : posRows.all (posOK T) = true)
    (h : (sepPair u T posRows rest).any (fun r => sepFast u r.2.1 r.2.2 a b (nb o a b) ka kb) = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨⟨p, pm, m⟩, hmem, hf⟩ := List.any_eq_true.mp h
  simp only [sepPair, List.mem_filterMap] at hmem
  obtain ⟨⟨p', pm'⟩, hp', hfm⟩ := hmem
  cases hm0 : Nat.beq (sepFold u pm' (Nat.xor full T) rest) 0
  · rw [hm0, Bool.cond_false] at hfm
    have heq := Option.some.inj hfm
    have hp_eq : p' = p := (Prod.mk.inj heq).1
    have hpm_eq1 : pm' = pm := (Prod.mk.inj (Prod.mk.inj heq).2).1
    have hm_eq : sepFold u pm' (Nat.xor full T) rest = m := (Prod.mk.inj (Prod.mk.inj heq).2).2
    subst hp_eq; subst hpm_eq1; subst hm_eq
    have hp_ok := List.all_eq_true.mp hpos (p', pm') hp'
    simp only [posOK, Bool.and_eq_true, Nat.blt_eq] at hp_ok
    obtain ⟨⟨hp1, hp2⟩, hpm_eq⟩ := hp_ok
    have hpm_sh := Nat.eq_of_beq_eq_true hpm_eq
    subst hpm_sh
    dsimp only [sepFast] at hf
    cases h0z : Nat.beq (sepStep u (Nat.shiftLeft 1 p') (sepFold u (Nat.shiftLeft 1 p') (Nat.xor full T) rest) (nb o a b)) 0
    · rw [h0z, Bool.cond_false] at hf
      cases h1z : Nat.beq (bif ka then sepStep u (Nat.shiftLeft 1 p') (sepStep u (Nat.shiftLeft 1 p') (sepFold u (Nat.shiftLeft 1 p') (Nat.xor full T) rest) (nb o a b)) a else sepStep u (Nat.shiftLeft 1 p') (sepFold u (Nat.shiftLeft 1 p') (Nat.xor full T) rest) (nb o a b)) 0
      · rw [h1z, Bool.cond_false] at hf
        let mBase := sepFold u (Nat.shiftLeft 1 p') (Nat.xor full T) rest
        let m0 := sepStep u (Nat.shiftLeft 1 p') mBase (nb o a b)
        let m1 := bif ka then sepStep u (Nat.shiftLeft 1 p') m0 a else m0
        let m2 := bif kb then sepStep u (Nat.shiftLeft 1 p') m1 b else m1
        have hnz : m2 ≠ 0 := by intro hz; change !(Nat.beq m2 0) = true at hf; rw [hz, Nat.beq_refl] at hf; exact Bool.noConfusion hf
        have hex : ∃ n, m2.testBit n = true := by
          by_contra hnone; apply hnz; apply Nat.eq_of_testBit_eq; intro n
          rw [Nat.zero_testBit]
          cases hb : m2.testBit n
          · rfl
          · exact False.elim (hnone ⟨n, hb⟩)
        obtain ⟨n, hn_bit⟩ := hex
        have hlt_m : m2 < 2 ^ 128 := by
          have hb0 : Nat.xor full T < 2 ^ 128 := Nat.xor_lt_two_pow (by decide) hTlt
          have hb1 : mBase < 2 ^ 128 := sepFold_lt rest _ hb0
          have hb2 : m0 < 2 ^ 128 := sepStep_le hb1
          have hb3 : m1 < 2 ^ 128 := by cases ka <;> [exact hb2; exact sepStep_le hb2]
          cases kb <;> [exact hb3; exact sepStep_le hb3]
        have hn128 : n < 128 := by
          by_contra hge
          have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt_m (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)))
          rw [this] at hn_bit; exact Bool.noConfusion hn_bit
        have ⟨hm1, hb_ok⟩ : m1.testBit n = true ∧ (!kb || same u (p', n) b) = true := by
          cases kb
          · exact ⟨hn_bit, by simp⟩
          · obtain ⟨h1, h2⟩ := sepStep_bit hn128 hn_bit; exact ⟨h1, by simp [h2]⟩
        have ⟨hm0, ha_ok⟩ : m0.testBit n = true ∧ (!ka || same u (p', n) a) = true := by
          cases ka
          · exact ⟨hm1, by simp⟩
          · obtain ⟨h1, h2⟩ := sepStep_bit hn128 hm1; exact ⟨h1, by simp [h2]⟩
        obtain ⟨hmB, hz_ok⟩ := sepStep_bit hn128 hm0
        obtain ⟨hxt, hrest⟩ := sepFold_bit hn128 rest _ hmB
        rw [tb_xor, full_testBit, decide_eq_true hn128, Bool.true_xor, Bool.not_eq_true'] at hxt
        have hsepOK : sepOK T (p', n) = true := by simp [sepOK, Nat.blt_eq, hp1, hn128, hp2, hxt]
        have hsepEv : sepEval u rest a b (nb o a b) ka kb (p', n) = true := by
          simp [sepEval, hz_ok, ha_ok, hb_ok, hrest]
        exact sep_sound hsepOK hsepEv
      · rw [h1z, Bool.cond_true] at hf; cases hf
    · rw [h0z, Bool.cond_true] at hf; cases hf
  · rw [hm0, Bool.cond_true] at hfm; cases hfm
abbrev PCutV := CutV × Nat × Bool × Bool × Nat × Nat
def prepCuts (u : Bool) (shCuts : List CutV) (rest : List Nat) (a b : Nat) : List PCutV :=
  shCuts.filterMap fun c =>
    bif rest.all (av u c.1 c.2.2.2) then
      some (c, sumc c.1 rest, av u c.1 c.2.2.2 a, av u c.1 c.2.2.2 b, cn c.1 a, cn c.1 b)
    else none
def pCutEval (u : Bool) (k z : Nat) (ka kb : Bool) (pc : PCutV) : Bool :=
  let c := pc.1
  let sr := pc.2.1
  let ava := pc.2.2.1
  let avb := pc.2.2.2.1
  let ca := pc.2.2.2.2.1
  let cb := pc.2.2.2.2.2
  (!ka || ava) && (!kb || avb) &&
  (bif av u c.1 c.2.2.2 z then
    Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 (Nat.add (Nat.add sr (cn c.1 z)) (Nat.add (bif ka then ca else 0) (bif kb then cb else 0))))
  else ava && avb &&
    Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 (Nat.add (Nat.add sr (cn c.1 z)) (Nat.add (bif ka then ca else 0) (bif kb then cb else 0)))))
theorem pCutEval_sound {u k rest a b z ka kb} {shCuts : List CutV}
    (h : (prepCuts u shCuts rest a b).any (pCutEval u k z ka kb) = true) :
    ∃ c ∈ shCuts, cutEval u k rest a b z ka kb c = true := by
  obtain ⟨pc, hmem, hpe⟩ := List.any_eq_true.mp h
  simp only [prepCuts, List.mem_filterMap] at hmem
  obtain ⟨c, hc, hfm⟩ := hmem
  cases hall : rest.all (av u c.1 c.2.2.2)
  · rw [hall, Bool.cond_false] at hfm; cases hfm
  · rw [hall, Bool.cond_true] at hfm
    have heq := Option.some.inj hfm
    subst heq
    refine ⟨c, hc, ?_⟩
    unfold cutEval
    rw [hall, Bool.true_and]
    dsimp only [pCutEval] at hpe
    have hka : keepB u c.1 c.2.2.2 ka a = (!ka || av u c.1 c.2.2.2 a) := by cases ka <;> rfl
    have hkb : keepB u c.1 c.2.2.2 kb b = (!kb || av u c.1 c.2.2.2 b) := by cases kb <;> rfl
    have hca : keepC c.1 ka a = (bif ka then cn c.1 a else 0) := by cases ka <;> rfl
    have hcb : keepC c.1 kb b = (bif kb then cn c.1 b else 0) := by cases kb <;> rfl
    rw [hka, hkb, hca, hcb]
    exact hpe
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
def KWIndep (S : Finset Sig) (T : Sig) (P : Finset Sig) : Prop :=
  ∃ own : Sig → Row → Row → Prop,
    (∀ v p n, own v p n → v ∈ P ∧ bit p v = true ∧ bit n v = false) ∧
    (∀ v w p n, own v p n → own w p n → v = w) ∧
    (∀ v p n p' n', own v p n → own v p' n' → own v p n') ∧
    (∀ v ∈ P, ∀ p n, bit p T = true → bit n T = false →
      bit p v = true → bit n v = false →
      (∀ u ∈ S, u ≠ v → ¬(bit p u = true ∧ bit n u = false)) → own v p n)
def KWCover (m : Nat) (S : Finset Sig) (T : Sig) : Prop :=
  ∃ col : Sig → Fin m, ∀ c : Fin m, KWIndep S T (S.filter fun v => col v = c)
theorem kwIndep_singleton (S : Finset Sig) (T a : Sig) : KWIndep S T {a} := by
  refine ⟨fun v p n => v = a ∧ bit p a = true ∧ bit n a = false, ?_, ?_, ?_, ?_⟩
  · rintro v p n ⟨rfl, hp, hn⟩; exact ⟨by simp, hp, hn⟩
  · rintro v w p n ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · rintro v p n p' n' ⟨rfl, hp, _⟩ ⟨_, _, hn'⟩; exact ⟨rfl, hp, hn'⟩
  · intro v hv p n _ _ hp hn _; rw [Finset.mem_singleton.mp hv] at *; exact ⟨rfl, hp, hn⟩
private lemma mono_bin_no_sep {d : Nat} (d01 : d = 0 ∨ d = 1) {a b : Sig} {p n : Row}
    (ha : ¬(bit p a = true ∧ bit n a = false)) (hb : ¬(bit p b = true ∧ bit n b = false)) :
    ¬(bit p (bin d a b) = true ∧ bit n (bin d a b) = false) := by
  rw [bit_bin, bit_bin]
  rcases d01 with rfl | rfl <;>
    cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
private lemma kwIndep_drop {T a b : Sig} {U P : Finset Sig} {d : Nat} (d01 : d = 0 ∨ d = 1)
    (haP : a ∉ P) (hbP : b ∉ P)
    (h : KWIndep (insert (bin d a b) U) T P) :
    KWIndep (insert a (insert b U)) T P := by
  obtain ⟨own, hval, huniq, hrect, hcov⟩ := h
  refine ⟨own, hval, huniq, hrect, ?_⟩
  intro v hv p n hpT hnT hpv hnv honly
  apply hcov v hv p n hpT hnT hpv hnv
  intro u hu huv
  rcases Finset.mem_insert.mp hu with rfl | huU
  · apply mono_bin_no_sep d01
    · exact honly a (by simp) (fun h => haP (h ▸ hv))
    · exact honly b (by simp) (fun h => hbP (h ▸ hv))
  · exact honly u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huU)) huv
private lemma kwIndep_subset {S P Q : Finset Sig} {T : Sig} (hQP : Q ⊆ P) (h : KWIndep S T P) : KWIndep S T Q := by
  obtain ⟨own, hval, huniq, hrect, hcov⟩ := h
  refine ⟨fun v p n => v ∈ Q ∧ own v p n, ?_, ?_, ?_, ?_⟩
  · rintro v p n ⟨hvQ, ho⟩; exact ⟨hvQ, (hval v p n ho).2⟩
  · rintro v w p n ⟨_, ho1⟩ ⟨_, ho2⟩; exact huniq v w p n ho1 ho2
  · rintro v p n p' n' ⟨hvQ, ho1⟩ ⟨_, ho2⟩; exact ⟨hvQ, hrect v p n p' n' ho1 ho2⟩
  · intro v hvQ p n hpT hnT hpv hnv honly; exact ⟨hvQ, hcov v (hQP hvQ) p n hpT hnT hpv hnv honly⟩
private lemma kwIndep_fork2 {T a b : Sig} {U P' : Finset Sig} {d k : Nat} (d01 : d = 0 ∨ d = 1)
    (hab : a ≠ b) (haU : a ∉ U) (hbU : b ∉ U)
    (hP' : P' ⊆ insert (bin d a b) U) (hzP' : bin d a b ∈ P')
    (tail : Live false T k (insert (bin d a b) U))
    (h : KWIndep (insert (bin d a b) U) T P') :
    KWIndep (insert a (insert b U)) T (insert a (insert b (P'.erase (bin d a b)))) := by
  classical
  obtain ⟨own', hval', huniq', hrect', hcov'⟩ := h
  have hPU : P'.erase (bin d a b) ⊆ U := by
    intro v hv; obtain ⟨hnz, hvP⟩ := Finset.mem_erase.mp hv
    exact (Finset.mem_insert.mp (hP' hvP)).resolve_left hnz
  let pick : Row → Row → Sig := fun p n => if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)
  have pick_not : ∀ p n, pick p n ∉ P'.erase (bin d a b) := by
    intro p n hm; have := hPU hm; simp only [pick] at this
    split at this <;> split at this <;> contradiction
  let own : Sig → Row → Row → Prop := fun v p n =>
    (v ∈ P'.erase (bin d a b) ∧ own' v p n) ∨ (own' (bin d a b) p n ∧ v = pick p n)
  refine ⟨own, ?_, ?_, ?_, ?_⟩
  · intro v p n ho
    rcases ho with ⟨hv, ho⟩ | ⟨ho, rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv), (hval' v p n ho).2⟩
    · obtain ⟨_, hpz, hnz⟩ := hval' (bin d a b) p n ho
      rw [bit_bin] at hpz hnz
      refine ⟨by simp only [pick]; split <;> split <;> simp, ?_⟩
      simp only [pick]
      rcases d01 with rfl | rfl <;>
        cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;>
        simp [pa, na, pb, nb'] at hpz hnz ⊢
  · intro v w p n h1 h2
    rcases h1 with ⟨hv, ho1⟩ | ⟨ho1, rfl⟩ <;> rcases h2 with ⟨hw, ho2⟩ | ⟨ho2, rfl⟩
    · exact huniq' v w p n ho1 ho2
    · exact absurd (huniq' v (bin d a b) p n ho1 ho2 ▸ hv) (Finset.notMem_erase (bin d a b) P')
    · exact absurd (huniq' (bin d a b) w p n ho1 ho2 ▸ hw) (Finset.notMem_erase (bin d a b) P')
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨hv, ho1⟩ | ⟨ho1, e1⟩ <;> rcases h2 with ⟨hw, ho2⟩ | ⟨ho2, e2⟩
    · exact Or.inl ⟨hv, hrect' v p n p' n' ho1 ho2⟩
    · exact absurd (e2 ▸ hv) (pick_not p' n')
    · exact absurd (e1 ▸ hw) (pick_not p n)
    · refine Or.inr ⟨hrect' (bin d a b) p n p' n' ho1 ho2, ?_⟩
      simp only [pick] at e1 e2 ⊢
      by_cases hd0 : d = 0
      · rw [if_pos hd0] at e2 ⊢; exact e2
      · rw [if_neg hd0] at e1 ⊢; exact e1
  · intro v hv p n hpT hnT hpv hnv honly
    rcases Finset.mem_insert.mp hv with hva | hv1
    · subst v; have hnoU : ∀ u ∈ U, ¬(bit p u = true ∧ bit n u = false) := fun u hu =>
        honly u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)) (fun h => haU (h ▸ hu))
      obtain ⟨w, hw, hpw, hnw⟩ := mono_row_difference tail rfl hpT hnT
      have hwz : w = bin d a b := (Finset.mem_insert.mp hw).resolve_right (fun hu => hnoU w hu ⟨hpw, hnw⟩)
      subst hwz
      have hoz : own' (bin d a b) p n := hcov' (bin d a b) hzP' p n hpT hnT hpw hnw
        (fun u hu huz => hnoU u ((Finset.mem_insert.mp hu).resolve_left huz))
      refine Or.inr ⟨hoz, ?_⟩
      simp only [pick]; rcases d01 with rfl | rfl <;> simp [hpv, hnv]
    · rcases Finset.mem_insert.mp hv1 with hvb | hv2
      · subst v; have hnoU : ∀ u ∈ U, ¬(bit p u = true ∧ bit n u = false) := fun u hu =>
          honly u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)) (fun h => hbU (h ▸ hu))
        have hnoa : ¬(bit p a = true ∧ bit n a = false) := honly a (by simp) hab
        obtain ⟨w, hw, hpw, hnw⟩ := mono_row_difference tail rfl hpT hnT
        have hwz : w = bin d a b := (Finset.mem_insert.mp hw).resolve_right (fun hu => hnoU w hu ⟨hpw, hnw⟩)
        subst hwz
        have hoz : own' (bin d a b) p n := hcov' (bin d a b) hzP' p n hpT hnT hpw hnw
          (fun u hu huz => hnoU u ((Finset.mem_insert.mp hu).resolve_left huz))
        refine Or.inr ⟨hoz, ?_⟩
        rw [bit_bin] at hpw hnw
        simp only [pick]
        rcases d01 with rfl | rfl <;>
          cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;>
          simp [pa, na, pb, nb'] at hpw hnw hnoa ⊢
      · refine Or.inl ⟨hv2, ?_⟩
        have hvU : v ∈ U := hPU hv2
        apply hcov' v (Finset.mem_of_mem_erase hv2) p n hpT hnT hpv hnv
        intro u hu huv
        rcases Finset.mem_insert.mp hu with rfl | huU
        · exact mono_bin_no_sep d01 (honly a (by simp) (fun h => haU (h ▸ hvU))) (honly b (by simp) (fun h => hbU (h ▸ hvU)))
        · exact honly u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huU)) huv
private lemma kwIndep_fork1 {T a b : Sig} {U P' : Finset Sig} {d k : Nat} (d01 : d = 0 ∨ d = 1)
    (hab : a ≠ b) (hbU : b ∉ U)
    (hP' : P' ⊆ insert (bin d a b) U) (hzP' : bin d a b ∈ P')
    (tail : Live false T k (insert (bin d a b) U))
    (h : KWIndep (insert (bin d a b) U) T P') :
    KWIndep (insert a (insert b U)) T (insert b ((P'.erase (bin d a b)).erase a)) := by
  classical
  obtain ⟨own', hval', huniq', hrect', hcov'⟩ := h
  let Q := (P'.erase (bin d a b)).erase a
  have hQU : Q ⊆ U := by
    intro v hv
    obtain ⟨hnz, hvP⟩ := Finset.mem_erase.mp (Finset.mem_of_mem_erase hv)
    exact (Finset.mem_insert.mp (hP' hvP)).resolve_left hnz
  have hbQ : b ∉ Q := fun hb => hbU (hQU hb)
  let pickB : Row → Row → Prop := fun p n => if d = 0 then bit n a = true else bit p a = false
  let own : Sig → Row → Row → Prop := fun v p n =>
    (v ∈ Q ∧ own' v p n) ∨ (own' (bin d a b) p n ∧ v = b ∧ pickB p n)
  refine ⟨own, ?_, ?_, ?_, ?_⟩
  · intro v p n ho
    rcases ho with ⟨hv, ho⟩ | ⟨ho, hveq, hpb⟩
    · exact ⟨Finset.mem_insert_of_mem hv, (hval' v p n ho).2⟩
    · subst v
      obtain ⟨_, hpz, hnz⟩ := hval' (bin d a b) p n ho
      rw [bit_bin] at hpz hnz
      refine ⟨Finset.mem_insert_self _ _, ?_⟩
      simp only [pickB] at hpb
      rcases d01 with h0 | h1
      · rw [h0] at hpz hnz hpb
        cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;>
          simp [pa, na, pb, nb'] at hpz hnz hpb ⊢
      · rw [h1] at hpz hnz hpb
        cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;>
          simp [pa, na, pb, nb'] at hpz hnz hpb ⊢
  · intro v w p n h1 h2
    rcases h1 with ⟨hv, ho1⟩ | ⟨ho1, hv, _⟩ <;> rcases h2 with ⟨hw, ho2⟩ | ⟨ho2, hw, _⟩
    · exact huniq' v w p n ho1 ho2
    · have hv' : v ∈ P'.erase (bin d a b) := Finset.mem_of_mem_erase hv
      rw [huniq' v (bin d a b) p n ho1 ho2] at hv'; exact absurd hv' (Finset.notMem_erase (bin d a b) P')
    · have hw' : w ∈ P'.erase (bin d a b) := Finset.mem_of_mem_erase hw
      rw [←huniq' (bin d a b) w p n ho1 ho2] at hw'; exact absurd hw' (Finset.notMem_erase (bin d a b) P')
    · rw [hv, hw]
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨hv, ho1⟩ | ⟨ho1, e1, hpb1⟩ <;> rcases h2 with ⟨hw, ho2⟩ | ⟨ho2, e2, hpb2⟩
    · exact Or.inl ⟨hv, hrect' v p n p' n' ho1 ho2⟩
    · exact absurd (e2 ▸ hv) hbQ
    · exact absurd (e1 ▸ hw) hbQ
    · refine Or.inr ⟨hrect' (bin d a b) p n p' n' ho1 ho2, e1, ?_⟩
      simp only [pickB] at hpb1 hpb2 ⊢
      by_cases hd0 : d = 0
      · rw [if_pos hd0] at hpb2 ⊢; exact hpb2
      · rw [if_neg hd0] at hpb1 ⊢; exact hpb1
  · intro v hv p n hpT hnT hpv hnv honly
    rcases Finset.mem_insert.mp hv with hvb | hvQ
    · subst v; have hnoU : ∀ u ∈ U, ¬(bit p u = true ∧ bit n u = false) := fun u hu =>
        honly u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)) (fun h => hbU (h ▸ hu))
      have hnoa : ¬(bit p a = true ∧ bit n a = false) := honly a (by simp) hab
      obtain ⟨w, hw, hpw, hnw⟩ := mono_row_difference tail rfl hpT hnT
      have hwz : w = bin d a b := (Finset.mem_insert.mp hw).resolve_right (fun hu => hnoU w hu ⟨hpw, hnw⟩)
      subst hwz
      have hoz : own' (bin d a b) p n := hcov' (bin d a b) hzP' p n hpT hnT hpw hnw
        (fun u hu huz => hnoU u ((Finset.mem_insert.mp hu).resolve_left huz))
      refine Or.inr ⟨hoz, rfl, ?_⟩
      rw [bit_bin] at hpw hnw
      simp only [pickB]
      rcases d01 with rfl | rfl <;>
        cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;>
        simp [pa, na, pb, nb'] at hpw hnw hnoa ⊢
    · refine Or.inl ⟨hvQ, ?_⟩
      have hvU : v ∈ U := hQU hvQ
      have hva : v ≠ a := (Finset.mem_erase.mp hvQ).1
      apply hcov' v (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hvQ)) p n hpT hnT hpv hnv
      intro u hu huv
      rcases Finset.mem_insert.mp hu with rfl | huU
      · exact mono_bin_no_sep d01 (honly a (by simp) hva.symm) (honly b (by simp) (fun h => hbU (h ▸ hvU)))
      · exact honly u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huU)) huv
theorem kwCover_live {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) :
    KWCover (k + 2 - S.card) S T := by
  classical
  induction run using Live.ind with
  | stop hp =>
    refine ⟨fun _ => ⟨0, by simp⟩, fun c => ?_⟩
    have hc0 : c.val = 0 := by have := c.isLt; simp at this; omega
    have hfilt : ({T} : Finset Sig).filter (fun _ => (⟨0, by simp⟩ : Fin (0 + 2 - ({T} : Finset Sig).card)) = c) = {T} := by
      ext v; simp [Fin.ext_iff, hc0]
    rw [hfilt]; exact kwIndep_singleton {T} T T
  | @binary k U a b d hd ha hb hab hfresh tail ih =>
    have hzU : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have d01 : d = 0 ∨ d = 1 := by rcases hd with h | ⟨h, _⟩; omega; exact Bool.noConfusion h
    have hcard' : (insert (bin d a b) U).card = U.card + 1 := Finset.card_insert_of_notMem hzU
    have hsz : (insert (bin d a b) U).card ≤ k + 1 := live_size tail
    obtain ⟨col', hcol'⟩ := ih
    have hm'_eq : k + 2 - (insert (bin d a b) U).card = k + 1 - U.card := by omega
    by_cases haU : a ∈ U <;> by_cases hbU : b ∈ U
    · have hS : insert a (insert b U) = U := by rw [Finset.insert_eq_of_mem hbU, Finset.insert_eq_of_mem haU]
      have hcardS : (insert a (insert b U)).card = U.card := by rw [hS]
      let col : Sig → Fin ((k + 1) + 2 - (insert a (insert b U)).card) := fun v =>
        if v = a then ⟨k + 2 - (insert (bin d a b) U).card, by omega⟩
        else if v = b then ⟨k + 2 - (insert (bin d a b) U).card + 1, by omega⟩
        else ⟨(col' v).val, by have := (col' v).isLt; omega⟩
      refine ⟨col, fun c => ?_⟩
      by_cases hca : c.val = k + 2 - (insert (bin d a b) U).card
      · have hfilt : (insert a (insert b U)).filter (fun v => col v = c) = {a} := by
          ext v; simp only [Finset.mem_filter, Finset.mem_singleton, col, Fin.ext_iff, hca]
          constructor
          · rintro ⟨_, hv⟩; split_ifs at hv with h1 h2
            · exact h1
            · dsimp at hv; omega
            · dsimp at hv; have := (col' v).isLt; omega
          · rintro rfl; simp
        rw [hfilt]; exact kwIndep_singleton _ T a
      · by_cases hcb : c.val = k + 2 - (insert (bin d a b) U).card + 1
        · have hfilt : (insert a (insert b U)).filter (fun v => col v = c) = {b} := by
            ext v; simp only [Finset.mem_filter, Finset.mem_singleton, col, Fin.ext_iff, hcb]
            constructor
            · rintro ⟨_, hv⟩; split_ifs at hv with h1 h2
              · dsimp at hv; omega
              · exact h2
              · dsimp at hv; have := (col' v).isLt; omega
            · rintro rfl; simp [hab.symm]
          rw [hfilt]; exact kwIndep_singleton _ T b
        · have hclt : c.val < k + 2 - (insert (bin d a b) U).card := by have := c.isLt; omega
          let c' : Fin (k + 2 - (insert (bin d a b) U).card) := ⟨c.val, hclt⟩
          let P := (insert a (insert b U)).filter (fun v => col v = c)
          have hPsub : P ⊆ (insert (bin d a b) U).filter (fun v => col' v = c') := by
            intro v hv; simp only [P, Finset.mem_filter, col, Fin.ext_iff, c'] at hv ⊢
            obtain ⟨hvS, hvcol⟩ := hv
            have hva : v ≠ a := by rintro rfl; simp at hvcol; exact hca hvcol.symm
            have hvb : v ≠ b := by rintro rfl; simp [hab.symm] at hvcol; exact hcb hvcol.symm
            simp only [hva, hvb, ↓reduceIte] at hvcol
            exact ⟨Finset.mem_insert_of_mem (hS ▸ hvS), hvcol⟩
          have haP : a ∉ P := by intro hm; simp only [P, Finset.mem_filter, col, ↓reduceIte, Fin.ext_iff] at hm; exact hca hm.2.symm
          have hbP : b ∉ P := by intro hm; simp only [P, Finset.mem_filter, col, hab.symm, ↓reduceIte, Fin.ext_iff] at hm; exact hcb hm.2.symm
          exact kwIndep_drop d01 haP hbP (kwIndep_subset hPsub (hcol' c'))
    · have hcardS : (insert a (insert b U)).card = U.card + 1 := by
        rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem haU), Finset.card_insert_of_notMem hbU]
      let col : Sig → Fin ((k + 1) + 2 - (insert a (insert b U)).card) := fun v =>
        if v = a then ⟨k + 2 - (insert (bin d a b) U).card, by omega⟩
        else if v = b then ⟨(col' (bin d a b)).val, by have := (col' (bin d a b)).isLt; omega⟩
        else ⟨(col' v).val, by have := (col' v).isLt; omega⟩
      refine ⟨col, fun c => ?_⟩
      by_cases hca : c.val = k + 2 - (insert (bin d a b) U).card
      · have hfilt : (insert a (insert b U)).filter (fun v => col v = c) = {a} := by
          ext v; simp only [Finset.mem_filter, Finset.mem_singleton, col, Fin.ext_iff, hca]
          constructor
          · rintro ⟨_, hv⟩; split_ifs at hv with h1 h2
            · exact h1
            · dsimp at hv; have := (col' (bin d a b)).isLt; omega
            · dsimp at hv; have := (col' v).isLt; omega
          · rintro rfl; simp
        rw [hfilt]; exact kwIndep_singleton _ T a
      · have hclt : c.val < k + 2 - (insert (bin d a b) U).card := by have := c.isLt; omega
        let c' : Fin (k + 2 - (insert (bin d a b) U).card) := ⟨c.val, hclt⟩
        by_cases hcz : col' (bin d a b) = c'
        · have hczv : (col' (bin d a b)).val = c.val := Fin.ext_iff.mp hcz
          have hfilt : (insert a (insert b U)).filter (fun v => col v = c) =
              insert b ((((insert (bin d a b) U).filter (fun v => col' v = c')).erase (bin d a b)).erase a) := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase, col, Fin.ext_iff, c']
            constructor
            · rintro ⟨hvS, hvcol⟩
              by_cases hva : v = a
              · subst hva; simp at hvcol; exact absurd hvcol.symm hca
              · by_cases hvb : v = b
                · exact Or.inl hvb
                · simp only [hva, hvb, ↓reduceIte] at hvcol
                  have hvU : v ∈ U := by rcases hvS with rfl | rfl | h; exact absurd rfl hva; exact absurd rfl hvb; exact h
                  exact Or.inr ⟨hva, fun h => hzU (h ▸ hvU), Or.inr hvU, hvcol⟩
            · rintro (rfl | ⟨hva, hvz, hv', hvcol⟩)
              · exact ⟨Or.inr (Or.inl rfl), by simp [hab.symm, hczv]⟩
              · have hvU : v ∈ U := hv'.resolve_left hvz
                have hvb : v ≠ b := fun h => hbU (h ▸ hvU)
                exact ⟨Or.inr (Or.inr hvU), by simp [hva, hvb, hvcol]⟩
          rw [hfilt]
          exact kwIndep_fork1 d01 hab hbU (Finset.filter_subset _ _) (Finset.mem_filter.mpr ⟨by simp, hcz⟩) tail (hcol' c')
        · let P := (insert a (insert b U)).filter (fun v => col v = c)
          have hPsub : P ⊆ (insert (bin d a b) U).filter (fun v => col' v = c') := by
            intro v hv; simp only [P, Finset.mem_filter, col, Fin.ext_iff, c'] at hv ⊢
            obtain ⟨hvS, hvcol⟩ := hv
            have hva : v ≠ a := by rintro rfl; simp at hvcol; exact hca hvcol.symm
            have hvb : v ≠ b := by rintro rfl; simp [hab.symm] at hvcol; exact hcz (Fin.ext hvcol)
            simp only [hva, hvb, ↓reduceIte] at hvcol
            have hvU : v ∈ U := by rcases Finset.mem_insert.mp hvS with rfl | h; exact absurd rfl hva; exact (Finset.mem_insert.mp h).resolve_left hvb
            exact ⟨Finset.mem_insert_of_mem hvU, hvcol⟩
          have haP : a ∉ P := by intro hm; simp only [P, Finset.mem_filter, col, ↓reduceIte, Fin.ext_iff] at hm; exact hca hm.2.symm
          have hbP : b ∉ P := by intro hm; simp only [P, Finset.mem_filter, col, hab.symm, ↓reduceIte, Fin.ext_iff] at hm; exact hcz (Fin.ext hm.2)
          exact kwIndep_drop d01 haP hbP (kwIndep_subset hPsub (hcol' c'))
    · have hcomm : bin d a b = bin d b a := by rcases d01 with rfl | rfl <;> simp [bin, BitVec.and_comm, BitVec.or_comm]
      have hcardS : (insert a (insert b U)).card = U.card + 1 := by
        rw [Finset.insert_eq_of_mem hbU, Finset.card_insert_of_notMem haU]
      let col : Sig → Fin ((k + 1) + 2 - (insert a (insert b U)).card) := fun v =>
        if v = b then ⟨k + 2 - (insert (bin d a b) U).card, by omega⟩
        else if v = a then ⟨(col' (bin d a b)).val, by have := (col' (bin d a b)).isLt; omega⟩
        else ⟨(col' v).val, by have := (col' v).isLt; omega⟩
      refine ⟨col, fun c => ?_⟩
      by_cases hcb : c.val = k + 2 - (insert (bin d a b) U).card
      · have hfilt : (insert a (insert b U)).filter (fun v => col v = c) = {b} := by
          ext v; simp only [Finset.mem_filter, Finset.mem_singleton, col, Fin.ext_iff, hcb]
          constructor
          · rintro ⟨_, hv⟩; split_ifs at hv with h1 h2
            · exact h1
            · dsimp at hv; have := (col' (bin d a b)).isLt; omega
            · dsimp at hv; have := (col' v).isLt; omega
          · rintro rfl; simp
        rw [hfilt]; exact kwIndep_singleton _ T b
      · have hclt : c.val < k + 2 - (insert (bin d a b) U).card := by have := c.isLt; omega
        let c' : Fin (k + 2 - (insert (bin d a b) U).card) := ⟨c.val, hclt⟩
        by_cases hcz : col' (bin d a b) = c'
        · have hczv : (col' (bin d a b)).val = c.val := Fin.ext_iff.mp hcz
          have hfilt : (insert a (insert b U)).filter (fun v => col v = c) =
              insert a ((((insert (bin d a b) U).filter (fun v => col' v = c')).erase (bin d a b)).erase b) := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase, col, Fin.ext_iff, c']
            constructor
            · rintro ⟨hvS, hvcol⟩
              by_cases hvb : v = b
              · subst hvb; simp at hvcol; exact absurd hvcol.symm hcb
              · by_cases hva : v = a
                · exact Or.inl hva
                · simp only [hvb, hva, ↓reduceIte] at hvcol
                  have hvU : v ∈ U := by rcases hvS with rfl | rfl | h; exact absurd rfl hva; exact absurd rfl hvb; exact h
                  exact Or.inr ⟨hvb, fun h => hzU (h ▸ hvU), Or.inr hvU, hvcol⟩
            · rintro (rfl | ⟨hvb, hvz, hv', hvcol⟩)
              · exact ⟨Or.inl rfl, by simp [hab, hczv]⟩
              · have hvU : v ∈ U := hv'.resolve_left hvz
                have hva : v ≠ a := fun h => haU (h ▸ hvU)
                exact ⟨Or.inr (Or.inr hvU), by simp [hvb, hva, hvcol]⟩
          rw [hfilt, Finset.insert_comm a b U]
          have hmem' : bin d b a ∈ (insert (bin d b a) U).filter (fun v => col' v = c') := by
            rw [←hcomm]; exact Finset.mem_filter.mpr ⟨by simp, hcz⟩
          have htail' : Live false T k (insert (bin d b a) U) := by rw [←hcomm]; exact tail
          have hcc' : KWIndep (insert (bin d b a) U) T ((insert (bin d b a) U).filter (fun v => col' v = c')) := by
            rw [←hcomm]; exact hcol' c'
          have h1 := kwIndep_fork1 d01 hab.symm haU (Finset.filter_subset _ _) hmem' htail' hcc'
          rw [←hcomm] at h1; exact h1
        · let P := (insert a (insert b U)).filter (fun v => col v = c)
          have hPsub : P ⊆ (insert (bin d a b) U).filter (fun v => col' v = c') := by
            intro v hv; simp only [P, Finset.mem_filter, col, Fin.ext_iff, c'] at hv ⊢
            obtain ⟨hvS, hvcol⟩ := hv
            have hvb : v ≠ b := by rintro rfl; simp at hvcol; exact hcb hvcol.symm
            have hva : v ≠ a := by rintro rfl; simp [hab] at hvcol; exact hcz (Fin.ext hvcol)
            simp only [hvb, hva, ↓reduceIte] at hvcol
            have hvU : v ∈ U := by rcases Finset.mem_insert.mp hvS with rfl | h; exact absurd rfl hva; exact (Finset.mem_insert.mp h).resolve_left hvb
            exact ⟨Finset.mem_insert_of_mem hvU, hvcol⟩
          have hbP : b ∉ P := by intro hm; simp only [P, Finset.mem_filter, col, ↓reduceIte, Fin.ext_iff] at hm; exact hcb hm.2.symm
          have haP : a ∉ P := by intro hm; simp only [P, Finset.mem_filter, col, hab, ↓reduceIte, Fin.ext_iff] at hm; exact hcz (Fin.ext hm.2)
          exact kwIndep_drop d01 haP hbP (kwIndep_subset hPsub (hcol' c'))
    · have hcardS : (insert a (insert b U)).card = U.card + 2 := by
        rw [Finset.card_insert_of_notMem (by simp [hab, haU]), Finset.card_insert_of_notMem hbU]
      let col : Sig → Fin ((k + 1) + 2 - (insert a (insert b U)).card) := fun v =>
        if v = a ∨ v = b then ⟨(col' (bin d a b)).val, by have := (col' (bin d a b)).isLt; omega⟩
        else ⟨(col' v).val, by have := (col' v).isLt; omega⟩
      refine ⟨col, fun c => ?_⟩
      let c' : Fin (k + 2 - (insert (bin d a b) U).card) := ⟨c.val, by have := c.isLt; omega⟩
      by_cases hcz : col' (bin d a b) = c'
      · have hczv : (col' (bin d a b)).val = c.val := Fin.ext_iff.mp hcz
        have hfilt : (insert a (insert b U)).filter (fun v => col v = c) =
            insert a (insert b (((insert (bin d a b) U).filter (fun v => col' v = c')).erase (bin d a b))) := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase, col, Fin.ext_iff, c']
          constructor
          · rintro ⟨hvS, hvcol⟩
            by_cases hva : v = a
            · exact Or.inl hva
            · by_cases hvb : v = b
              · exact Or.inr (Or.inl hvb)
              · simp only [hva, hvb, or_self, ↓reduceIte] at hvcol
                have hvU : v ∈ U := by rcases hvS with rfl | rfl | h; exact absurd rfl hva; exact absurd rfl hvb; exact h
                exact Or.inr (Or.inr ⟨fun h => hzU (h ▸ hvU), Or.inr hvU, hvcol⟩)
          · rintro (rfl | rfl | ⟨hvz, hv', hvcol⟩)
            · exact ⟨Or.inl rfl, by simp [hczv]⟩
            · exact ⟨Or.inr (Or.inl rfl), by simp [hczv]⟩
            · have hvU : v ∈ U := hv'.resolve_left hvz
              have hva : v ≠ a := fun h => haU (h ▸ hvU)
              have hvb : v ≠ b := fun h => hbU (h ▸ hvU)
              exact ⟨Or.inr (Or.inr hvU), by simp [hva, hvb, hvcol]⟩
        rw [hfilt]
        exact kwIndep_fork2 d01 hab haU hbU (Finset.filter_subset _ _) (Finset.mem_filter.mpr ⟨by simp, hcz⟩) tail (hcol' c')
      · let P := (insert a (insert b U)).filter (fun v => col v = c)
        have haP : a ∉ P := by intro hm; simp only [P, Finset.mem_filter, col, true_or, ↓reduceIte, Fin.ext_iff] at hm; exact hcz (Fin.ext hm.2)
        have hbP : b ∉ P := by intro hm; simp only [P, Finset.mem_filter, col, or_true, ↓reduceIte, Fin.ext_iff] at hm; exact hcz (Fin.ext hm.2)
        have hPU : P ⊆ U := by
          intro v hv; have hvS := (Finset.mem_filter.mp hv).1
          exact ((Finset.mem_insert.mp hvS).resolve_left (fun h => haP (h ▸ hv)) |> Finset.mem_insert.mp).resolve_left (fun h => hbP (h ▸ hv))
        have hPsub : P ⊆ (insert (bin d a b) U).filter (fun v => col' v = c') := by
          intro v hv
          have hvU := hPU hv
          have hva : v ≠ a := fun h => haU (h ▸ hvU)
          have hvb : v ≠ b := fun h => hbU (h ▸ hvU)
          have hvcol := (Finset.mem_filter.mp hv).2
          simp only [col, hva, hvb, or_self, ↓reduceIte, Fin.ext_iff] at hvcol
          exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hvU, Fin.ext hvcol⟩
        exact kwIndep_drop d01 haP hbP (kwIndep_subset hPsub (hcol' c'))
def kwEdgeF (l : List Nat) (q : KwD) : Option (Nat × Nat) :=
  let a := findW l q.1 q.2.2.1
  let b := findW l q.1 q.2.2.2.2.1
  bif only l q.1 q.2.2.1 a && only l q.2.2.2.1 q.2.1 a &&
      only l q.1 q.2.2.2.2.1 b && only l q.2.2.2.2.2 q.2.1 b && !(Nat.beq a b) then
    some (a, b)
  else none
private lemma only_in_live {l : List Nat} {T k p n a : Nat}
    (run : Live false (W T) k (l.map W).toFinset)
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 128) (hn : n < 128), W a ∈ (l.map W).toFinset ∧
      bit ⟨p, hp⟩ (W a) = true ∧ bit ⟨n, hn⟩ (W a) = false ∧
      ∀ u ∈ (l.map W).toFinset, u ≠ W a → ¬(bit ⟨p, hp⟩ u = true ∧ bit ⟨n, hn⟩ u = false) := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  obtain ⟨v, hv, hpv, hnv⟩ := mono_row_difference run rfl (r := ⟨p, hp⟩) (s := ⟨n, hn⟩)
    (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  rw [bit_W] at hpv hnv
  have hxa : x = a := by
    rcases hl x hx with (h | h) | h
    · rw [h] at hpv; exact Bool.noConfusion hpv
    · rw [h] at hnv; exact Bool.noConfusion hnv
    · exact Nat.eq_of_beq_eq_true h
  subst hxa
  refine ⟨hp, hn, hv, by rw [bit_W]; exact hpv, by rw [bit_W]; exact hnv, ?_⟩
  intro u hu hne ⟨hpu, hnu⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
  rw [bit_W] at hpu hnu
  rcases hl y hy with (h | h) | h
  · rw [h] at hpu; exact Bool.noConfusion hpu
  · rw [h] at hnu; exact Bool.noConfusion hnu
  · exact hne (by rw [Nat.eq_of_beq_eq_true h])
private lemma kwEdgeF_diff {T k m : Nat} {l : List Nat} (lt : ∀ x ∈ l, x < 2^128)
    (run : Live false (W T) k (l.map W).toFinset)
    {col : Sig → Fin m} (hcol : ∀ c : Fin m, KWIndep (l.map W).toFinset (W T) ((l.map W).toFinset.filter fun v => col v = c))
    {q : KwD} (hT : kwOK T q = true) {a b : Nat} (he : kwEdgeF l q = some (a, b)) :
    col (W a) ≠ col (W b) := by
  simp only [kwOK, Bool.and_eq_true, Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  dsimp only [kwEdgeF] at he
  cases hchk : (only l q.1 q.2.2.1 (findW l q.1 q.2.2.1) && only l q.2.2.2.1 q.2.1 (findW l q.1 q.2.2.1) &&
      only l q.1 q.2.2.2.2.1 (findW l q.1 q.2.2.2.2.1) && only l q.2.2.2.2.2 q.2.1 (findW l q.1 q.2.2.2.2.1) &&
      !(Nat.beq (findW l q.1 q.2.2.1) (findW l q.1 q.2.2.2.2.1)))
  · rw [hchk, Bool.cond_false] at he; cases he
  · rw [hchk, Bool.cond_true] at he
    have ha_eq : a = findW l q.1 q.2.2.1 := (Prod.mk.inj (Option.some.inj he)).1.symm
    have hb_eq : b = findW l q.1 q.2.2.2.2.1 := (Prod.mk.inj (Option.some.inj he)).2.symm
    subst ha_eq; subst hb_eq
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hne⟩ := hchk
    obtain ⟨hp, hna, haM, hpa1, hna1, ho1⟩ := only_in_live run h1 t1 t5
    obtain ⟨hpa, hn, _, hpa2, hna2, ho2⟩ := only_in_live run h2 t2 t4
    obtain ⟨_, hnb, hbM, hpb1, hnb1, ho3⟩ := only_in_live run h3 t1 t6
    obtain ⟨hpb, _, _, hpb2, hnb2, ho4⟩ := only_in_live run h4 t3 t4
    intro hceq
    let c := col (W (findW l q.1 q.2.2.1))
    obtain ⟨own, _, huniq, hrect, hcov⟩ := hcol c
    have haP : W (findW l q.1 q.2.2.1) ∈ (l.map W).toFinset.filter (fun v => col v = c) := Finset.mem_filter.mpr ⟨haM, rfl⟩
    have hbP : W (findW l q.1 q.2.2.2.2.1) ∈ (l.map W).toFinset.filter (fun v => col v = c) := Finset.mem_filter.mpr ⟨hbM, hceq.symm⟩
    have oa1 := hcov _ haP ⟨q.1, hp⟩ ⟨q.2.2.1, hna⟩ (by rw [bit_W]; exact t1) (by rw [bit_W]; exact t5) hpa1 hna1 ho1
    have oa2 := hcov _ haP ⟨q.2.2.2.1, hpa⟩ ⟨q.2.1, hn⟩ (by rw [bit_W]; exact t2) (by rw [bit_W]; exact t4) hpa2 hna2 ho2
    have oa := hrect _ _ _ _ _ oa1 oa2
    have ob1 := hcov _ hbP ⟨q.1, hp⟩ ⟨q.2.2.2.2.1, hnb⟩ (by rw [bit_W]; exact t1) (by rw [bit_W]; exact t6) hpb1 hnb1 ho3
    have ob2 := hcov _ hbP ⟨q.2.2.2.2.2, hpb⟩ ⟨q.2.1, hn⟩ (by rw [bit_W]; exact t3) (by rw [bit_W]; exact t4) hpb2 hnb2 ho4
    have ob := hrect _ _ _ _ _ ob1 ob2
    have hW := huniq _ _ _ _ oa ob
    have fw : ∀ p n, findW l p n < 2^128 := by
      intro p n; unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 128
      | some x => exact lt x (List.mem_of_find?_eq_some hf)
    have heq := W_inj (fw _ _) (fw _ _) hW
    rw [heq, Nat.beq_refl] at hne; exact Bool.noConfusion hne
def kwK3 (kwAt : Nat → KwD) (l : List Nat) (e0 e1 e2 : Nat) : Bool :=
  match kwEdgeF l (kwAt e0), kwEdgeF l (kwAt e1), kwEdgeF l (kwAt e2) with
  | some (a, b), some (b', c), some (c', a') =>
    Nat.beq b b' && Nat.beq c c' && Nat.beq a a'
  | _, _, _ => false
theorem kwK3_sound {T k : Nat} {kwAt : Nat → KwD} {l : List Nat}
    (nd : (l.map W).Nodup) (size : l.length = k) (lt : ∀ x ∈ l, x < 2^128)
    {e0 e1 e2 : Nat} (h0 : kwOK T (kwAt e0) = true) (h1 : kwOK T (kwAt e1) = true) (h2 : kwOK T (kwAt e2) = true)
    (h : kwK3 kwAt l e0 e1 e2 = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have hcard : (l.map W).toFinset.card = k := by rw [List.toFinset_card_of_nodup nd, List.length_map, size]
  have hle : k' + 2 - (l.map W).toFinset.card ≤ 2 := by omega
  obtain ⟨col, hcol⟩ := kwCover_live run
  unfold kwK3 at h
  cases r0 : kwEdgeF l (kwAt e0) with
  | none => rw [r0] at h; cases h
  | some p0 =>
    cases r1 : kwEdgeF l (kwAt e1) with
    | none => rw [r0, r1] at h; cases h
    | some p1 =>
      cases r2 : kwEdgeF l (kwAt e2) with
      | none => rw [r0, r1, r2] at h; cases h
      | some p2 =>
        rw [r0, r1, r2] at h
        simp only [Bool.and_eq_true] at h
        have d0 := kwEdgeF_diff lt run hcol h0 r0
        have d1 := kwEdgeF_diff lt run hcol h1 r1
        have d2 := kwEdgeF_diff lt run hcol h2 r2
        rw [←Nat.eq_of_beq_eq_true h.1.1] at d1
        rw [←Nat.eq_of_beq_eq_true h.1.2, ←Nat.eq_of_beq_eq_true h.2] at d2
        have c0 := (col (W p0.1)).isLt; have c1 := (col (W p0.2)).isLt; have c2 := (col (W p1.2)).isLt
        have n0 : (col (W p0.1)).val ≠ (col (W p0.2)).val := fun e => d0 (Fin.ext e)
        have n1 : (col (W p0.2)).val ≠ (col (W p1.2)).val := fun e => d1 (Fin.ext e)
        have n2 : (col (W p1.2)).val ≠ (col (W p0.1)).val := fun e => d2 (Fin.ext e)
        omega
def kwK4 (kwAt : Nat → KwD) (l : List Nat) (e0 e1 e2 e3 e4 e5 : Nat) : Bool :=
  match kwEdgeF l (kwAt e0), kwEdgeF l (kwAt e1), kwEdgeF l (kwAt e2),
        kwEdgeF l (kwAt e3), kwEdgeF l (kwAt e4), kwEdgeF l (kwAt e5) with
  | some (a, b), some (a1, c), some (a2, d), some (b1, c1), some (b2, d1), some (c2, d2) =>
    Nat.beq a a1 && Nat.beq a a2 && Nat.beq b b1 && Nat.beq b b2 && Nat.beq c c1 && Nat.beq c c2 && Nat.beq d d1 && Nat.beq d d2
  | _, _, _, _, _, _ => false
theorem kwK4_sound {T k : Nat} {kwAt : Nat → KwD} {l : List Nat}
    (nd : (l.map W).Nodup) (size : l.length + 1 = k) (lt : ∀ x ∈ l, x < 2^128)
    {e0 e1 e2 e3 e4 e5 : Nat}
    (h0 : kwOK T (kwAt e0) = true) (h1 : kwOK T (kwAt e1) = true) (h2 : kwOK T (kwAt e2) = true)
    (h3 : kwOK T (kwAt e3) = true) (h4 : kwOK T (kwAt e4) = true) (h5 : kwOK T (kwAt e5) = true)
    (h : kwK4 kwAt l e0 e1 e2 e3 e4 e5 = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have hcard : (l.map W).toFinset.card + 1 = k := by rw [List.toFinset_card_of_nodup nd, List.length_map, size]
  have hle : k' + 2 - (l.map W).toFinset.card ≤ 3 := by omega
  obtain ⟨col, hcol⟩ := kwCover_live run
  unfold kwK4 at h
  cases r0 : kwEdgeF l (kwAt e0) with
  | none => rw [r0] at h; cases h
  | some p0 =>
  cases r1 : kwEdgeF l (kwAt e1) with
  | none => rw [r0, r1] at h; cases h
  | some p1 =>
  cases r2 : kwEdgeF l (kwAt e2) with
  | none => rw [r0, r1, r2] at h; cases h
  | some p2 =>
  cases r3 : kwEdgeF l (kwAt e3) with
  | none => rw [r0, r1, r2, r3] at h; cases h
  | some p3 =>
  cases r4 : kwEdgeF l (kwAt e4) with
  | none => rw [r0, r1, r2, r3, r4] at h; cases h
  | some p4 =>
  cases r5 : kwEdgeF l (kwAt e5) with
  | none => rw [r0, r1, r2, r3, r4, r5] at h; cases h
  | some p5 =>
    rw [r0, r1, r2, r3, r4, r5] at h
    simp only [Bool.and_eq_true] at h
    have d0 := kwEdgeF_diff lt run hcol h0 r0
    have d1 := kwEdgeF_diff lt run hcol h1 r1
    have d2 := kwEdgeF_diff lt run hcol h2 r2
    have d3 := kwEdgeF_diff lt run hcol h3 r3
    have d4 := kwEdgeF_diff lt run hcol h4 r4
    have d5 := kwEdgeF_diff lt run hcol h5 r5
    rw [←Nat.eq_of_beq_eq_true h.1.1.1.1.1.1.1] at d1
    rw [←Nat.eq_of_beq_eq_true h.1.1.1.1.1.1.2] at d2
    rw [←Nat.eq_of_beq_eq_true h.1.1.1.1.1.2, ←Nat.eq_of_beq_eq_true h.1.1.1.2] at d3
    rw [←Nat.eq_of_beq_eq_true h.1.1.1.1.2, ←Nat.eq_of_beq_eq_true h.1.2] at d4
    rw [←Nat.eq_of_beq_eq_true h.1.1.2, ←Nat.eq_of_beq_eq_true h.2] at d5
    have ca := (col (W p0.1)).isLt; have cb := (col (W p0.2)).isLt
    have cc := (col (W p1.2)).isLt; have cd := (col (W p2.2)).isLt
    have nab : (col (W p0.1)).val ≠ (col (W p0.2)).val := fun e => d0 (Fin.ext e)
    have nac : (col (W p0.1)).val ≠ (col (W p1.2)).val := fun e => d1 (Fin.ext e)
    have nad : (col (W p0.1)).val ≠ (col (W p2.2)).val := fun e => d2 (Fin.ext e)
    have nbc : (col (W p0.2)).val ≠ (col (W p1.2)).val := fun e => d3 (Fin.ext e)
    have nbd : (col (W p0.2)).val ≠ (col (W p2.2)).val := fun e => d4 (Fin.ext e)
    have ncd : (col (W p1.2)).val ≠ (col (W p2.2)).val := fun e => d5 (Fin.ext e)
    omega
def KWOwnU (S : Finset Sig) (T : Sig) (pol : Sig → Bool) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = pol v ∧ bit n v = !(pol v)) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
def KWRoomsU (S : Finset Sig) (T : Sig) : Prop :=
  ∃ pol owns, KWOwnU S T pol owns
def uPolA (d : Nat) (pz : Bool) : Bool := if d = 3 then !pz else pz
def uPolB (d : Nat) (pz : Bool) : Bool := if d = 2 then !pz else pz
def uPickA (d : Nat) (pz : Bool) (a : Sig) (p n : Row) : Prop :=
  if d = 0 then (if pz then bit n a = false else bit p a = false)
  else if d = 1 then (if pz then bit p a = true else bit n a = true)
  else if d = 2 then (if pz then bit n a = false else bit p a = false)
  else (if pz then bit n a = true else bit p a = true)
private lemma uPickA_valid {d : Nat} (hd : d < 4) (pz : Bool) (a b : Sig) (p n : Row)
    (hpz : bit p (bin d a b) = pz) (hnz : bit n (bin d a b) = !pz) :
    (uPickA d pz a p n → bit p a = uPolA d pz ∧ bit n a = !(uPolA d pz)) ∧
    (¬uPickA d pz a p n → bit p b = uPolB d pz ∧ bit n b = !(uPolB d pz)) := by
  rw [bit_bin] at hpz hnz
  have h4 : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases h4 with rfl | rfl | rfl | rfl <;>
    cases pz <;> cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;>
    simp [uPickA, uPolA, uPolB, pa, na, pb, nb'] at hpz hnz ⊢
private lemma uPickA_rect {d : Nat} (pz : Bool) (a : Sig) (p n p' n' : Row) :
    (uPickA d pz a p n → uPickA d pz a p' n' → uPickA d pz a p n') ∧
    (¬uPickA d pz a p n → ¬uPickA d pz a p' n' → ¬uPickA d pz a p n') := by
  unfold uPickA
  split_ifs <;> exact ⟨fun h1 h2 => by assumption, fun h1 h2 => by assumption⟩
theorem kwLeafU (T : Sig) : KWRoomsU {T} T := by
  refine ⟨fun _ => true, fun v p n => v = T ∧ bit p T = true ∧ bit n T = false, ?_, ?_, ?_, ?_⟩
  · intro p n hp hn; exact ⟨T, rfl, hp, hn⟩
  · rintro v p n ⟨rfl, hp, hn⟩; exact ⟨by simp, hp, hn⟩
  · rintro v w p n ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · rintro v p n p' n' ⟨rfl, hp, _⟩ ⟨_, _, hn'⟩; exact ⟨rfl, hp, hn'⟩
theorem kwForkU {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : d < 4)
    (hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U) (hz : bin d a b ∉ U)
    (H : KWRoomsU (insert (bin d a b) U) T) : KWRoomsU (insert a (insert b U)) T := by
  classical
  obtain ⟨pol', own', htot', hval', huniq', hrect'⟩ := H
  let z := bin d a b
  let pz := pol' z
  let pol : Sig → Bool := fun v => if v = a then uPolA d pz else if v = b then uPolB d pz else pol' v
  let own : Sig → Row → Row → Prop := fun v p n =>
    (v ∈ U ∧ own' v p n) ∨
    (own' z p n ∧ ((v = a ∧ uPickA d pz a p n) ∨ (v = b ∧ ¬uPickA d pz a p n)))
  refine ⟨pol, own, ?_, ?_, ?_, ?_⟩
  · intro p n hp hn
    obtain ⟨v, hv⟩ := htot' p n hp hn
    rcases Finset.mem_insert.mp (hval' v p n hv).1 with rfl | hvU
    · by_cases hpa : uPickA d pz a p n
      · exact ⟨a, Or.inr ⟨hv, Or.inl ⟨rfl, hpa⟩⟩⟩
      · exact ⟨b, Or.inr ⟨hv, Or.inr ⟨rfl, hpa⟩⟩⟩
    · exact ⟨v, Or.inl ⟨hvU, hv⟩⟩
  · intro v p n ho
    rcases ho with ⟨hvU, ho⟩ | ⟨ho, ⟨hveq, hpa⟩ | ⟨hveq, hpa⟩⟩
    · have hva : v ≠ a := fun h => ha (h ▸ hvU)
      have hvb : v ≠ b := fun h => hb (h ▸ hvU)
      obtain ⟨_, hpv, hnv⟩ := hval' v p n ho
      exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvU), by simp [pol, hva, hvb, hpv, hnv]⟩
    · subst v
      obtain ⟨_, hpz, hnz⟩ := hval' z p n ho
      have hv := (uPickA_valid hd pz a b p n hpz hnz).1 hpa
      exact ⟨by simp, by simp [pol, hv.1, hv.2]⟩
    · subst v
      obtain ⟨_, hpz, hnz⟩ := hval' z p n ho
      have hv := (uPickA_valid hd pz a b p n hpz hnz).2 hpa
      exact ⟨by simp, by simp [pol, hab.symm, hv.1, hv.2]⟩
  · intro v w p n h1 h2
    rcases h1 with ⟨hvU, ho1⟩ | ⟨ho1, ⟨hv, hpa1⟩ | ⟨hv, hpa1⟩⟩ <;>
      rcases h2 with ⟨hwU, ho2⟩ | ⟨ho2, ⟨hw, hpa2⟩ | ⟨hw, hpa2⟩⟩
    · exact huniq' v w p n ho1 ho2
    · have e := huniq' v z p n ho1 ho2; rw [e] at hvU; exact absurd hvU hz
    · have e := huniq' v z p n ho1 ho2; rw [e] at hvU; exact absurd hvU hz
    · have e := huniq' z w p n ho1 ho2; rw [←e] at hwU; exact absurd hwU hz
    · rw [hv, hw]
    · exact absurd hpa1 hpa2
    · have e := huniq' z w p n ho1 ho2; rw [←e] at hwU; exact absurd hwU hz
    · exact absurd hpa2 hpa1
    · rw [hv, hw]
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨hvU, ho1⟩ | ⟨ho1, ⟨e1, hpa1⟩ | ⟨e1, hpa1⟩⟩ <;>
      rcases h2 with ⟨hwU, ho2⟩ | ⟨ho2, ⟨e2, hpa2⟩ | ⟨e2, hpa2⟩⟩
    · exact Or.inl ⟨hvU, hrect' v p n p' n' ho1 ho2⟩
    · exact absurd (e2 ▸ hvU) ha
    · exact absurd (e2 ▸ hvU) hb
    · exact absurd (e1 ▸ hwU) ha
    · exact Or.inr ⟨hrect' z p n p' n' ho1 ho2, Or.inl ⟨e1, (uPickA_rect pz a p n p' n').1 hpa1 hpa2⟩⟩
    · exact absurd (e1.symm.trans e2) hab
    · exact absurd (e1 ▸ hwU) hb
    · exact absurd (e1.symm.trans e2) hab.symm
    · exact Or.inr ⟨hrect' z p n p' n' ho1 ho2, Or.inr ⟨e1, (uPickA_rect pz a p n p' n').2 hpa1 hpa2⟩⟩
theorem kwTightU {T : Sig} {k : Nat} {S : Finset Sig} (run : Live true T k S) (tight : S.card = k + 1) :
    KWRoomsU S T := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, _⟩ := run
    exact kwLeafU T
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfresh, tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by intro h; rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight; omega
    have hb : b ∉ U := by intro h; rw [Finset.insert_eq_of_mem h] at tight le1; omega
    have eq : (insert (bin d a b) U).card = k + 1 := by rw [Finset.card_insert_of_notMem fresh]; omega
    have hd4 : d < 4 := by rcases hd with h | ⟨_, h⟩ <;> omega
    exact kwForkU hd4 hab ha hb fresh (ih tail eq)
def KWSplitU (S : Finset Sig) (T : Sig) : Prop :=
  ∃ (A : Finset Sig) (g : Sig), A ⊆ S ∧ KWRoomsU A g ∧
    ∃ (pol0 : Sig → Bool) (own0 : Sig → Row → Row → Prop),
      (∀ v p n, own0 v p n → v ∈ S \ A ∧ bit p v = pol0 v ∧ bit n v = !(pol0 v)) ∧
      (∀ v w p n, own0 v p n → own0 w p n → v = w) ∧
      (∀ v p n p' n', own0 v p n → own0 v p' n' → own0 v p n') ∧
      (∀ p n, bit p T = true → bit n T = false → (∃ v, own0 v p n) ∨ bit p g ≠ bit n g)
private lemma kwSplitU_keep {T a b : Sig} {U : Finset Sig} {d : Nat} (hd : d < 4)
    (hab : a ≠ b) (haU : a ∈ U) (hbU : b ∉ U) (hzU : bin d a b ∉ U)
    (H : KWRoomsU (insert (bin d a b) U) T) : KWSplitU (insert a (insert b U)) T := by
  classical
  obtain ⟨pol', own', htot', hval', huniq', hrect'⟩ := H
  let z := bin d a b
  let pz := pol' z
  have hS : insert a (insert b U) = insert b U := Finset.insert_eq_of_mem (Finset.mem_insert_of_mem haU)
  refine ⟨{a}, a, by simp, kwLeafU a, fun v => if v = b then uPolB d pz else pol' v,
    fun v p n => (v ∈ U.erase a ∧ own' v p n) ∨ (own' z p n ∧ v = b ∧ ¬uPickA d pz a p n), ?_, ?_, ?_, ?_⟩
  · intro v p n ho
    rcases ho with ⟨hv, ho⟩ | ⟨ho, hveq, hnb⟩
    · obtain ⟨hva, hvU⟩ := Finset.mem_erase.mp hv
      have hvb : v ≠ b := fun h => hbU (h ▸ hvU)
      obtain ⟨_, hpv, hnv⟩ := hval' v p n ho
      exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvU), by simp [hva]⟩, by simp [hvb, hpv, hnv]⟩
    · subst v
      obtain ⟨_, hpz, hnz⟩ := hval' z p n ho
      have hv := (uPickA_valid hd pz a b p n hpz hnz).2 hnb
      exact ⟨Finset.mem_sdiff.mpr ⟨by simp, by simp [hab.symm]⟩, by simp [hv.1, hv.2]⟩
  · intro v w p n h1 h2
    rcases h1 with ⟨hv, ho1⟩ | ⟨ho1, hv, _⟩ <;> rcases h2 with ⟨hw, ho2⟩ | ⟨ho2, hw, _⟩
    · exact huniq' v w p n ho1 ho2
    · have hvU : v ∈ U := Finset.mem_of_mem_erase hv; rw [huniq' v z p n ho1 ho2] at hvU; exact absurd hvU hzU
    · have hwU : w ∈ U := Finset.mem_of_mem_erase hw; rw [←huniq' z w p n ho1 ho2] at hwU; exact absurd hwU hzU
    · rw [hv, hw]
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨hv, ho1⟩ | ⟨ho1, rfl, hnb1⟩ <;> rcases h2 with ⟨hw, ho2⟩ | ⟨ho2, e2, hnb2⟩
    · exact Or.inl ⟨hv, hrect' v p n p' n' ho1 ho2⟩
    · exact absurd (e2 ▸ Finset.mem_of_mem_erase hv) hbU
    · exact absurd (Finset.mem_of_mem_erase hw) hbU
    · exact Or.inr ⟨hrect' z p n p' n' ho1 ho2, rfl, (uPickA_rect pz a p n p' n').2 hnb1 hnb2⟩
  · intro p n hpT hnT
    obtain ⟨v, hv⟩ := htot' p n hpT hnT
    rcases Finset.mem_insert.mp (hval' v p n hv).1 with rfl | hvU
    · by_cases hpa : uPickA d pz a p n
      · right; obtain ⟨_, hpz, hnz⟩ := hval' z p n hv
        have ha1 := (uPickA_valid hd pz a b p n hpz hnz).1 hpa
        rw [ha1.1, ha1.2]; cases uPolA d pz <;> simp
      · left; exact ⟨b, Or.inr ⟨hv, rfl, hpa⟩⟩
    · by_cases hva : v = a
      · subst hva; right; obtain ⟨_, hpv, hnv⟩ := hval' v p n hv
        rw [hpv, hnv]; cases pol' v <;> simp
      · left; exact ⟨v, Or.inl ⟨Finset.mem_erase.mpr ⟨hva, hvU⟩, hv⟩⟩
theorem kwSplitU_live {T : Sig} {k : Nat} {S : Finset Sig} (run : Live true T k S) (hcard : S.card = k) :
    KWSplitU S T := by
  classical
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, _⟩ := run
    simp at hcard
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfresh, tail⟩ := run
    have hzU : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have hd4 : d < 4 := by rcases hd with h | ⟨_, h⟩ <;> omega
    have hcard' : (insert (bin d a b) U).card = U.card + 1 := Finset.card_insert_of_notMem hzU
    have li := live_size tail
    by_cases haU : a ∈ U
    · by_cases hbU : b ∈ U
      · rw [Finset.insert_eq_of_mem hbU, Finset.insert_eq_of_mem haU] at hcard; omega
      · rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem haU), Finset.card_insert_of_notMem hbU] at hcard
        exact kwSplitU_keep hd4 hab haU hbU hzU (kwTightU tail (by omega))
    · by_cases hbU : b ∈ U
      · rw [Finset.insert_eq_of_mem hbU, Finset.card_insert_of_notMem haU] at hcard
        have hfl := flip_flip hd
        have hfl4 : flipOp d < 4 := by rcases hfl.1 with h | ⟨_, h⟩ <;> omega
        have hbf : bin d a b = bin (flipOp d) b a := bin_flip hd a b
        have hzU' : bin (flipOp d) b a ∉ U := by rw [←hbf]; exact hzU
        have htail' : Live true T k (insert (bin (flipOp d) b a) U) := by rw [←hbf]; exact tail
        have hcard'' : (insert (bin (flipOp d) b a) U).card = k + 1 := by rw [←hbf]; omega
        rw [Finset.insert_comm a b U]
        exact kwSplitU_keep hfl4 hab.symm hbU haU hzU' (kwTightU htail' hcard'')
      · rw [Finset.card_insert_of_notMem (by simp [hab, haU]), Finset.card_insert_of_notMem hbU] at hcard
        obtain ⟨A, g, hAS', hAg, pol0, own0, hval0, huniq0, hrect0, hcov0⟩ := ih tail (by omega)
        set z := bin d a b
        by_cases hzA : z ∈ A
        · let A' := insert a (insert b (A.erase z))
          have hAEU : A.erase z ⊆ U := by
            intro v hv; obtain ⟨hvz, hvA⟩ := Finset.mem_erase.mp hv
            exact (Finset.mem_insert.mp (hAS' hvA)).resolve_left hvz
          have hAeq : insert z (A.erase z) = A := Finset.insert_erase hzA
          have hAg0 : KWRoomsU (insert (bin d a b) (A.erase z)) g := by change KWRoomsU (insert z (A.erase z)) g; rw [hAeq]; exact hAg
          have hAg' : KWRoomsU A' g := kwForkU hd4 hab (fun h => haU (hAEU h)) (fun h => hbU (hAEU h))
            (Finset.notMem_erase z A) hAg0
          have hsdiff : insert a (insert b U) \ A' = insert z U \ A := by
            ext v; simp only [A', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
            constructor
            · rintro ⟨rfl | rfl | hvU, hva, hvb, hvA⟩
              · exact absurd rfl hva
              · exact absurd rfl hvb
              · exact ⟨Or.inr hvU, fun h => hvA ⟨fun e => hzU (e ▸ hvU), h⟩⟩
            · rintro ⟨rfl | hvU, hvA⟩
              · exact absurd hzA hvA
              · exact ⟨Or.inr (Or.inr hvU), fun e => haU (e ▸ hvU), fun e => hbU (e ▸ hvU), fun h => hvA h.2⟩
          refine ⟨A', g, ?_, hAg', pol0, own0, ?_, huniq0, hrect0, hcov0⟩
          · intro v hv; rcases Finset.mem_insert.mp hv with rfl | hv1; simp
            rcases Finset.mem_insert.mp hv1 with rfl | hv2; simp
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hAEU hv2))
          · intro v p n ho; rw [hsdiff]; exact hval0 v p n ho
        · have hAU : A ⊆ U := fun v hv => (Finset.mem_insert.mp (hAS' hv)).resolve_left (fun e => hzA (e ▸ hv))
          have haA : a ∉ A := fun h => haU (hAU h)
          have hbA : b ∉ A := fun h => hbU (hAU h)
          let pz := pol0 z
          let pol : Sig → Bool := fun v => if v = a then uPolA d pz else if v = b then uPolB d pz else pol0 v
          let own : Sig → Row → Row → Prop := fun v p n =>
            (v ∈ U \ A ∧ own0 v p n) ∨
            (own0 z p n ∧ ((v = a ∧ uPickA d pz a p n) ∨ (v = b ∧ ¬uPickA d pz a p n)))
          refine ⟨A, g, fun v hv => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hAU hv)), hAg,
            pol, own, ?_, ?_, ?_, ?_⟩
          · intro v p n ho
            rcases ho with ⟨hvUA, ho⟩ | ⟨ho, ⟨hveq, hpa⟩ | ⟨hveq, hpa⟩⟩
            · obtain ⟨hvU, hvA⟩ := Finset.mem_sdiff.mp hvUA
              have hva : v ≠ a := fun h => haU (h ▸ hvU)
              have hvb : v ≠ b := fun h => hbU (h ▸ hvU)
              obtain ⟨_, hpv, hnv⟩ := hval0 v p n ho
              exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvU), hvA⟩, by simp [pol, hva, hvb, hpv, hnv]⟩
            · subst v
              obtain ⟨_, hpz, hnz⟩ := hval0 z p n ho
              have hv := (uPickA_valid hd4 pz a b p n hpz hnz).1 hpa
              exact ⟨Finset.mem_sdiff.mpr ⟨by simp, haA⟩, by simp [pol, hv.1, hv.2]⟩
            · subst v
              obtain ⟨_, hpz, hnz⟩ := hval0 z p n ho
              have hv := (uPickA_valid hd4 pz a b p n hpz hnz).2 hpa
              exact ⟨Finset.mem_sdiff.mpr ⟨by simp, hbA⟩, by simp [pol, hab.symm, hv.1, hv.2]⟩
          · intro v w p n h1 h2
            rcases h1 with ⟨hv, ho1⟩ | ⟨ho1, ⟨hv, hpa1⟩ | ⟨hv, hpa1⟩⟩ <;>
              rcases h2 with ⟨hw, ho2⟩ | ⟨ho2, ⟨hw, hpa2⟩ | ⟨hw, hpa2⟩⟩
            · exact huniq0 v w p n ho1 ho2
            · have hvU : v ∈ U := (Finset.mem_sdiff.mp hv).1; rw [huniq0 v z p n ho1 ho2] at hvU; exact absurd hvU hzU
            · have hvU : v ∈ U := (Finset.mem_sdiff.mp hv).1; rw [huniq0 v z p n ho1 ho2] at hvU; exact absurd hvU hzU
            · have hwU : w ∈ U := (Finset.mem_sdiff.mp hw).1; rw [←huniq0 z w p n ho1 ho2] at hwU; exact absurd hwU hzU
            · rw [hv, hw]
            · exact absurd hpa1 hpa2
            · have hwU : w ∈ U := (Finset.mem_sdiff.mp hw).1; rw [←huniq0 z w p n ho1 ho2] at hwU; exact absurd hwU hzU
            · exact absurd hpa2 hpa1
            · rw [hv, hw]
          · intro v p n p' n' h1 h2
            rcases h1 with ⟨hv, ho1⟩ | ⟨ho1, ⟨e1, hpa1⟩ | ⟨e1, hpa1⟩⟩ <;>
              rcases h2 with ⟨hw, ho2⟩ | ⟨ho2, ⟨e2, hpa2⟩ | ⟨e2, hpa2⟩⟩
            · exact Or.inl ⟨hv, hrect0 v p n p' n' ho1 ho2⟩
            · exact absurd (e2 ▸ (Finset.mem_sdiff.mp hv).1) haU
            · exact absurd (e2 ▸ (Finset.mem_sdiff.mp hv).1) hbU
            · exact absurd (e1 ▸ (Finset.mem_sdiff.mp hw).1) haU
            · exact Or.inr ⟨hrect0 z p n p' n' ho1 ho2, Or.inl ⟨e1, (uPickA_rect pz a p n p' n').1 hpa1 hpa2⟩⟩
            · exact absurd (e1.symm.trans e2) hab
            · exact absurd (e1 ▸ (Finset.mem_sdiff.mp hw).1) hbU
            · exact absurd (e1.symm.trans e2) hab.symm
            · exact Or.inr ⟨hrect0 z p n p' n' ho1 ho2, Or.inr ⟨e1, (uPickA_rect pz a p n p' n').2 hpa1 hpa2⟩⟩
          · intro p n hpT hnT
            rcases hcov0 p n hpT hnT with ⟨v, hv⟩ | hg
            · obtain ⟨hvSA, _, _⟩ := hval0 v p n hv
              obtain ⟨hvS', hvA⟩ := Finset.mem_sdiff.mp hvSA
              rcases Finset.mem_insert.mp hvS' with rfl | hvU
              · by_cases hpa : uPickA d pz a p n
                · exact Or.inl ⟨a, Or.inr ⟨hv, Or.inl ⟨rfl, hpa⟩⟩⟩
                · exact Or.inl ⟨b, Or.inr ⟨hv, Or.inr ⟨rfl, hpa⟩⟩⟩
              · exact Or.inl ⟨v, Or.inl ⟨Finset.mem_sdiff.mpr ⟨hvU, hvA⟩, hv⟩⟩
            · exact Or.inr hg
def onlyU (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 128 && Nat.blt n 128 && l.all (fun x => (Nat.testBit x p == Nat.testBit x n) || Nat.beq x a)
def findWU (l : List Nat) (p n : Nat) : Nat :=
  (l.find? (fun x => Nat.testBit x p != Nat.testBit x n)).getD 0
def kwPolU (l : List Nat) (q : KwD) : Option Nat :=
  let a := findWU l q.1 q.2.2.1
  bif onlyU l q.1 q.2.2.1 a && onlyU l q.2.2.2.1 q.2.1 a && (Nat.testBit a q.1 != Nat.testBit a q.2.2.2.1) then
    some a
  else none
def kwEdgeU (l : List Nat) (q : KwD) : Option (Nat × Nat) :=
  let a := findWU l q.1 q.2.2.1
  let b := findWU l q.1 q.2.2.2.2.1
  bif onlyU l q.1 q.2.2.1 a && onlyU l q.2.2.2.1 q.2.1 a && (Nat.testBit a q.1 == Nat.testBit a q.2.2.2.1) &&
      onlyU l q.1 q.2.2.2.2.1 b && onlyU l q.2.2.2.2.2 q.2.1 b && (Nat.testBit b q.1 == Nat.testBit b q.2.2.2.2.2) &&
      !(Nat.beq a b) then
    some (a, b)
  else none
def kwListU (l : List Nat) (q : KwD) : Bool :=
  bif Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1 then (kwPolU l q).isSome
  else (kwEdgeU l q).isSome
private lemma onlyU_own {l : List Nat} {T p n a : Nat} {pol : Sig → Bool} {own : Sig → Row → Row → Prop}
    (H : KWOwnU (l.map W).toFinset (W T) pol own)
    (h : onlyU l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 128) (hn : n < 128), own (W a) ⟨p, hp⟩ ⟨n, hn⟩ := by
  simp only [onlyU, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  refine ⟨hp, hn, ?_⟩
  obtain ⟨v, hv⟩ := H.1 ⟨p, hp⟩ ⟨n, hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm, h1, h2⟩ := H.2.1 v _ _ hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with heq | hxa
  · rw [h1, h2] at heq; cases pol (W x) <;> simp at heq
  · rw [Nat.eq_of_beq_eq_true hxa] at hv; exact hv
private lemma findWU_lt {l : List Nat} (lt : ∀ x ∈ l, x < 2^128) (p n : Nat) : findWU l p n < 2^128 := by
  unfold findWU
  cases hf : l.find? (fun x => Nat.testBit x p != Nat.testBit x n) with
  | none => exact Nat.two_pow_pos 128
  | some x => exact lt x (List.mem_of_find?_eq_some hf)
theorem kwU0_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1)
    (lt : ∀ x ∈ l, x < 2^128) (q : KwD) (hT : kwOK T q = true) (h : kwListU l q = true) :
    Impossible true (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd, List.length_map] at lb
  obtain ⟨pol, own, H⟩ := kwTightU run (by rw [List.toFinset_card_of_nodup nd, List.length_map]; omega)
  simp only [kwOK, Bool.and_eq_true, Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  dsimp only [kwListU] at h
  cases hsent : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hsent, Bool.cond_false] at h
    dsimp only [kwEdgeU] at h
    cases hchk : (onlyU l q.1 q.2.2.1 (findWU l q.1 q.2.2.1) && onlyU l q.2.2.2.1 q.2.1 (findWU l q.1 q.2.2.1) &&
        (Nat.testBit (findWU l q.1 q.2.2.1) q.1 == Nat.testBit (findWU l q.1 q.2.2.1) q.2.2.2.1) &&
        onlyU l q.1 q.2.2.2.2.1 (findWU l q.1 q.2.2.2.2.1) && onlyU l q.2.2.2.2.2 q.2.1 (findWU l q.1 q.2.2.2.2.1) &&
        (Nat.testBit (findWU l q.1 q.2.2.2.2.1) q.1 == Nat.testBit (findWU l q.1 q.2.2.2.2.1) q.2.2.2.2.2) &&
        !(Nat.beq (findWU l q.1 q.2.2.1) (findWU l q.1 q.2.2.2.2.1)))
    · rw [hchk, Bool.cond_false] at h; cases h
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk
      obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, _⟩, h3⟩, h4⟩, _⟩, hne⟩ := hchk
      obtain ⟨_, _, oa1⟩ := onlyU_own H h1 t1 t5
      obtain ⟨_, _, oa2⟩ := onlyU_own H h2 t2 t4
      obtain ⟨_, _, ob1⟩ := onlyU_own H h3 t1 t6
      obtain ⟨_, _, ob2⟩ := onlyU_own H h4 t3 t4
      have ee := H.2.2.1 _ _ _ _ (H.2.2.2 _ _ _ _ _ oa1 oa2) (H.2.2.2 _ _ _ _ _ ob1 ob2)
      have heq := W_inj (findWU_lt lt _ _) (findWU_lt lt _ _) ee
      rw [heq, Nat.beq_refl] at hne; exact Bool.noConfusion hne
  · rw [hsent, Bool.cond_true] at h
    dsimp only [kwPolU] at h
    cases hchk : (onlyU l q.1 q.2.2.1 (findWU l q.1 q.2.2.1) && onlyU l q.2.2.2.1 q.2.1 (findWU l q.1 q.2.2.1) &&
        (Nat.testBit (findWU l q.1 q.2.2.1) q.1 != Nat.testBit (findWU l q.1 q.2.2.1) q.2.2.2.1))
    · rw [hchk, Bool.cond_false] at h; cases h
    · simp only [Bool.and_eq_true, bne_iff_ne] at hchk
      obtain ⟨⟨h1, h2⟩, hdiff⟩ := hchk
      obtain ⟨hp1, _, oa1⟩ := onlyU_own H h1 t1 t5
      obtain ⟨hp2, _, oa2⟩ := onlyU_own H h2 t2 t4
      have v1 := (H.2.1 _ _ _ oa1).2.1
      have v2 := (H.2.1 _ _ _ oa2).2.1
      rw [bit_W] at v1 v2
      exact hdiff (v1.trans v2.symm)
private lemma onlyU_split {l : List Nat} {T p n a : Nat} {A : Finset Sig} {g : Sig}
    {polA : Sig → Bool} {ownA : Sig → Row → Row → Prop}
    {pol0 : Sig → Bool} {own0 : Sig → Row → Row → Prop}
    (hAS : A ⊆ (l.map W).toFinset)
    (hAg : KWOwnU A g polA ownA)
    (hval0 : ∀ v p n, own0 v p n → v ∈ (l.map W).toFinset \ A ∧ bit p v = pol0 v ∧ bit n v = !(pol0 v))
    (hcov0 : ∀ p n, bit p (W T) = true → bit n (W T) = false → (∃ v, own0 v p n) ∨ bit p g ≠ bit n g)
    (h : onlyU l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 128) (hn : n < 128),
      (W a ∈ (l.map W).toFinset \ A ∧ own0 (W a) ⟨p, hp⟩ ⟨n, hn⟩) ∨
      (W a ∈ A ∧ ((bit ⟨p, hp⟩ g = true ∧ bit ⟨n, hn⟩ g = false ∧ ownA (W a) ⟨p, hp⟩ ⟨n, hn⟩) ∨
                  (bit ⟨p, hp⟩ g = false ∧ bit ⟨n, hn⟩ g = true ∧ ownA (W a) ⟨n, hn⟩ ⟨p, hp⟩))) := by
  simp only [onlyU, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  refine ⟨hp, hn, ?_⟩
  have huniq : ∀ v ∈ (l.map W).toFinset, bit ⟨p, hp⟩ v ≠ bit ⟨n, hn⟩ v → v = W a := by
    intro v hv hne
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W, bit_W] at hne
    rcases hl x hx with heq | hxa
    · exact absurd heq hne
    · rw [Nat.eq_of_beq_eq_true hxa]
  rcases hcov0 ⟨p, hp⟩ ⟨n, hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn) with ⟨v, hv⟩ | hg
  · obtain ⟨hvSA, h1, h2⟩ := hval0 v _ _ hv
    have hne : bit ⟨p, hp⟩ v ≠ bit ⟨n, hn⟩ v := by rw [h1, h2]; cases pol0 v <;> simp
    have hva : v = W a := huniq v (Finset.mem_sdiff.mp hvSA).1 hne
    subst hva; exact Or.inl ⟨hvSA, hv⟩
  · cases hpg : bit ⟨p, hp⟩ g <;> cases hng : bit ⟨n, hn⟩ g
    · exact absurd (hpg.trans hng.symm) hg
    · obtain ⟨v, hv⟩ := hAg.1 ⟨n, hn⟩ ⟨p, hp⟩ hng hpg
      obtain ⟨hvA, h1, h2⟩ := hAg.2.1 v _ _ hv
      have hne : bit ⟨p, hp⟩ v ≠ bit ⟨n, hn⟩ v := by rw [h1, h2]; cases polA v <;> simp
      have hva : v = W a := huniq v (hAS hvA) hne
      subst hva; exact Or.inr ⟨hvA, Or.inr ⟨rfl, rfl, hv⟩⟩
    · obtain ⟨v, hv⟩ := hAg.1 ⟨p, hp⟩ ⟨n, hn⟩ hpg hng
      obtain ⟨hvA, h1, h2⟩ := hAg.2.1 v _ _ hv
      have hne : bit ⟨p, hp⟩ v ≠ bit ⟨n, hn⟩ v := by rw [h1, h2]; cases polA v <;> simp
      have hva : v = W a := huniq v (hAS hvA) hne
      subst hva; exact Or.inr ⟨hvA, Or.inl ⟨rfl, rfl, hv⟩⟩
    · exact absurd (hpg.trans hng.symm) hg
private lemma kwPolU_in_A {l : List Nat} {T a : Nat} {A : Finset Sig} {g : Sig}
    {polA : Sig → Bool} {ownA : Sig → Row → Row → Prop}
    {pol0 : Sig → Bool} {own0 : Sig → Row → Row → Prop}
    (hAS : A ⊆ (l.map W).toFinset)
    (hAg : KWOwnU A g polA ownA)
    (hval0 : ∀ v p n, own0 v p n → v ∈ (l.map W).toFinset \ A ∧ bit p v = pol0 v ∧ bit n v = !(pol0 v))
    (hcov0 : ∀ p n, bit p (W T) = true → bit n (W T) = false → (∃ v, own0 v p n) ∨ bit p g ≠ bit n g)
    {q : KwD} (hT : kwOK T q = true) (hp : kwPolU l q = some a) : W a ∈ A := by
  simp only [kwOK, Bool.and_eq_true, Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1, t2⟩, _⟩, t4⟩, t5⟩, _⟩ := hT
  dsimp only [kwPolU] at hp
  cases hchk : (onlyU l q.1 q.2.2.1 (findWU l q.1 q.2.2.1) && onlyU l q.2.2.2.1 q.2.1 (findWU l q.1 q.2.2.1) &&
      (Nat.testBit (findWU l q.1 q.2.2.1) q.1 != Nat.testBit (findWU l q.1 q.2.2.1) q.2.2.2.1))
  · rw [hchk, Bool.cond_false] at hp; cases hp
  · rw [hchk, Bool.cond_true] at hp
    have ha_eq : a = findWU l q.1 q.2.2.1 := (Option.some.inj hp).symm
    subst ha_eq
    simp only [Bool.and_eq_true, bne_iff_ne] at hchk
    obtain ⟨⟨h1, h2⟩, hdiff⟩ := hchk
    obtain ⟨hp1, _, r1⟩ := onlyU_split hAS hAg hval0 hcov0 h1 t1 t5
    obtain ⟨hp2, _, r2⟩ := onlyU_split hAS hAg hval0 hcov0 h2 t2 t4
    rcases r1 with ⟨hSA1, ho1⟩ | ⟨hA1, _⟩
    · rcases r2 with ⟨_, ho2⟩ | ⟨hA2, _⟩
      · have v1 := (hval0 _ _ _ ho1).2.1
        have v2 := (hval0 _ _ _ ho2).2.1
        rw [bit_W] at v1 v2
        exact False.elim (hdiff (v1.trans v2.symm))
      · exact hA2
    · exact hA1
private lemma kwEdgeU_diff {l : List Nat} {T a b : Nat} {A : Finset Sig} {g : Sig}
    {polA : Sig → Bool} {ownA : Sig → Row → Row → Prop}
    {pol0 : Sig → Bool} {own0 : Sig → Row → Row → Prop}
    (lt : ∀ x ∈ l, x < 2^128)
    (hAS : A ⊆ (l.map W).toFinset)
    (hAg : KWOwnU A g polA ownA)
    (hval0 : ∀ v p n, own0 v p n → v ∈ (l.map W).toFinset \ A ∧ bit p v = pol0 v ∧ bit n v = !(pol0 v))
    (huniq0 : ∀ v w p n, own0 v p n → own0 w p n → v = w)
    (hrect0 : ∀ v p n p' n', own0 v p n → own0 v p' n' → own0 v p n')
    (hcov0 : ∀ p n, bit p (W T) = true → bit n (W T) = false → (∃ v, own0 v p n) ∨ bit p g ≠ bit n g)
    {q : KwD} (hT : kwOK T q = true) (he : kwEdgeU l q = some (a, b)) :
    (W a ∈ A) ↔ (W b ∉ A) := by
  simp only [kwOK, Bool.and_eq_true, Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  dsimp only [kwEdgeU] at he
  cases hchk : (onlyU l q.1 q.2.2.1 (findWU l q.1 q.2.2.1) && onlyU l q.2.2.2.1 q.2.1 (findWU l q.1 q.2.2.1) &&
      (Nat.testBit (findWU l q.1 q.2.2.1) q.1 == Nat.testBit (findWU l q.1 q.2.2.1) q.2.2.2.1) &&
      onlyU l q.1 q.2.2.2.2.1 (findWU l q.1 q.2.2.2.2.1) && onlyU l q.2.2.2.2.2 q.2.1 (findWU l q.1 q.2.2.2.2.1) &&
      (Nat.testBit (findWU l q.1 q.2.2.2.2.1) q.1 == Nat.testBit (findWU l q.1 q.2.2.2.2.1) q.2.2.2.2.2) &&
      !(Nat.beq (findWU l q.1 q.2.2.1) (findWU l q.1 q.2.2.2.2.1)))
  · rw [hchk, Bool.cond_false] at he; cases he
  · rw [hchk, Bool.cond_true] at he
    have ha_eq : a = findWU l q.1 q.2.2.1 := (Prod.mk.inj (Option.some.inj he)).1.symm
    have hb_eq : b = findWU l q.1 q.2.2.2.2.1 := (Prod.mk.inj (Option.some.inj he)).2.symm
    subst ha_eq; subst hb_eq
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hchk
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, hpa_eq⟩, h3⟩, h4⟩, hpb_eq⟩, hne⟩ := hchk
    have hWne : W (findWU l q.1 q.2.2.1) ≠ W (findWU l q.1 q.2.2.2.2.1) := by
      intro ee; have := W_inj (findWU_lt lt _ _) (findWU_lt lt _ _) ee
      rw [this, Nat.beq_refl] at hne; exact Bool.noConfusion hne
    obtain ⟨hp, hna, ra1⟩ := onlyU_split hAS hAg hval0 hcov0 h1 t1 t5
    obtain ⟨hpa, hn, ra2⟩ := onlyU_split hAS hAg hval0 hcov0 h2 t2 t4
    obtain ⟨_, hnb, rb1⟩ := onlyU_split hAS hAg hval0 hcov0 h3 t1 t6
    obtain ⟨hpb, _, rb2⟩ := onlyU_split hAS hAg hval0 hcov0 h4 t3 t4
    have hA_claim : ∀ (x : Nat) (hxA : W x ∈ A) (hxe : Nat.testBit x q.1 = Nat.testBit x q.2.2.2.1)
        (r1 : (bit ⟨q.1, hp⟩ g = true ∧ bit ⟨q.2.2.1, hna⟩ g = false ∧ ownA (W x) ⟨q.1, hp⟩ ⟨q.2.2.1, hna⟩) ∨
              (bit ⟨q.1, hp⟩ g = false ∧ bit ⟨q.2.2.1, hna⟩ g = true ∧ ownA (W x) ⟨q.2.2.1, hna⟩ ⟨q.1, hp⟩))
        (r2 : (bit ⟨q.2.2.2.1, hpa⟩ g = true ∧ bit ⟨q.2.1, hn⟩ g = false ∧ ownA (W x) ⟨q.2.2.2.1, hpa⟩ ⟨q.2.1, hn⟩) ∨
              (bit ⟨q.2.2.2.1, hpa⟩ g = false ∧ bit ⟨q.2.1, hn⟩ g = true ∧ ownA (W x) ⟨q.2.1, hn⟩ ⟨q.2.2.2.1, hpa⟩)),
        (bit ⟨q.1, hp⟩ g = true ∧ ownA (W x) ⟨q.1, hp⟩ ⟨q.2.1, hn⟩) ∨
        (bit ⟨q.1, hp⟩ g = false ∧ ownA (W x) ⟨q.2.1, hn⟩ ⟨q.1, hp⟩) := by
      intro x _ hxe r1 r2
      rcases r1 with ⟨hpg, _, o1⟩ | ⟨hpg, _, o1⟩ <;> rcases r2 with ⟨_, _, o2⟩ | ⟨_, _, o2⟩
      · exact Or.inl ⟨hpg, hAg.2.2.2 _ _ _ _ _ o1 o2⟩
      · have v1 := (hAg.2.1 _ _ _ o1).2.1; have v2 := (hAg.2.1 _ _ _ o2).2.2
        rw [bit_W] at v1 v2; rw [hxe, v2] at v1; cases polA (W x) <;> simp at v1
      · have v1 := (hAg.2.1 _ _ _ o1).2.2; have v2 := (hAg.2.1 _ _ _ o2).2.1
        rw [bit_W] at v1 v2; rw [hxe, v2] at v1; cases polA (W x) <;> simp at v1
      · exact Or.inr ⟨hpg, hAg.2.2.2 _ _ _ _ _ o2 o1⟩
    constructor
    · intro haA hbA
      rcases ra1 with ⟨hSA, _⟩ | ⟨_, ra1'⟩
      · exact (Finset.mem_sdiff.mp hSA).2 haA
      rcases ra2 with ⟨hSA, _⟩ | ⟨_, ra2'⟩
      · exact (Finset.mem_sdiff.mp hSA).2 haA
      rcases rb1 with ⟨hSA, _⟩ | ⟨_, rb1'⟩
      · exact (Finset.mem_sdiff.mp hSA).2 hbA
      rcases rb2 with ⟨hSA, _⟩ | ⟨_, rb2'⟩
      · exact (Finset.mem_sdiff.mp hSA).2 hbA
      have ha_o := hA_claim _ haA hpa_eq ra1' ra2'
      have hb_o : (bit ⟨q.1, hp⟩ g = true ∧ ownA (W (findWU l q.1 q.2.2.2.2.1)) ⟨q.1, hp⟩ ⟨q.2.1, hn⟩) ∨
                  (bit ⟨q.1, hp⟩ g = false ∧ ownA (W (findWU l q.1 q.2.2.2.2.1)) ⟨q.2.1, hn⟩ ⟨q.1, hp⟩) := by
        rcases rb1' with ⟨hpg, _, o1⟩ | ⟨hpg, _, o1⟩ <;> rcases rb2' with ⟨_, _, o2⟩ | ⟨_, _, o2⟩
        · exact Or.inl ⟨hpg, hAg.2.2.2 _ _ _ _ _ o1 o2⟩
        · have v1 := (hAg.2.1 _ _ _ o1).2.1; have v2 := (hAg.2.1 _ _ _ o2).2.2
          rw [bit_W] at v1 v2; rw [hpb_eq, v2] at v1; cases polA (W (findWU l q.1 q.2.2.2.2.1)) <;> simp at v1
        · have v1 := (hAg.2.1 _ _ _ o1).2.2; have v2 := (hAg.2.1 _ _ _ o2).2.1
          rw [bit_W] at v1 v2; rw [hpb_eq, v2] at v1; cases polA (W (findWU l q.1 q.2.2.2.2.1)) <;> simp at v1
        · exact Or.inr ⟨hpg, hAg.2.2.2 _ _ _ _ _ o2 o1⟩
      rcases ha_o with ⟨hg1, oa⟩ | ⟨hg1, oa⟩ <;> rcases hb_o with ⟨hg2, ob⟩ | ⟨hg2, ob⟩
      · exact hWne (hAg.2.2.1 _ _ _ _ oa ob)
      · rw [hg1] at hg2; cases hg2
      · rw [hg1] at hg2; cases hg2
      · exact hWne (hAg.2.2.1 _ _ _ _ oa ob)
    · intro hbNA
      by_contra haNA
      rcases ra1 with ⟨_, oa1⟩ | ⟨hA, _⟩
      · rcases ra2 with ⟨_, oa2⟩ | ⟨hA, _⟩
        · rcases rb1 with ⟨_, ob1⟩ | ⟨hA, _⟩
          · rcases rb2 with ⟨_, ob2⟩ | ⟨hA, _⟩
            · exact hWne (huniq0 _ _ _ _ (hrect0 _ _ _ _ _ oa1 oa2) (hrect0 _ _ _ _ _ ob1 ob2))
            · exact hbNA hA
          · exact hbNA hA
        · exact haNA hA
      · exact haNA hA
def kwU1 (kwAt : Nat → KwD) (l : List Nat) (e0 e1 e2 : Nat) : Bool :=
  let q0 := kwAt e0
  bif Nat.beq q0.1 q0.2.2.2.2.2 && Nat.beq q0.2.1 q0.2.2.2.2.1 then
    match kwPolU l q0, kwPolU l (kwAt e1), kwEdgeU l (kwAt e2) with
    | some a, some b, some (a', b') => Nat.beq a a' && Nat.beq b b'
    | _, _, _ => false
  else
    match kwEdgeU l q0, kwEdgeU l (kwAt e1), kwEdgeU l (kwAt e2) with
    | some (a, b), some (b', c), some (c', a') => Nat.beq b b' && Nat.beq c c' && Nat.beq a a'
    | _, _, _ => false
theorem kwU1_sound {T k : Nat} {kwAt : Nat → KwD} {l : List Nat}
    (nd : (l.map W).Nodup) (size : l.length = k) (lt : ∀ x ∈ l, x < 2^128)
    {e0 e1 e2 : Nat} (h0 : kwOK T (kwAt e0) = true) (h1 : kwOK T (kwAt e1) = true) (h2 : kwOK T (kwAt e2) = true)
    (h : kwU1 kwAt l e0 e1 e2 = true) : Impossible true (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  have hcard : (l.map W).toFinset.card = k := by rw [List.toFinset_card_of_nodup nd, List.length_map, size]
  have hk_cases : k' + 1 = k ∨ k' = k := by omega
  rcases hk_cases with htight | heq
  ·
    obtain ⟨pol, own, H⟩ := kwTightU run (by omega)
    have hKWS : KWSplitU (l.map W).toFinset (W T) := by
      refine ⟨∅, zero, Finset.empty_subset _, ⟨fun _ => true, fun _ _ _ => False, ?_, ?_, ?_, ?_⟩,
        pol, own, ?_, H.2.2.1, H.2.2.2, ?_⟩
      · intro p n hp _; rw [bit_zero] at hp; cases hp
      · intro _ _ _ h; exact False.elim h
      · intro _ _ _ _ h; exact False.elim h
      · intro _ _ _ _ _ h; exact False.elim h
      · intro v p n ho; obtain ⟨hv, h1, h2⟩ := H.2.1 v p n ho; exact ⟨by simp [hv], h1, h2⟩
      · intro p n hp hn; exact Or.inl (H.1 p n hp hn)
    obtain ⟨A, g, hAS, ⟨polA, ownA, hAg⟩, pol0, own0, hval0, huniq0, hrect0, hcov0⟩ := hKWS
    dsimp only [kwU1] at h
    cases hsent : (Nat.beq (kwAt e0).1 (kwAt e0).2.2.2.2.2 && Nat.beq (kwAt e0).2.1 (kwAt e0).2.2.2.2.1)
    · rw [hsent, Bool.cond_false] at h
      cases r0 : kwEdgeU l (kwAt e0) with
      | none => rw [r0] at h; cases h
      | some p0 =>
      cases r1 : kwEdgeU l (kwAt e1) with
      | none => rw [r0, r1] at h; cases h
      | some p1 =>
      cases r2 : kwEdgeU l (kwAt e2) with
      | none => rw [r0, r1, r2] at h; cases h
      | some p2 =>
        rw [r0, r1, r2] at h; simp only [Bool.and_eq_true] at h
        have d0 := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h0 r0
        have d1 := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h1 r1
        have d2 := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h2 r2
        rw [←Nat.eq_of_beq_eq_true h.1.1] at d1
        rw [←Nat.eq_of_beq_eq_true h.1.2, ←Nat.eq_of_beq_eq_true h.2] at d2
        tauto
    · rw [hsent, Bool.cond_true] at h
      cases r0 : kwPolU l (kwAt e0) with
      | none => rw [r0] at h; cases h
      | some a =>
      cases r1 : kwPolU l (kwAt e1) with
      | none => rw [r0, r1] at h; cases h
      | some b =>
      cases r2 : kwEdgeU l (kwAt e2) with
      | none => rw [r0, r1, r2] at h; cases h
      | some p2 =>
        rw [r0, r1, r2] at h; simp only [Bool.and_eq_true] at h
        have ha := kwPolU_in_A hAS hAg hval0 hcov0 h0 r0
        have hb := kwPolU_in_A hAS hAg hval0 hcov0 h1 r1
        have de := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h2 r2
        rw [←Nat.eq_of_beq_eq_true h.1, ←Nat.eq_of_beq_eq_true h.2] at de
        tauto
  · obtain ⟨A, g, hAS, ⟨polA, ownA, hAg⟩, pol0, own0, hval0, huniq0, hrect0, hcov0⟩ := kwSplitU_live run (by omega)
    dsimp only [kwU1] at h
    cases hsent : (Nat.beq (kwAt e0).1 (kwAt e0).2.2.2.2.2 && Nat.beq (kwAt e0).2.1 (kwAt e0).2.2.2.2.1)
    · rw [hsent, Bool.cond_false] at h
      cases r0 : kwEdgeU l (kwAt e0) with
      | none => rw [r0] at h; cases h
      | some p0 =>
      cases r1 : kwEdgeU l (kwAt e1) with
      | none => rw [r0, r1] at h; cases h
      | some p1 =>
      cases r2 : kwEdgeU l (kwAt e2) with
      | none => rw [r0, r1, r2] at h; cases h
      | some p2 =>
        rw [r0, r1, r2] at h; simp only [Bool.and_eq_true] at h
        have d0 := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h0 r0
        have d1 := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h1 r1
        have d2 := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h2 r2
        rw [←Nat.eq_of_beq_eq_true h.1.1] at d1
        rw [←Nat.eq_of_beq_eq_true h.1.2, ←Nat.eq_of_beq_eq_true h.2] at d2
        tauto
    · rw [hsent, Bool.cond_true] at h
      cases r0 : kwPolU l (kwAt e0) with
      | none => rw [r0] at h; cases h
      | some a =>
      cases r1 : kwPolU l (kwAt e1) with
      | none => rw [r0, r1] at h; cases h
      | some b =>
      cases r2 : kwEdgeU l (kwAt e2) with
      | none => rw [r0, r1, r2] at h; cases h
      | some p2 =>
        rw [r0, r1, r2] at h; simp only [Bool.and_eq_true] at h
        have ha := kwPolU_in_A hAS hAg hval0 hcov0 h0 r0
        have hb := kwPolU_in_A hAS hAg hval0 hcov0 h1 r1
        have de := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h2 r2
        rw [←Nat.eq_of_beq_eq_true h.1, ←Nat.eq_of_beq_eq_true h.2] at de
        tauto
def hiM : Nat → Nat
  | 0 => dup64 0x2222222222222222
  | 1 => dup64 0x0c0c0c0c0c0c0c0c
  | 2 => dup64 0x00f000f000f000f0
  | 3 => dup64 0x0000ff000000ff00
  | 4 => dup64 0x00000000ffff0000
  | _ => mk128 0 0xffffffff00000000
def loM : Nat → Nat
  | 0 => dup64 0x4444444444444444
  | 1 => dup64 0x3030303030303030
  | 2 => dup64 0x0f000f000f000f00
  | 3 => dup64 0x00ff000000ff0000
  | 4 => dup64 0x0000ffff00000000
  | _ => mk128 0x00000000ffffffff 0
def keM : Nat → Nat
  | 0 => dup64 0x9999999999999999
  | 1 => dup64 0xc3c3c3c3c3c3c3c3
  | 2 => dup64 0xf00ff00ff00ff00f
  | 3 => dup64 0xff0000ffff0000ff
  | 4 => dup64 0xffff00000000ffff
  | _ => mk128 0xffffffff00000000 0x00000000ffffffff
def shM : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | 4 => 16
  | _ => 32
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.shiftLeft (Nat.land v (hiM i)) (shM i))) (Nat.shiftRight (Nat.land v (loM i)) (shM i))
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 128 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 128 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 6) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts
  decide +kernel
theorem swap_ok (i : Nat) (hi : i < 6) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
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
theorem permN_ok (l : List Nat) (hl : l.all (fun i => Nat.blt i 6) = true) :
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
def symOK (T : Nat) (l : List Nat) : Bool := (l.all fun i => Nat.blt i 6) && Nat.beq (permN l T) T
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
  nKcs : Nat
  kcAt : Nat → List Nat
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
def kcCheck (u : Bool) (k : Nat) (kwAt : Nat → KwD) (kd : List Nat) : List Nat → Bool
  | [e0, e1, e2] => Nat.beq kd.length k && (bif u then kwU1 kwAt kd e0 e1 e2 else kwK3 kwAt kd e0 e1 e2)
  | [e0, e1, e2, e3, e4, e5] => !u && Nat.beq (Nat.add kd.length 1) k && kwK4 kwAt kd e0 e1 e2 e3 e4 e5
  | _ => false
def hintOK (u : Bool) (k : Nat) (nextN : Nat) (nextAt : Nat → List Nat) (t : FTabs)
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i 2000 then
    Nat.blt i t.nCuts && cutEval u k rest a b z ka kb (t.cutAt i)
  else bif Nat.blt i 10000 then
    let j := i - 2000
    let kd := kidN rest a b z ka kb
    Nat.blt j t.nKws && Nat.beq kd.length (k+1) && (bif u then kwListU kd (t.kwAt j) else kwList kd (t.kwAt j))
  else bif Nat.blt i 30000 then
    let j := i - 10000
    let kd := kidN rest a b z ka kb
    Nat.blt j t.nKcs && kcCheck u k t.kwAt kd (t.kcAt j)
  else
    let code := i - 30000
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
def kidOK (u : Bool) (k rlen : Nat) (nextN : Nat) (nextAt : Nat → List Nat) (t : FTabs)
    (pCuts : List PCutV) (pRest : List (Nat × Nat × Nat)) (rest : List Nat) (hints : List (Nat × Nat))
    (a b z oBase : Nat) (kk : Bool × Bool × Nat) : Bool :=
  Nat.blt k (Nat.add rlen (Nat.add (bl kk.1) (bl kk.2.1))) ||
  hints.any (fun ch => (Nat.beq ch.1 0 || Nat.beq ch.1 (Nat.add oBase kk.2.2)) &&
    hintOK u k nextN nextAt t rest a b z kk.1 kk.2.1 ch.2) ||
  pCuts.any (pCutEval u k z kk.1 kk.2.1) ||
  pRest.any (fun r => sepFast u r.2.1 r.2.2 a b z kk.1 kk.2.1)
def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (T : Nat) (k : Nat) (nextN : Nat) (nextAt : Nat → List Nat) (t : FTabs)
    (shCuts : List CutV) (s : List Nat) (p : Nat × Nat × List Nat) (hints : List (Nat × Nat)) : Bool :=
  let rlen := p.2.2.length
  let pRest := sepPair u T t.posRows p.2.2
  let pCuts := prepCuts u shCuts p.2.2 p.1 p.2.1
  (opsOf u).all fun o =>
    let z := nb o p.1 p.2.1
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      let oBase := Nat.add (Nat.mul o 4) 1
      keepsIdx.all (kidOK u k rlen nextN nextAt t pCuts pRest p.2.2 hints p.1 p.2.1 z oBase)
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
def stOKF (u : Bool) (T : Nat) (t : FTabs) (k : Nat) (nextN : Nat) (nextAt : Nat → List Nat)
    (s : List Nat) (hs : List Nat) : Bool :=
  let sh := takeSh hs
  let shCuts := (sh.1.filter (fun i => Nat.blt i t.nCuts)).map t.cutAt
  asc s && !(mem1 T s) && allPairsIdx (pairOK u T k nextN nextAt t shCuts s) 0 (pairs s) (unpackSp sh.2)
abbrev FTabsP (u : Bool) (R : List Nat) (T : Nat) (t : FTabs) : Prop :=
  (∀ i < t.nCuts, CutP u R T (t.cutAt i)) ∧
  t.posRows.all (posOK T) = true ∧
  (∀ i < t.nKws, kwOK T (t.kwAt i) = true) ∧
  (∀ i < t.nKcs, (t.kcAt i).all (fun e => Nat.blt e t.nKws) = true) ∧
  (∀ i < t.nPerms, symOK T (t.permAt i) = true)
theorem FTabsP.c {u R T t} (h : FTabsP u R T t) : ∀ i < t.nCuts, CutP u R T (t.cutAt i) := h.1
theorem FTabsP.s {u R T t} (h : FTabsP u R T t) : t.posRows.all (posOK T) = true := h.2.1
theorem FTabsP.k {u R T t} (h : FTabsP u R T t) : ∀ i < t.nKws, kwOK T (t.kwAt i) = true := h.2.2.1
theorem FTabsP.kc {u R T t} (h : FTabsP u R T t) : ∀ i < t.nKcs, (t.kcAt i).all (fun e => Nat.blt e t.nKws) = true := h.2.2.2.1
theorem FTabsP.p {u R T t} (h : FTabsP u R T t) : ∀ i < t.nPerms, symOK T (t.permAt i) = true := h.2.2.2.2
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
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^128 := by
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
        · have l1 : p.1 < 2^128 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^128 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^128 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
          unfold nb
          cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
            first | exact la | exact Nat.or_lt_two_pow l1 l2 | exact Nat.xor_lt_two_pow l1 la | exact Nat.xor_lt_two_pow l2 la
        · exact lt x hx'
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
      cases h1 : Nat.blt i 2000
      · rw [h1,Bool.cond_false] at hi
        cases h2 : Nat.blt i 10000
        · rw [h2,Bool.cond_false] at hi
          cases h3 : Nat.blt i 30000
          · rw [h3,Bool.cond_false] at hi
            simp only [Bool.and_eq_true, Nat.blt_eq] at hi
            obtain ⟨⟨hpi, hnj⟩, he⟩ := hi
            rw [←kid_fin]
            cases hpl : (t.permAt ((i - 30000) % t.nPerms)).isEmpty
            · rw [hpl, Bool.cond_false] at he
              apply perm_sound (t.permAt ((i - 30000) % t.nPerms)) (ht.p _ hpi)
              have : (((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map (permN (t.permAt ((i - 30000) % t.nPerms)))).map W).toFinset = ((nextAt ((i - 30000) / t.nPerms)).map W).toFinset := by
                rw [←beqL_ok he]
                ext v
                simp only [List.mem_toFinset,List.mem_map,mem_sortN]
              rw [this]
              exact hn _ hnj
            · rw [hpl, Bool.cond_true] at he
              rw [beqL_ok he]
              exact hn _ hnj
          · rw [h3,Bool.cond_true] at hi
            simp only [Bool.and_eq_true, Nat.blt_eq] at hi
            obtain ⟨hlt_kc, hkc⟩ := hi
            have hall := List.all_eq_true.mp (ht.kc _ hlt_kc)
            rw [←kid_fin]
            cases hkl : t.kcAt (i - 10000) with
            | nil => rw [hkl] at hkc; cases hkc
            | cons e0 l1 =>
              cases l1 with
              | nil => rw [hkl] at hkc; cases hkc
              | cons e1 l2 =>
                cases l2 with
                | nil => rw [hkl] at hkc; cases hkc
                | cons e2 l3 =>
                  cases l3 with
                  | nil =>
                    rw [hkl] at hkc hall
                    simp only [kcCheck, Bool.and_eq_true] at hkc
                    have sz := Nat.eq_of_beq_eq_true hkc.1
                    have he0 := ht.k e0 (Nat.blt_eq.mp (hall e0 (by simp)))
                    have he1 := ht.k e1 (Nat.blt_eq.mp (hall e1 (by simp)))
                    have he2 := ht.k e2 (Nat.blt_eq.mp (hall e2 (by simp)))
                    cases u
                    · exact kwK3_sound nd' sz sub he0 he1 he2 hkc.2
                    · exact kwU1_sound nd' sz sub he0 he1 he2 hkc.2
                  | cons e3 l4 =>
                    cases l4 with
                    | nil => rw [hkl] at hkc; cases hkc
                    | cons e4 l5 =>
                      cases l5 with
                      | nil => rw [hkl] at hkc; cases hkc
                      | cons e5 l6 =>
                        cases l6 with
                        | nil =>
                          rw [hkl] at hkc hall
                          simp only [kcCheck, Bool.and_eq_true, Bool.not_eq_true'] at hkc
                          obtain ⟨⟨hu, hlen⟩, hk4⟩ := hkc
                          have sz := Nat.eq_of_beq_eq_true hlen
                          have he0 := ht.k e0 (Nat.blt_eq.mp (hall e0 (by simp)))
                          have he1 := ht.k e1 (Nat.blt_eq.mp (hall e1 (by simp)))
                          have he2 := ht.k e2 (Nat.blt_eq.mp (hall e2 (by simp)))
                          have he3 := ht.k e3 (Nat.blt_eq.mp (hall e3 (by simp)))
                          have he4 := ht.k e4 (Nat.blt_eq.mp (hall e4 (by simp)))
                          have he5 := ht.k e5 (Nat.blt_eq.mp (hall e5 (by simp)))
                          subst hu
                          exact kwK4_sound nd' sz sub he0 he1 he2 he3 he4 he5 hk4
                        | cons _ _ => rw [hkl] at hkc; cases hkc
        · rw [h2,Bool.cond_true] at hi
          simp only [Bool.and_eq_true, Nat.blt_eq] at hi
          obtain ⟨⟨hlt_kw, hlen⟩, hkw⟩ := hi
          rw [←kid_fin]
          have sz := Nat.eq_of_beq_eq_true hlen
          cases u
          · exact kw_sound nd' sz sub (t.kwAt (i - 2000)) (ht.k _ hlt_kw) hkw
          · exact kwU0_sound nd' sz sub (t.kwAt (i - 2000)) (ht.k _ hlt_kw) hkw
      · rw [h1,Bool.cond_true] at hi
        simp only [Bool.and_eq_true, Nat.blt_eq] at hi
        exact cut_sound (ht.c _ hi.1) (opk ho4) nk hi.2
    · obtain ⟨c, hc, hce⟩ := pCutEval_sound hk
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
      have hlt : i < t.nCuts := Nat.blt_eq.mp (List.mem_filter.mp hi).2
      exact cut_sound (ht.c i hlt) (opk ho4) nk hce
    · exact sepFast_sound b.lt ht.s hk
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

noncomputable def swT : BTree Nat := TN (TN (TN (TN (
  TL [dup64 0xaaaaaaaaaaaaaaaa,dup64 0xcccccccccccccccc,dup64 0xf0f0f0f0f0f0f0f0,dup64 0xff00ff00ff00ff00,dup64 0xfaf8faf8faf8faf8,dup64 0xffff0000ffff0000,dup64 0xf8f8f8f8f8f8f8f8,dup64 0xffff8888ffff8888]) (
  TL [mk128 0xffffffff00000000 0xaaaaaaaa00000000,mk128 0xffffffff00000000 0xcccccccc00000000,dup64 0xaaaaaaaaa0a0a0a0,dup64 0xa0a0a0a0a0a0a0a0,dup64 0xfafafafafafafafa,dup64 0xaaaaaaaa00000000,dup64 0xffffffffaaaaaaaa])) (
  TL [dup64 0xff00ff00,dup64 0xff000000ff0000,dup64 0xffff0000,dup64 0xfaf0faf0faf0faf0,dup64 0xffffffffaa00aa00,dup64 0xffaa0000ffaa0000,dup64 0xaaaaaaaaffaaffaa,dup64 0xaa00aa00aa00aa00])) (TN (
  TL [dup64 0xcccceeeecccceeee,dup64 0xaaaa0000aaaa,dup64 0xaa88aa88aa88aa88,dup64 0x8888888888888888,dup64 0x2222222222222222,dup64 0xffaaffaaffaaffaa,dup64 0xffffffff00000000,mk128 0xffffffffffffffff 0]) (
  TL [dup64 0xf0f0f0f000000000,dup64 0xffffffffcccccccc,mk128 0xffffffffffffffff 0xcccccccccccccccc,dup64 0xf0f0f0f0c0c0c0c0,mk128 0xffffffffcccccccc 0xcccccccccccccccc,mk128 0xffffffff00000000 0,mk128 0xffffffffffffffff 0xffffffff00000000,dup64 0xeeeeeeeeecececec]))) (TN (TN (
  TL [dup64 0xeeeeeeeeeeeeeeee,dup64 0xffccffccffccffcc,dup64 0xcccc0000cccc,dup64 0xff22ff22ff22ff22,dup64 0x222200002222,dup64 0x4444444444444444,dup64 0xffffaaaaffffaaaa,dup64 0xffffccccffffcccc]) (
  TL [dup64 0xaa00aa00aa00aa,dup64 0x5500550055005500,dup64 0xaaaa0000aaaa0000,dup64 0xaaaaaaaa,dup64 0x5555000055550000,dup64 0xfafafafaaaaaaaaa,dup64 0xfff0fff0fff0fff0,dup64 0xfffffffff0f0f0f0])) (TN (
  TL [dup64 0xfff0f0f0fff0f0f0,dup64 0xffffffffff000000,dup64 0xffff0000ff000000,dup64 0xffff000000000000,dup64 0xffffffffffff0000,dup64 0xaaaaaaaaaaaa,dup64 0xff000000ff000000,dup64 0xffffff00ffffff00]) (
  TL [mk128 0xffffffffaaaaaaaa 0xaaaaaaaaaaaaaaaa,dup64 0xfcfcfcfcfcfcfcfc,dup64 0xecececececececec,mk128 0xffffffffffffffff 0xa0a0a0a0a0a0a0a0,dup64 0xeeeeeeeecccccccc,dup64 0xfafafafaf0f0f0f0,mk128 0xffffffffffffffff 0xaaaaaaaa00000000,dup64 0xf0f0f0f0a0a0a0a0])))
noncomputable def swAt (i : Nat) : Nat := swT.get 0 i

def s23_T : Nat := dup64 0xeaa8eaa8eaa8eaa8
def s23_R : List Nat := [0, 1, 2, 3]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
def s23_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s23_Y : ∀ i < 0, SliceN true s23_R s23_T (s23_zAt i) := by omega
noncomputable def s23_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s23_cutAt (i : Nat) : CutV := mkCutF true s23_zAt (s23_cAt i)
noncomputable def s23_kwT : BTree KwD := 
  TL [(14,1,10,5,6,9),(14,1,12,3,6,9),(14,1,12,3,10,5),(9,6,8,7,1,14),(5,10,4,11,1,14),(3,12,2,13,1,14)]
noncomputable def s23_kwAt (i : Nat) : KwD := s23_kwT.get (0,0,0,0,0,0) i
noncomputable def s23_kcAt (_ : Nat) : List Nat := []
def s23_permAt (_ : Nat) : List Nat := []
noncomputable def s23_t : FTabs := ⟨0, s23_cutAt, [(3,8),(14,16384),(5,32),(9,512)], 6, s23_kwAt, 0, s23_kcAt, 0, s23_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s23_W : FTabsP true s23_R s23_T s23_t :=
  ⟨cutsGoodF s23_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s23_T (s23_kwAt j)) 6 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s23_kcAt j).all (fun e => Nat.blt e 6)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s23_T (s23_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s23_st4 (_ : Nat) : List Nat := []
theorem s23_I4 : LevelNF true s23_T 4 0 s23_st4 := by intro j hj; omega
noncomputable def s23_stT5 : BTree (Nat × Nat) := 
  TL [(0x4003002001,0)]
noncomputable def s23_st5 (i : Nat) : List Nat := getW swAt (s23_stT5.get (0,0) i)
noncomputable def s23_hT5 : BTree (List Nat) := 
  TL [[0,0xfa400403e8800,0xfa800c03e9802,0xfac01403ea804]]
noncomputable def s23_h5 (i : Nat) : List Nat := s23_hT5.get [] i
noncomputable def s23_chk5 (j : Nat) : Bool := stOKF true s23_T s23_t 4 0 s23_st4 (s23_st5 j) (s23_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s23_C5 : sp s23_chk5 1 0 := span_ok (by decide +kernel)
theorem s23_I5 : LevelNF true s23_T 5 1 s23_st5 := levelStepF s23_B s23_W s23_I4 s23_C5
theorem s23_L : LowN true s23_R s23_T 6 := lowSearchF s23_B s23_I5 (by omega) (by decide +kernel)

def s32_T : Nat := dup64 0xe8e8e8e8e8e8e8e8
def s32_R : List Nat := [0, 1, 2]
def s32_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
def s32_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s32_Y : ∀ i < 0, SliceN true s32_R s32_T (s32_zAt i) := by omega
noncomputable def s32_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s32_cutAt (i : Nat) : CutV := mkCutF true s32_zAt (s32_cAt i)
noncomputable def s32_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s32_kcAt (_ : Nat) : List Nat := []
def s32_permAt (_ : Nat) : List Nat := []
noncomputable def s32_t : FTabs := ⟨0, s32_cutAt, [(3,8),(5,32),(6,64)], 0, s32_kwAt, 0, s32_kcAt, 0, s32_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s32_W : FTabsP true s32_R s32_T s32_t :=
  ⟨cutsGoodF s32_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s32_T (s32_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s32_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s32_T (s32_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s32_st2 (_ : Nat) : List Nat := []
theorem s32_I2 : LevelNF true s32_T 2 0 s32_st2 := by intro j hj; omega
noncomputable def s32_stT3 : BTree (Nat × Nat) := 
  TL [(50339841,0)]
noncomputable def s32_st3 (i : Nat) : List Nat := getW swAt (s32_stT3.get (0,0) i)
noncomputable def s32_hT3 : BTree (List Nat) := 
  TL [[]]
noncomputable def s32_h3 (i : Nat) : List Nat := s32_hT3.get [] i
noncomputable def s32_chk3 (j : Nat) : Bool := stOKF true s32_T s32_t 2 0 s32_st2 (s32_st3 j) (s32_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s32_C3 : sp s32_chk3 1 0 := span_ok (by decide +kernel)
theorem s32_I3 : LevelNF true s32_T 3 1 s32_st3 := levelStepF s32_B s32_W s32_I2 s32_C3
theorem s32_L : LowN true s32_R s32_T 4 := lowSearchF s32_B s32_I3 (by omega) (by decide +kernel)

def s31_T : Nat := dup64 0xeae8eae8eae8eae8
def s31_R : List Nat := [0, 1, 2, 3]
def s31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
theorem s31_S0 : SliceN true s31_R s31_T (dup64 0xff00ff00ff00ff,4,[0, 1, 2]) := mkSlice (w:=0) s31_B s32_B s32_L (by decide +kernel)
def s31_zAt : Nat → SliceD
  | 0 => (dup64 0xff00ff00ff00ff,4,[0,1,2])
  | _ => (0,0,[])
theorem s31_Y : ∀ i < 1, SliceN true s31_R s31_T (s31_zAt i) := by
  intro i hi; interval_cases i
  · exact s31_S0
noncomputable def s31_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s31_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s31_cT.get (0,[]) i
noncomputable def s31_cutAt (i : Nat) : CutV := mkCutF true s31_zAt (s31_cAt i)
noncomputable def s31_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s31_kcAt (_ : Nat) : List Nat := []
def s31_permAt (_ : Nat) : List Nat := []
noncomputable def s31_t : FTabs := ⟨1, s31_cutAt, [(3,8),(5,32),(6,64),(9,512),(14,16384)], 0, s31_kwAt, 0, s31_kcAt, 0, s31_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s31_W : FTabsP true s31_R s31_T s31_t :=
  ⟨cutsGoodF s31_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s31_T (s31_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s31_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s31_T (s31_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s31_st3 (_ : Nat) : List Nat := []
theorem s31_I3 : LevelNF true s31_T 3 0 s31_st3 := by intro j hj; omega
noncomputable def s31_stT4 : BTree (Nat × Nat) := 
  TL [(0x4003002001,0)]
noncomputable def s31_st4 (i : Nat) : List Nat := getW swAt (s31_stT4.get (0,0) i)
noncomputable def s31_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s31_h4 (i : Nat) : List Nat := s31_hT4.get [] i
noncomputable def s31_chk4 (j : Nat) : Bool := stOKF true s31_T s31_t 3 0 s31_st3 (s31_st4 j) (s31_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s31_C4 : sp s31_chk4 1 0 := span_ok (by decide +kernel)
theorem s31_I4 : LevelNF true s31_T 4 1 s31_st4 := levelStepF s31_B s31_W s31_I3 s31_C4
theorem s31_L : LowN true s31_R s31_T 5 := lowSearchF s31_B s31_I4 (by omega) (by decide +kernel)

def s30_T : Nat := dup64 0xeeeaeae8eeeaeae8
def s30_R : List Nat := [0, 1, 2, 3, 4]
def s30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
theorem s30_S0 : SliceN true s30_R s30_T (dup64 0xf0f0f0f0f0f0f0f,6,[0, 1, 3, 4]) := mkSlice (w:=0) s30_B s23_B s23_L (by decide +kernel)
theorem s30_S1 : SliceN true s30_R s30_T (dup64 0xff00ff00ff00ff,5,[0, 1, 2, 4]) := mkSlice (w:=0) s30_B s31_B s31_L (by decide +kernel)
theorem s30_S2 : SliceN true s30_R s30_T (dup64 0xffff0000ffff,5,[0, 1, 2, 3]) := mkSlice (w:=0) s30_B s31_B s31_L (by decide +kernel)
theorem s30_S3 : SliceN true s30_R s30_T (dup64 0xff000000ff,4,[0, 1, 2]) := mkSlice (w:=0) s30_B s32_B s32_L (by decide +kernel)
def s30_zAt : Nat → SliceD
  | 0 => (dup64 0xf0f0f0f0f0f0f0f,6,[0,1,3,4])
  | 1 => (dup64 0xff00ff00ff00ff,5,[0,1,2,4])
  | 2 => (dup64 0xffff0000ffff,5,[0,1,2,3])
  | 3 => (dup64 0xff000000ff,4,[0,1,2])
  | _ => (0,0,[])
theorem s30_Y : ∀ i < 4, SliceN true s30_R s30_T (s30_zAt i) := by
  intro i hi; interval_cases i
  · exact s30_S0
  · exact s30_S1
  · exact s30_S2
  · exact s30_S3
noncomputable def s30_cT : BTree (Nat × List (Nat × Nat × Nat)) := TN (
  TL [(0,[]),(1,[]),(0,[(0,0,1),(1,4,3)]),(2,[]),(0,[(0,0,1)]),(0,[(3,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)])]) (
  TL [(3,[]),(0,[(1,0,2)]),(0,[(1,0,1),(2,4,3)]),(0,[(2,0,3)]),(0,[(0,0,1),(1,4,2)]),(0,[(1,1,2)]),(0,[(2,1,3)])])
noncomputable def s30_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s30_cT.get (0,[]) i
noncomputable def s30_cutAt (i : Nat) : CutV := mkCutF true s30_zAt (s30_cAt i)
noncomputable def s30_kwT : BTree KwD := TN (TN (
  TL [(26,1,18,9,10,17),(5,10,4,11,1,14),(5,18,4,19,1,22),(5,2,1,6,0,3),(3,0,2,5,1,6),(6,1,0,3,2,5),(3,12,2,13,1,14),(9,18,1,26,0,19)]) (
  TL [(26,1,2,9,10,17),(22,1,20,3,18,5),(9,18,8,19,1,26),(26,1,18,9,2,17),(17,2,1,26,16,3)])) (
  TL [(3,4,2,13,1,14),(26,1,16,3,18,9),(3,20,2,21,1,22),(17,10,1,26,0,11),(3,4,2,21,1,22),(26,1,8,3,10,17),(6,1,4,3,2,5),(9,2,8,19,1,26)])
noncomputable def s30_kwAt (i : Nat) : KwD := s30_kwT.get (0,0,0,0,0,0) i
noncomputable def s30_kcT : BTree (List Nat) := 
  TL [[3,4,5],[7,8,9],[11,12,13],[11,15,16],[18,19,20]]
noncomputable def s30_kcAt (i : Nat) : List Nat := s30_kcT.get [] i
def s30_permAt : Nat → List Nat
  | 0 => []
  | 1 => [3]
  | _ => []
noncomputable def s30_t : FTabs := ⟨15, s30_cutAt, [(5,32),(3,8),(6,64),(9,512),(17,131072),(26,67108864),(14,16384),(22,4194304),(19,524288),(11,2048),(25,33554432),(13,8192),(21,2097152)], 21, s30_kwAt, 5, s30_kcAt, 2, s30_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s30_W : FTabsP true s30_R s30_T s30_t :=
  ⟨cutsGoodF s30_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s30_T (s30_kwAt j)) 21 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s30_kcAt j).all (fun e => Nat.blt e 21)) 5 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s30_T (s30_permAt j)) 2 0 = true) i (Nat.zero_le i) hi⟩
def s30_st3 (_ : Nat) : List Nat := []
theorem s30_I3 : LevelNF true s30_T 3 0 s30_st3 := by intro j hj; omega
noncomputable def s30_stT4 : BTree (Nat × Nat) := 
  TL [(0x6004005002001,0)]
noncomputable def s30_st4 (i : Nat) : List Nat := getW swAt (s30_stT4.get (0,0) i)
noncomputable def s30_hT4 : BTree (List Nat) := 
  TL [[]]
noncomputable def s30_h4 (i : Nat) : List Nat := s30_hT4.get [] i
noncomputable def s30_chk4 (j : Nat) : Bool := stOKF true s30_T s30_t 3 0 s30_st3 (s30_st4 j) (s30_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s30_C4 : sp s30_chk4 1 0 := span_ok (by decide +kernel)
theorem s30_I4 : LevelNF true s30_T 4 1 s30_st4 := levelStepF s30_B s30_W s30_I3 s30_C4
noncomputable def s30_stT5 : BTree (Nat × Nat) := TN (
  TL [(0x6004007002001,0),(0x8004003002001,0),(0xa004003009001,6),(0x400300900100b,6),(0xc004003002001,6),(0x400300200100d,6),(0xa00400300100e,6),(0x400300100e00b,6)]) (
  TL [(0xf004003002001,16),(0x4003011002001,6),(0x300200100b012,4),(0x4003002001013,6)])
noncomputable def s30_st5 (i : Nat) : List Nat := getW swAt (s30_stT5.get (0,0) i)
noncomputable def s30_hT5 : BTree (List Nat) := TN (
  TL [[0,0xfa201c03e8800,4098056],[3,4098048],[2],[4,4098563],[4,4098830],[],[],[4,4098563]]) (
  TL [[12297],[0xb002001,0xfaec2803e9309],[36875],[0x400d001002,0xfa68103a98a02]])
noncomputable def s30_h5 (i : Nat) : List Nat := s30_hT5.get [] i
noncomputable def s30_chk5 (j : Nat) : Bool := stOKF true s30_T s30_t 4 1 s30_st4 (s30_st5 j) (s30_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s30_C5_0 : sp s30_chk5 8 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s30_C5_1 : sp s30_chk5 4 8 := span_ok (by decide +kernel)
theorem s30_C5 : sp s30_chk5 12 0 := (range_split s30_C5_0 s30_C5_1)
theorem s30_I5 : LevelNF true s30_T 5 12 s30_st5 := levelStepF s30_B s30_W s30_I4 s30_C5
noncomputable def s30_stT6 : BTree (Nat × Nat) := 
  TL [(0x4003002001014,6),(0x4003009002001,6),(0x4003002001015,6),(0x400300200100e,6),(0x16004003002001,6),(0x4003002001012,6),(0xa004003002001,6),(0x400300200100b,6)]
noncomputable def s30_st6 (i : Nat) : List Nat := getW swAt (s30_stT6.get (0,0) i)
noncomputable def s30_hT6 : BTree (List Nat) := 
  TL [[0x4002001005,0xfa200403e8800,0xea6280803e8802,0xfa470c03e8803,0xfa20103a9a203,0xea6681003e99c4,4098053],[0x4002008006007,0xfa2f0403e8800,0xea6a71c03e8bc5,0xea6c7203a9c2c7,0xfa2a243a9bac8,0xfa20281388b09,0x4e24c2803ebaca,0xfb6b2c03e880b,20486923],[0x4002001008,0xfa200403e8800,0xea78b0c3a9c9c3,0xea76b103a9d1c4,4098053],[0x4002001006,0xfa200403e8800,0xfa601003e9003,0xea7a72803e8805,0xea7c72c3aa02ca,61471435],[0x100900a002,0xea8461803efa82,0xfa201c03e9007,0xfbea3803efbcc,20488974],[0x200100900c004,0xea8670403e8801,0xfbe0103a9dac1,0xea8aa2c03ef988],[0x400100900e002,0xea7ae003a9a980,0xea8e20c3aa1182,0xea78a0c03e8803,0xfa4f3003e9286],[0x900200100f004,0xfc400003e8800,0x4e2a80c03e9003,0xea6e61403e9004,0xea8aa203a9fb85,4100491]]
noncomputable def s30_h6 (i : Nat) : List Nat := s30_hT6.get [] i
noncomputable def s30_chk6 (j : Nat) : Bool := stOKF true s30_T s30_t 5 12 s30_st5 (s30_st6 j) (s30_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s30_C6 : sp s30_chk6 8 0 := span_ok (by decide +kernel)
theorem s30_I6 : LevelNF true s30_T 6 8 s30_st6 := levelStepF s30_B s30_W s30_I5 s30_C6
noncomputable def s30_stT7 : BTree (Nat × Nat) := 
  TL [(0x6004003002001,0)]
noncomputable def s30_st7 (i : Nat) : List Nat := getW swAt (s30_stT7.get (0,0) i)
noncomputable def s30_hT7 : BTree (List Nat) := 
  TL [[0x9004002001,0xea665003a98840,0xea6ed003a9aa40,0xea789083a9c942,0xea7690c3a9d143,0xea809143a9e945,0xea7e9183a9f146]]
noncomputable def s30_h7 (i : Nat) : List Nat := s30_hT7.get [] i
noncomputable def s30_chk7 (j : Nat) : Bool := stOKF true s30_T s30_t 6 8 s30_st6 (s30_st7 j) (s30_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s30_C7 : sp s30_chk7 1 0 := span_ok (by decide +kernel)
theorem s30_I7 : LevelNF true s30_T 7 1 s30_st7 := levelStepF s30_B s30_W s30_I6 s30_C7
theorem s30_L : LowN true s30_R s30_T 8 := lowSearchF s30_B s30_I7 (by omega) (by decide +kernel)

def s27_T : Nat := dup64 0xeaeaeac8eac8ea88
def s27_R : List Nat := [0, 1, 2, 3, 4, 5]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,1,9),(4,6,22),(5,6,38)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
theorem s27_S0 : SliceN true s27_R s27_T (dup64 0xf0f0f0f0f0f0f0f0,8,[1, 0, 3, 4, 5]) := mkSlice (w:=4) s27_B s30_B s30_L (by decide +kernel)
def s27_zAt : Nat → SliceD
  | 0 => (dup64 0xf0f0f0f0f0f0f0f0,8,[1,0,3,4,5])
  | _ => (0,0,[])
theorem s27_Y : ∀ i < 1, SliceN true s27_R s27_T (s27_zAt i) := by
  intro i hi; interval_cases i
  · exact s27_S0
noncomputable def s27_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s27_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s27_cT.get (0,[]) i
noncomputable def s27_cutAt (i : Nat) : CutV := mkCutF true s27_zAt (s27_cAt i)
noncomputable def s27_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s27_kcAt (_ : Nat) : List Nat := []
def s27_permAt (_ : Nat) : List Nat := []
noncomputable def s27_t : FTabs := ⟨1, s27_cutAt, [(3,8),(9,512),(14,16384),(22,4194304),(49,0x2000000000000),(38,0x4000000000),(7,128),(19,524288),(35,0x800000000),(13,8192),(25,33554432),(41,0x20000000000)], 0, s27_kwAt, 0, s27_kcAt, 0, s27_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_W : FTabsP true s27_R s27_T s27_t :=
  ⟨cutsGoodF s27_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s27_T (s27_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s27_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s27_T (s27_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s27_st7 (_ : Nat) : List Nat := []
theorem s27_I7 : LevelNF true s27_T 7 0 s27_st7 := by intro j hj; omega
noncomputable def s27_stT8 : BTree (Nat × Nat) := 
  TL [(0x6004003002001,23)]
noncomputable def s27_st8 (i : Nat) : List Nat := getW swAt (s27_stT8.get (0,0) i)
noncomputable def s27_hT8 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s27_h8 (i : Nat) : List Nat := s27_hT8.get [] i
noncomputable def s27_chk8 (j : Nat) : Bool := stOKF true s27_T s27_t 7 0 s27_st7 (s27_st8 j) (s27_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C8 : sp s27_chk8 1 0 := span_ok (by decide +kernel)
theorem s27_I8 : LevelNF true s27_T 8 1 s27_st8 := levelStepF s27_B s27_W s27_I7 s27_C8
theorem s27_L : LowN true s27_R s27_T 9 := lowSearchF s27_B s27_I8 (by omega) (by decide +kernel)

def s0_T : Nat := mk128 0xfefafef0eeeaeee0 0xeeeaeee0ece8ece0
def s0_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def s0_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10),(4,3,19),(5,9,41),(6,9,73)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
theorem s0_S0 : SliceN true s0_R s0_T (dup64 0xff00ff00ff00ff,9,[2, 0, 4, 1, 5, 6]) := mkSlice (w:=0) s0_B s27_B s27_L (by decide +kernel)
def s0_zAt : Nat → SliceD
  | 0 => (dup64 0xff00ff00ff00ff,9,[2,0,4,1,5,6])
  | _ => (0,0,[])
theorem s0_Y : ∀ i < 1, SliceN true s0_R s0_T (s0_zAt i) := by
  intro i hi; interval_cases i
  · exact s0_S0
noncomputable def s0_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s0_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s0_cT.get (0,[]) i
noncomputable def s0_cutAt (i : Nat) : CutV := mkCutF true s0_zAt (s0_cAt i)
noncomputable def s0_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s0_kcAt (_ : Nat) : List Nat := []
def s0_permAt (_ : Nat) : List Nat := []
noncomputable def s0_t : FTabs := ⟨1, s0_cutAt, [(5,32),(6,64),(19,524288),(10,1024),(41,0x20000000000),(73,mk128 512 0),(100,mk128 0x1000000000 0),(49,0x2000000000000),(37,0x2000000000),(69,mk128 32 0),(81,mk128 131072 0),(11,2048),(13,8192),(38,0x4000000000),(70,mk128 64 0),(21,2097152),(26,67108864)], 0, s0_kwAt, 0, s0_kcAt, 0, s0_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_W : FTabsP true s0_R s0_T s0_t :=
  ⟨cutsGoodF s0_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s0_T (s0_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s0_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s0_T (s0_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s0_st8 (_ : Nat) : List Nat := []
theorem s0_I8 : LevelNF true s0_T 8 0 s0_st8 := by intro j hj; omega
noncomputable def s0_stT9 : BTree (Nat × Nat) := 
  TL [(0x6004003002001,98327)]
noncomputable def s0_st9 (i : Nat) : List Nat := getW swAt (s0_stT9.get (0,0) i)
noncomputable def s0_hT9 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s0_h9 (i : Nat) : List Nat := s0_hT9.get [] i
noncomputable def s0_chk9 (j : Nat) : Bool := stOKF true s0_T s0_t 8 0 s0_st8 (s0_st9 j) (s0_h9 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C9 : sp s0_chk9 1 0 := span_ok (by decide +kernel)
theorem s0_I9 : LevelNF true s0_T 9 1 s0_st9 := levelStepF s0_B s0_W s0_I8 s0_C9
theorem s0_L : LowN true s0_R s0_T 10 := lowSearchF s0_B s0_I9 (by omega) (by decide +kernel)

def s22_T : Nat := dup64 0xeaa8c888eaa8c888
def s22_R : List Nat := [0, 1, 2, 3, 4]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,6,14),(4,5,21)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
theorem s22_S0 : SliceN true s22_R s22_T (dup64 0xffff0000ffff0000,6,[0, 1, 2, 3]) := mkSlice (w:=16) s22_B s23_B s23_L (by decide +kernel)
def s22_zAt : Nat → SliceD
  | 0 => (dup64 0xffff0000ffff0000,6,[0,1,2,3])
  | _ => (0,0,[])
theorem s22_Y : ∀ i < 1, SliceN true s22_R s22_T (s22_zAt i) := by
  intro i hi; interval_cases i
  · exact s22_S0
noncomputable def s22_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s22_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s22_cT.get (0,[]) i
noncomputable def s22_cutAt (i : Nat) : CutV := mkCutF true s22_zAt (s22_cAt i)
noncomputable def s22_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s22_kcAt (_ : Nat) : List Nat := []
def s22_permAt (_ : Nat) : List Nat := []
noncomputable def s22_t : FTabs := ⟨1, s22_cutAt, [(3,8),(14,16384),(21,2097152),(25,33554432),(7,128),(11,2048),(19,524288)], 0, s22_kwAt, 0, s22_kcAt, 0, s22_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s22_W : FTabsP true s22_R s22_T s22_t :=
  ⟨cutsGoodF s22_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s22_T (s22_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s22_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s22_T (s22_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s22_st5 (_ : Nat) : List Nat := []
theorem s22_I5 : LevelNF true s22_T 5 0 s22_st5 := by intro j hj; omega
noncomputable def s22_stT6 : BTree (Nat × Nat) := 
  TL [(0x6004003002001,0)]
noncomputable def s22_st6 (i : Nat) : List Nat := getW swAt (s22_stT6.get (0,0) i)
noncomputable def s22_hT6 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s22_h6 (i : Nat) : List Nat := s22_hT6.get [] i
noncomputable def s22_chk6 (j : Nat) : Bool := stOKF true s22_T s22_t 5 0 s22_st5 (s22_st6 j) (s22_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s22_C6 : sp s22_chk6 1 0 := span_ok (by decide +kernel)
theorem s22_I6 : LevelNF true s22_T 6 1 s22_st6 := levelStepF s22_B s22_W s22_I5 s22_C6
theorem s22_L : LowN true s22_R s22_T 7 := lowSearchF s22_B s22_I6 (by omega) (by decide +kernel)

def s14_T : Nat := dup64 0xeaa8eaa8eaa8c888
def s14_R : List Nat := [0, 1, 2, 3, 4, 5]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,6,14),(4,5,21),(5,5,37)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
theorem s14_S0 : SliceN true s14_R s14_T (dup64 0xffff0000ffff,7,[0, 1, 2, 3, 5]) := mkSlice (w:=0) s14_B s22_B s22_L (by decide +kernel)
def s14_zAt : Nat → SliceD
  | 0 => (dup64 0xffff0000ffff,7,[0,1,2,3,5])
  | _ => (0,0,[])
theorem s14_Y : ∀ i < 1, SliceN true s14_R s14_T (s14_zAt i) := by
  intro i hi; interval_cases i
  · exact s14_S0
noncomputable def s14_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s14_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s14_cT.get (0,[]) i
noncomputable def s14_cutAt (i : Nat) : CutV := mkCutF true s14_zAt (s14_cAt i)
noncomputable def s14_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s14_kcAt (_ : Nat) : List Nat := []
def s14_permAt (_ : Nat) : List Nat := []
noncomputable def s14_t : FTabs := ⟨1, s14_cutAt, [(3,8),(14,16384),(21,2097152),(37,0x2000000000),(25,33554432),(7,128),(11,2048),(19,524288),(35,0x800000000),(41,0x20000000000)], 0, s14_kwAt, 0, s14_kcAt, 0, s14_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s14_W : FTabsP true s14_R s14_T s14_t :=
  ⟨cutsGoodF s14_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s14_T (s14_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s14_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s14_T (s14_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s14_st6 (_ : Nat) : List Nat := []
theorem s14_I6 : LevelNF true s14_T 6 0 s14_st6 := by intro j hj; omega
noncomputable def s14_stT7 : BTree (Nat × Nat) := 
  TL [(0x6004003002001,23)]
noncomputable def s14_st7 (i : Nat) : List Nat := getW swAt (s14_stT7.get (0,0) i)
noncomputable def s14_hT7 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s14_h7 (i : Nat) : List Nat := s14_hT7.get [] i
noncomputable def s14_chk7 (j : Nat) : Bool := stOKF true s14_T s14_t 6 0 s14_st6 (s14_st7 j) (s14_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s14_C7 : sp s14_chk7 1 0 := span_ok (by decide +kernel)
theorem s14_I7 : LevelNF true s14_T 7 1 s14_st7 := levelStepF s14_B s14_W s14_I6 s14_C7
theorem s14_L : LowN true s14_R s14_T 8 := lowSearchF s14_B s14_I7 (by omega) (by decide +kernel)

def s61_T : Nat := dup64 0xeaa8eaa8eaa8c888
def s61_R : List Nat := [0, 1, 2, 3, 4, 5]
def s61_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,6,14),(4,5,21),(5,5,37)]
theorem s61_B : baseOK s61_T s61_R s61_E = true := by decide +kernel
theorem s61_L : LowN false s61_R s61_T 8 := lower_down s14_L

def s69_T : Nat := dup64 0xeaa8c888eaa8c888
def s69_R : List Nat := [0, 1, 2, 3, 4]
def s69_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,6,14),(4,5,21)]
theorem s69_B : baseOK s69_T s69_R s69_E = true := by decide +kernel
theorem s69_L : LowN false s69_R s69_T 7 := lower_down s22_L

def s74_T : Nat := dup64 0xeaeaeac8eac8ea88
def s74_R : List Nat := [0, 1, 2, 3, 4, 5]
def s74_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,1,9),(4,6,22),(5,6,38)]
theorem s74_B : baseOK s74_T s74_R s74_E = true := by decide +kernel
theorem s74_L : LowN false s74_R s74_T 9 := lower_down s27_L

def s70_T : Nat := dup64 0xeaa8eaa8eaa8eaa8
def s70_R : List Nat := [0, 1, 2, 3]
def s70_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s70_B : baseOK s70_T s70_R s70_E = true := by decide +kernel
theorem s70_L : LowN false s70_R s70_T 6 := lower_down s23_L

def s21_T : Nat := dup64 0xeac8eac8eac8eac8
def s21_R : List Nat := [0, 1, 2, 3]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
def s21_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s21_Y : ∀ i < 0, SliceN true s21_R s21_T (s21_zAt i) := by omega
noncomputable def s21_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s21_cutAt (i : Nat) : CutV := mkCutF true s21_zAt (s21_cAt i)
noncomputable def s21_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s21_kcAt (_ : Nat) : List Nat := []
def s21_permAt (_ : Nat) : List Nat := []
noncomputable def s21_t : FTabs := ⟨0, s21_cutAt, [(3,8),(6,64),(9,512)], 0, s21_kwAt, 0, s21_kcAt, 0, s21_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s21_W : FTabsP true s21_R s21_T s21_t :=
  ⟨cutsGoodF s21_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s21_T (s21_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s21_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s21_T (s21_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s21_st2 (_ : Nat) : List Nat := []
theorem s21_I2 : LevelNF true s21_T 2 0 s21_st2 := by intro j hj; omega
noncomputable def s21_stT3 : BTree (Nat × Nat) := 
  TL [(0x4003002001,0)]
noncomputable def s21_st3 (i : Nat) : List Nat := getW swAt (s21_stT3.get (0,0) i)
noncomputable def s21_hT3 : BTree (List Nat) := 
  TL [[]]
noncomputable def s21_h3 (i : Nat) : List Nat := s21_hT3.get [] i
noncomputable def s21_chk3 (j : Nat) : Bool := stOKF true s21_T s21_t 2 0 s21_st2 (s21_st3 j) (s21_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s21_C3 : sp s21_chk3 1 0 := span_ok (by decide +kernel)
theorem s21_I3 : LevelNF true s21_T 3 1 s21_st3 := levelStepF s21_B s21_W s21_I2 s21_C3
theorem s21_L : LowN true s21_R s21_T 4 := lowSearchF s21_B s21_I3 (by omega) (by decide +kernel)

def s68_T : Nat := dup64 0xeac8eac8eac8eac8
def s68_R : List Nat := [0, 1, 2, 3]
def s68_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s68_B : baseOK s68_T s68_R s68_E = true := by decide +kernel
theorem s68_L : LowN false s68_R s68_T 4 := lower_down s21_L

def s33_T : Nat := dup64 0xeac8e8c8eac8e8c8
def s33_R : List Nat := [0, 1, 2, 3, 4]
def s33_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,5,13),(4,9,25)]
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
theorem s33_S0 : SliceN true s33_R s33_T (dup64 0xff00ff00ff00ff00,5,[0, 1, 2, 4]) := mkSlice (w:=8) s33_B s31_B s31_L (by decide +kernel)
def s33_zAt : Nat → SliceD
  | 0 => (dup64 0xff00ff00ff00ff00,5,[0,1,2,4])
  | _ => (0,0,[])
theorem s33_Y : ∀ i < 1, SliceN true s33_R s33_T (s33_zAt i) := by
  intro i hi; interval_cases i
  · exact s33_S0
noncomputable def s33_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s33_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s33_cT.get (0,[]) i
noncomputable def s33_cutAt (i : Nat) : CutV := mkCutF true s33_zAt (s33_cAt i)
noncomputable def s33_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s33_kcAt (_ : Nat) : List Nat := []
def s33_permAt (_ : Nat) : List Nat := []
noncomputable def s33_t : FTabs := ⟨1, s33_cutAt, [(3,8),(13,8192),(6,64),(25,33554432),(11,2048),(19,524288),(22,4194304)], 0, s33_kwAt, 0, s33_kcAt, 0, s33_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s33_W : FTabsP true s33_R s33_T s33_t :=
  ⟨cutsGoodF s33_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s33_T (s33_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s33_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s33_T (s33_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s33_st4 (_ : Nat) : List Nat := []
theorem s33_I4 : LevelNF true s33_T 4 0 s33_st4 := by intro j hj; omega
noncomputable def s33_stT5 : BTree (Nat × Nat) := 
  TL [(0x6004003002001,0)]
noncomputable def s33_st5 (i : Nat) : List Nat := getW swAt (s33_stT5.get (0,0) i)
noncomputable def s33_hT5 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s33_h5 (i : Nat) : List Nat := s33_hT5.get [] i
noncomputable def s33_chk5 (j : Nat) : Bool := stOKF true s33_T s33_t 4 0 s33_st4 (s33_st5 j) (s33_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s33_C5 : sp s33_chk5 1 0 := span_ok (by decide +kernel)
theorem s33_I5 : LevelNF true s33_T 5 1 s33_st5 := levelStepF s33_B s33_W s33_I4 s33_C5
theorem s33_L : LowN true s33_R s33_T 6 := lowSearchF s33_B s33_I5 (by omega) (by decide +kernel)

def s44_T : Nat := dup64 0xeeeaece8eee0ece0
def s44_R : List Nat := [0, 1, 2, 3, 4, 5]
def s44_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10),(4,9,25),(5,3,35)]
theorem s44_B : baseOK s44_T s44_R s44_E = true := by decide +kernel
theorem s44_S0 : SliceN true s44_R s44_T (dup64 0xff00ff00ff00ff,6,[0, 2, 1, 5, 4]) := mkSlice (w:=0) s44_B s33_B s33_L (by decide +kernel)
def s44_zAt : Nat → SliceD
  | 0 => (dup64 0xff00ff00ff00ff,6,[0,2,1,5,4])
  | _ => (0,0,[])
theorem s44_Y : ∀ i < 1, SliceN true s44_R s44_T (s44_zAt i) := by
  intro i hi; interval_cases i
  · exact s44_S0
noncomputable def s44_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s44_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s44_cT.get (0,[]) i
noncomputable def s44_cutAt (i : Nat) : CutV := mkCutF true s44_zAt (s44_cAt i)
noncomputable def s44_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s44_kcAt (_ : Nat) : List Nat := []
def s44_permAt (_ : Nat) : List Nat := []
noncomputable def s44_t : FTabs := ⟨1, s44_cutAt, [(5,32),(6,64),(10,1024),(35,0x800000000),(25,33554432),(49,0x2000000000000),(21,2097152),(11,2048),(13,8192),(22,4194304),(37,0x2000000000),(42,0x40000000000)], 0, s44_kwAt, 0, s44_kcAt, 0, s44_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s44_W : FTabsP true s44_R s44_T s44_t :=
  ⟨cutsGoodF s44_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s44_T (s44_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s44_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s44_T (s44_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s44_st5 (_ : Nat) : List Nat := []
theorem s44_I5 : LevelNF true s44_T 5 0 s44_st5 := by intro j hj; omega
noncomputable def s44_stT6 : BTree (Nat × Nat) := 
  TL [(0x6004003002001,23)]
noncomputable def s44_st6 (i : Nat) : List Nat := getW swAt (s44_stT6.get (0,0) i)
noncomputable def s44_hT6 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s44_h6 (i : Nat) : List Nat := s44_hT6.get [] i
noncomputable def s44_chk6 (j : Nat) : Bool := stOKF true s44_T s44_t 5 0 s44_st5 (s44_st6 j) (s44_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s44_C6 : sp s44_chk6 1 0 := span_ok (by decide +kernel)
theorem s44_I6 : LevelNF true s44_T 6 1 s44_st6 := levelStepF s44_B s44_W s44_I5 s44_C6
theorem s44_L : LowN true s44_R s44_T 7 := lowSearchF s44_B s44_I6 (by omega) (by decide +kernel)

def s85_T : Nat := dup64 0xeeeaece8eee0ece0
def s85_R : List Nat := [0, 1, 2, 3, 4, 5]
def s85_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10),(4,9,25),(5,3,35)]
theorem s85_B : baseOK s85_T s85_R s85_E = true := by decide +kernel
theorem s85_L : LowN false s85_R s85_T 7 := lower_down s44_L

def s26_T : Nat := dup64 0xeac8e0c0eac8e0c0
def s26_R : List Nat := [0, 1, 2, 3, 4]
def s26_E : List (Nat × Nat × Nat) := [(0,12,13),(1,4,6),(2,2,6),(3,5,13),(4,3,19)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
def s26_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s26_Y : ∀ i < 0, SliceN true s26_R s26_T (s26_zAt i) := by omega
noncomputable def s26_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s26_cutAt (i : Nat) : CutV := mkCutF true s26_zAt (s26_cAt i)
noncomputable def s26_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s26_kcAt (_ : Nat) : List Nat := []
def s26_permAt (_ : Nat) : List Nat := []
noncomputable def s26_t : FTabs := ⟨0, s26_cutAt, [(6,64),(13,8192),(19,524288),(7,128)], 0, s26_kwAt, 0, s26_kcAt, 0, s26_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s26_W : FTabsP true s26_R s26_T s26_t :=
  ⟨cutsGoodF s26_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s26_T (s26_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s26_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s26_T (s26_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s26_st3 (_ : Nat) : List Nat := []
theorem s26_I3 : LevelNF true s26_T 3 0 s26_st3 := by intro j hj; omega
noncomputable def s26_stT4 : BTree (Nat × Nat) := 
  TL [(0x6004003002001,0)]
noncomputable def s26_st4 (i : Nat) : List Nat := getW swAt (s26_stT4.get (0,0) i)
noncomputable def s26_hT4 : BTree (List Nat) := 
  TL [[]]
noncomputable def s26_h4 (i : Nat) : List Nat := s26_hT4.get [] i
noncomputable def s26_chk4 (j : Nat) : Bool := stOKF true s26_T s26_t 3 0 s26_st3 (s26_st4 j) (s26_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s26_C4 : sp s26_chk4 1 0 := span_ok (by decide +kernel)
theorem s26_I4 : LevelNF true s26_T 4 1 s26_st4 := levelStepF s26_B s26_W s26_I3 s26_C4
theorem s26_L : LowN true s26_R s26_T 5 := lowSearchF s26_B s26_I4 (by omega) (by decide +kernel)

def s73_T : Nat := dup64 0xeac8e0c0eac8e0c0
def s73_R : List Nat := [0, 1, 2, 3, 4]
def s73_E : List (Nat × Nat × Nat) := [(0,12,13),(1,4,6),(2,2,6),(3,5,13),(4,3,19)]
theorem s73_B : baseOK s73_T s73_R s73_E = true := by decide +kernel
theorem s73_L : LowN false s73_R s73_T 5 := lower_down s26_L

def s20_T : Nat := dup64 0xeaeaeac8eaeaeac8
def s20_R : List Nat := [0, 1, 2, 3, 4]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,1,17)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
theorem s20_S0 : SliceN true s20_R s20_T (dup64 0xff00ff00ff00ff,4,[0, 1, 2, 4]) := mkSlice (w:=0) s20_B s21_B s21_L (by decide +kernel)
def s20_zAt : Nat → SliceD
  | 0 => (dup64 0xff00ff00ff00ff,4,[0,1,2,4])
  | _ => (0,0,[])
theorem s20_Y : ∀ i < 1, SliceN true s20_R s20_T (s20_zAt i) := by
  intro i hi; interval_cases i
  · exact s20_S0
noncomputable def s20_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s20_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s20_cT.get (0,[]) i
noncomputable def s20_cutAt (i : Nat) : CutV := mkCutF true s20_zAt (s20_cAt i)
noncomputable def s20_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s20_kcAt (_ : Nat) : List Nat := []
def s20_permAt (_ : Nat) : List Nat := []
noncomputable def s20_t : FTabs := ⟨1, s20_cutAt, [(3,8),(6,64),(9,512),(17,131072)], 0, s20_kwAt, 0, s20_kcAt, 0, s20_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s20_W : FTabsP true s20_R s20_T s20_t :=
  ⟨cutsGoodF s20_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s20_T (s20_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s20_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s20_T (s20_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s20_st3 (_ : Nat) : List Nat := []
theorem s20_I3 : LevelNF true s20_T 3 0 s20_st3 := by intro j hj; omega
noncomputable def s20_stT4 : BTree (Nat × Nat) := 
  TL [(0x6004003002001,0)]
noncomputable def s20_st4 (i : Nat) : List Nat := getW swAt (s20_stT4.get (0,0) i)
noncomputable def s20_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s20_h4 (i : Nat) : List Nat := s20_hT4.get [] i
noncomputable def s20_chk4 (j : Nat) : Bool := stOKF true s20_T s20_t 3 0 s20_st3 (s20_st4 j) (s20_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s20_C4 : sp s20_chk4 1 0 := span_ok (by decide +kernel)
theorem s20_I4 : LevelNF true s20_T 4 1 s20_st4 := levelStepF s20_B s20_W s20_I3 s20_C4
theorem s20_L : LowN true s20_R s20_T 5 := lowSearchF s20_B s20_I4 (by omega) (by decide +kernel)

def s46_T : Nat := dup64 0xfeeefaeafeccfac8
def s46_R : List Nat := [0, 1, 2, 3, 4, 5]
def s46_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,2,18),(5,1,33)]
theorem s46_B : baseOK s46_T s46_R s46_E = true := by decide +kernel
theorem s46_S0 : SliceN true s46_R s46_T (dup64 0x55555555,4,[1, 2, 3, 4]) := mkSlice (w:=0) s46_B s21_B s21_L (by decide +kernel)
theorem s46_S1 : SliceN true s46_R s46_T (dup64 0x333300003333,4,[0, 3, 2, 5]) := mkSlice (w:=0) s46_B s21_B s21_L (by decide +kernel)
theorem s46_S2 : SliceN true s46_R s46_T (dup64 0xf0f0f0f0f0f0f0f,5,[0, 1, 4, 3, 5]) := mkSlice (w:=0) s46_B s20_B s20_L (by decide +kernel)
theorem s46_S3 : SliceN true s46_R s46_T (dup64 0xff00ff00ff00ff,5,[1, 0, 5, 2, 4]) := mkSlice (w:=0) s46_B s20_B s20_L (by decide +kernel)
def s46_zAt : Nat → SliceD
  | 0 => (dup64 0x55555555,4,[1,2,3,4])
  | 1 => (dup64 0x333300003333,4,[0,3,2,5])
  | 2 => (dup64 0xf0f0f0f0f0f0f0f,5,[0,1,4,3,5])
  | 3 => (dup64 0xff00ff00ff00ff,5,[1,0,5,2,4])
  | _ => (0,0,[])
theorem s46_Y : ∀ i < 4, SliceN true s46_R s46_T (s46_zAt i) := by
  intro i hi; interval_cases i
  · exact s46_S0
  · exact s46_S1
  · exact s46_S2
  · exact s46_S3
noncomputable def s46_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[]),(1,[]),(2,[]),(3,[])]
noncomputable def s46_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s46_cT.get (0,[]) i
noncomputable def s46_cutAt (i : Nat) : CutV := mkCutF true s46_zAt (s46_cAt i)
noncomputable def s46_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s46_kcAt (_ : Nat) : List Nat := []
def s46_permAt (_ : Nat) : List Nat := []
noncomputable def s46_t : FTabs := ⟨4, s46_cutAt, [(3,8),(6,64),(9,512),(18,262144),(33,0x200000000),(12,4096),(25,33554432),(26,67108864),(37,0x2000000000),(38,0x4000000000),(28,0x10000000),(44,0x100000000000),(49,0x2000000000000),(50,0x4000000000000)], 0, s46_kwAt, 0, s46_kcAt, 0, s46_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s46_W : FTabsP true s46_R s46_T s46_t :=
  ⟨cutsGoodF s46_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s46_T (s46_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s46_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s46_T (s46_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s46_st5 (_ : Nat) : List Nat := []
theorem s46_I5 : LevelNF true s46_T 5 0 s46_st5 := by intro j hj; omega
noncomputable def s46_stT6 : BTree (Nat × Nat) := 
  TL [(0x6004003002001,23)]
noncomputable def s46_st6 (i : Nat) : List Nat := getW swAt (s46_stT6.get (0,0) i)
noncomputable def s46_hT6 : BTree (List Nat) := 
  TL [[0x4003002001]]
noncomputable def s46_h6 (i : Nat) : List Nat := s46_hT6.get [] i
noncomputable def s46_chk6 (j : Nat) : Bool := stOKF true s46_T s46_t 5 0 s46_st5 (s46_st6 j) (s46_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s46_C6 : sp s46_chk6 1 0 := span_ok (by decide +kernel)
theorem s46_I6 : LevelNF true s46_T 6 1 s46_st6 := levelStepF s46_B s46_W s46_I5 s46_C6
theorem s46_L : LowN true s46_R s46_T 7 := lowSearchF s46_B s46_I6 (by omega) (by decide +kernel)

def s92_T : Nat := dup64 0xfeeefaeafeccfac8
def s92_R : List Nat := [0, 1, 2, 3, 4, 5]
def s92_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,2,18),(5,1,33)]
theorem s92_B : baseOK s92_T s92_R s92_E = true := by decide +kernel
theorem s92_L : LowN false s92_R s92_T 7 := lower_down s46_L

def s86_T : Nat := dup64 0xeac8e8c8eac8e8c8
def s86_R : List Nat := [0, 1, 2, 3, 4]
def s86_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,5,13),(4,9,25)]
theorem s86_B : baseOK s86_T s86_R s86_E = true := by decide +kernel
theorem s86_L : LowN false s86_R s86_T 6 := lower_down s33_L

def s43_T : Nat := dup64 0xfeeefaeafeeefaea
def s43_R : List Nat := [0, 1, 2, 3, 4]
def s43_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,4,12),(4,2,18)]
theorem s43_B : baseOK s43_T s43_R s43_E = true := by decide +kernel
def s43_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s43_Y : ∀ i < 0, SliceN true s43_R s43_T (s43_zAt i) := by omega
noncomputable def s43_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s43_cutAt (i : Nat) : CutV := mkCutF true s43_zAt (s43_cAt i)
noncomputable def s43_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s43_kcAt (_ : Nat) : List Nat := []
def s43_permAt (_ : Nat) : List Nat := []
noncomputable def s43_t : FTabs := ⟨0, s43_cutAt, [(6,64),(1,2),(12,4096),(18,262144),(3,8),(5,32),(9,512),(17,131072)], 0, s43_kwAt, 0, s43_kcAt, 0, s43_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s43_W : FTabsP true s43_R s43_T s43_t :=
  ⟨cutsGoodF s43_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s43_T (s43_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s43_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s43_T (s43_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s43_st3 (_ : Nat) : List Nat := []
theorem s43_I3 : LevelNF true s43_T 3 0 s43_st3 := by intro j hj; omega
noncomputable def s43_stT4 : BTree (Nat × Nat) := 
  TL [(0x6004003002001,0)]
noncomputable def s43_st4 (i : Nat) : List Nat := getW swAt (s43_stT4.get (0,0) i)
noncomputable def s43_hT4 : BTree (List Nat) := 
  TL [[]]
noncomputable def s43_h4 (i : Nat) : List Nat := s43_hT4.get [] i
noncomputable def s43_chk4 (j : Nat) : Bool := stOKF true s43_T s43_t 3 0 s43_st3 (s43_st4 j) (s43_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s43_C4 : sp s43_chk4 1 0 := span_ok (by decide +kernel)
theorem s43_I4 : LevelNF true s43_T 4 1 s43_st4 := levelStepF s43_B s43_W s43_I3 s43_C4
theorem s43_L : LowN true s43_R s43_T 5 := lowSearchF s43_B s43_I4 (by omega) (by decide +kernel)

def s93_T : Nat := dup64 0xfeeefaeafeeefaea
def s93_R : List Nat := [0, 1, 2, 3, 4]
def s93_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,4,12),(4,2,18)]
theorem s93_B : baseOK s93_T s93_R s93_E = true := by decide +kernel
theorem s93_L : LowN false s93_R s93_T 5 := lower_down s43_L

def s34_T : Nat := dup64 0xe8a8e8a8e8a8e8a8
def s34_R : List Nat := [0, 1, 2, 3]
def s34_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
theorem s34_S0 : SliceN true s34_R s34_T (dup64 0xff00ff00ff00ff00,4,[0, 1, 2]) := mkSlice (w:=8) s34_B s32_B s32_L (by decide +kernel)
def s34_zAt : Nat → SliceD
  | 0 => (dup64 0xff00ff00ff00ff00,4,[0,1,2])
  | _ => (0,0,[])
theorem s34_Y : ∀ i < 1, SliceN true s34_R s34_T (s34_zAt i) := by
  intro i hi; interval_cases i
  · exact s34_S0
noncomputable def s34_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s34_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s34_cT.get (0,[]) i
noncomputable def s34_cutAt (i : Nat) : CutV := mkCutF true s34_zAt (s34_cAt i)
noncomputable def s34_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s34_kcAt (_ : Nat) : List Nat := []
def s34_permAt (_ : Nat) : List Nat := []
noncomputable def s34_t : FTabs := ⟨1, s34_cutAt, [(3,8),(5,32),(14,16384),(11,2048),(13,8192)], 0, s34_kwAt, 0, s34_kcAt, 0, s34_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s34_W : FTabsP true s34_R s34_T s34_t :=
  ⟨cutsGoodF s34_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s34_T (s34_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s34_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s34_T (s34_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s34_st3 (_ : Nat) : List Nat := []
theorem s34_I3 : LevelNF true s34_T 3 0 s34_st3 := by intro j hj; omega
noncomputable def s34_stT4 : BTree (Nat × Nat) := 
  TL [(0x4003002001,0)]
noncomputable def s34_st4 (i : Nat) : List Nat := getW swAt (s34_stT4.get (0,0) i)
noncomputable def s34_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s34_h4 (i : Nat) : List Nat := s34_hT4.get [] i
noncomputable def s34_chk4 (j : Nat) : Bool := stOKF true s34_T s34_t 3 0 s34_st3 (s34_st4 j) (s34_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s34_C4 : sp s34_chk4 1 0 := span_ok (by decide +kernel)
theorem s34_I4 : LevelNF true s34_T 4 1 s34_st4 := levelStepF s34_B s34_W s34_I3 s34_C4
theorem s34_L : LowN true s34_R s34_T 5 := lowSearchF s34_B s34_I4 (by omega) (by decide +kernel)

def s45_T : Nat := dup64 0xeae8eac8eae8eac8
def s45_R : List Nat := [0, 1, 2, 3, 4]
def s45_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,5,21)]
theorem s45_B : baseOK s45_T s45_R s45_E = true := by decide +kernel
theorem s45_S0 : SliceN true s45_R s45_T (dup64 0xff00ff00ff00ff,5,[1, 0, 2, 4]) := mkSlice (w:=0) s45_B s34_B s34_L (by decide +kernel)
def s45_zAt : Nat → SliceD
  | 0 => (dup64 0xff00ff00ff00ff,5,[1,0,2,4])
  | _ => (0,0,[])
theorem s45_Y : ∀ i < 1, SliceN true s45_R s45_T (s45_zAt i) := by
  intro i hi; interval_cases i
  · exact s45_S0
noncomputable def s45_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s45_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s45_cT.get (0,[]) i
noncomputable def s45_cutAt (i : Nat) : CutV := mkCutF true s45_zAt (s45_cAt i)
noncomputable def s45_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s45_kcAt (_ : Nat) : List Nat := []
def s45_permAt (_ : Nat) : List Nat := []
noncomputable def s45_t : FTabs := ⟨1, s45_cutAt, [(3,8),(6,64),(9,512),(21,2097152),(19,524288),(13,8192),(14,16384),(25,33554432)], 0, s45_kwAt, 0, s45_kcAt, 0, s45_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s45_W : FTabsP true s45_R s45_T s45_t :=
  ⟨cutsGoodF s45_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s45_T (s45_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s45_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s45_T (s45_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s45_st4 (_ : Nat) : List Nat := []
theorem s45_I4 : LevelNF true s45_T 4 0 s45_st4 := by intro j hj; omega
noncomputable def s45_stT5 : BTree (Nat × Nat) := 
  TL [(0x6004003002001,0)]
noncomputable def s45_st5 (i : Nat) : List Nat := getW swAt (s45_stT5.get (0,0) i)
noncomputable def s45_hT5 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s45_h5 (i : Nat) : List Nat := s45_hT5.get [] i
noncomputable def s45_chk5 (j : Nat) : Bool := stOKF true s45_T s45_t 4 0 s45_st4 (s45_st5 j) (s45_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s45_C5 : sp s45_chk5 1 0 := span_ok (by decide +kernel)
theorem s45_I5 : LevelNF true s45_T 5 1 s45_st5 := levelStepF s45_B s45_W s45_I4 s45_C5
theorem s45_L : LowN true s45_R s45_T 6 := lowSearchF s45_B s45_I5 (by omega) (by decide +kernel)

def s88_T : Nat := dup64 0xeae8eac8eae8eac8
def s88_R : List Nat := [0, 1, 2, 3, 4]
def s88_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,5,21)]
theorem s88_B : baseOK s88_T s88_R s88_E = true := by decide +kernel
theorem s88_L : LowN false s88_R s88_T 6 := lower_down s45_L

def s36_T : Nat := dup64 0xfeeeeeeafeeeeeea
def s36_R : List Nat := [0, 1, 2, 3, 4]
def s36_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10),(4,2,18)]
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
theorem s36_S0 : SliceN true s36_R s36_T (dup64 0x5555555555555555,6,[1, 2, 3, 4]) := mkSlice (w:=0) s36_B s23_B s23_L (by decide +kernel)
def s36_zAt : Nat → SliceD
  | 0 => (dup64 0x5555555555555555,6,[1,2,3,4])
  | _ => (0,0,[])
theorem s36_Y : ∀ i < 1, SliceN true s36_R s36_T (s36_zAt i) := by
  intro i hi; interval_cases i
  · exact s36_S0
noncomputable def s36_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s36_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s36_cT.get (0,[]) i
noncomputable def s36_cutAt (i : Nat) : CutV := mkCutF true s36_zAt (s36_cAt i)
noncomputable def s36_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s36_kcAt (_ : Nat) : List Nat := []
def s36_permAt (_ : Nat) : List Nat := []
noncomputable def s36_t : FTabs := ⟨1, s36_cutAt, [(6,64),(28,0x10000000),(1,2),(10,1024),(18,262144),(3,8),(5,32),(9,512),(17,131072)], 0, s36_kwAt, 0, s36_kcAt, 0, s36_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s36_W : FTabsP true s36_R s36_T s36_t :=
  ⟨cutsGoodF s36_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s36_T (s36_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s36_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s36_T (s36_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s36_st5 (_ : Nat) : List Nat := []
theorem s36_I5 : LevelNF true s36_T 5 0 s36_st5 := by intro j hj; omega
noncomputable def s36_stT6 : BTree (Nat × Nat) := 
  TL [(0x6004003002001,0)]
noncomputable def s36_st6 (i : Nat) : List Nat := getW swAt (s36_stT6.get (0,0) i)
noncomputable def s36_hT6 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s36_h6 (i : Nat) : List Nat := s36_hT6.get [] i
noncomputable def s36_chk6 (j : Nat) : Bool := stOKF true s36_T s36_t 5 0 s36_st5 (s36_st6 j) (s36_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s36_C6 : sp s36_chk6 1 0 := span_ok (by decide +kernel)
theorem s36_I6 : LevelNF true s36_T 6 1 s36_st6 := levelStepF s36_B s36_W s36_I5 s36_C6
theorem s36_L : LowN true s36_R s36_T 7 := lowSearchF s36_B s36_I6 (by omega) (by decide +kernel)

def s38_T : Nat := dup64 0xeaaac888eaaac888
def s38_R : List Nat := [0, 1, 2, 3, 4]
def s38_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,6,14),(4,1,17)]
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
theorem s38_S0 : SliceN true s38_R s38_T (dup64 0xf0f0f0f0f0f0f0f0,4,[0, 1, 3, 4]) := mkSlice (w:=4) s38_B s21_B s21_L (by decide +kernel)
def s38_zAt : Nat → SliceD
  | 0 => (dup64 0xf0f0f0f0f0f0f0f0,4,[0,1,3,4])
  | _ => (0,0,[])
theorem s38_Y : ∀ i < 1, SliceN true s38_R s38_T (s38_zAt i) := by
  intro i hi; interval_cases i
  · exact s38_S0
noncomputable def s38_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s38_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s38_cT.get (0,[]) i
noncomputable def s38_cutAt (i : Nat) : CutV := mkCutF true s38_zAt (s38_cAt i)
noncomputable def s38_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s38_kcAt (_ : Nat) : List Nat := []
def s38_permAt (_ : Nat) : List Nat := []
noncomputable def s38_t : FTabs := ⟨1, s38_cutAt, [(3,8),(14,16384),(17,131072),(7,128),(11,2048)], 0, s38_kwAt, 0, s38_kcAt, 0, s38_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s38_W : FTabsP true s38_R s38_T s38_t :=
  ⟨cutsGoodF s38_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s38_T (s38_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s38_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s38_T (s38_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s38_st3 (_ : Nat) : List Nat := []
theorem s38_I3 : LevelNF true s38_T 3 0 s38_st3 := by intro j hj; omega
noncomputable def s38_stT4 : BTree (Nat × Nat) := 
  TL [(0x6004003002001,0)]
noncomputable def s38_st4 (i : Nat) : List Nat := getW swAt (s38_stT4.get (0,0) i)
noncomputable def s38_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s38_h4 (i : Nat) : List Nat := s38_hT4.get [] i
noncomputable def s38_chk4 (j : Nat) : Bool := stOKF true s38_T s38_t 3 0 s38_st3 (s38_st4 j) (s38_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s38_C4 : sp s38_chk4 1 0 := span_ok (by decide +kernel)
theorem s38_I4 : LevelNF true s38_T 4 1 s38_st4 := levelStepF s38_B s38_W s38_I3 s38_C4
theorem s38_L : LowN true s38_R s38_T 5 := lowSearchF s38_B s38_I4 (by omega) (by decide +kernel)

def s39_T : Nat := dup64 0xeee0eae0eee0eae0
def s39_R : List Nat := [0, 1, 2, 3, 4]
def s39_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,10,26)]
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
def s39_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s39_Y : ∀ i < 0, SliceN true s39_R s39_T (s39_zAt i) := by omega
noncomputable def s39_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s39_cutAt (i : Nat) : CutV := mkCutF true s39_zAt (s39_cAt i)
noncomputable def s39_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s39_kcAt (_ : Nat) : List Nat := []
def s39_permAt (_ : Nat) : List Nat := []
noncomputable def s39_t : FTabs := ⟨0, s39_cutAt, [(5,32),(6,64),(9,512),(21,2097152),(22,4194304),(25,33554432)], 0, s39_kwAt, 0, s39_kcAt, 0, s39_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s39_W : FTabsP true s39_R s39_T s39_t :=
  ⟨cutsGoodF s39_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s39_T (s39_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s39_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s39_T (s39_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s39_st3 (_ : Nat) : List Nat := []
theorem s39_I3 : LevelNF true s39_T 3 0 s39_st3 := by intro j hj; omega
noncomputable def s39_stT4 : BTree (Nat × Nat) := 
  TL [(0x6004003002001,0)]
noncomputable def s39_st4 (i : Nat) : List Nat := getW swAt (s39_stT4.get (0,0) i)
noncomputable def s39_hT4 : BTree (List Nat) := 
  TL [[]]
noncomputable def s39_h4 (i : Nat) : List Nat := s39_hT4.get [] i
noncomputable def s39_chk4 (j : Nat) : Bool := stOKF true s39_T s39_t 3 0 s39_st3 (s39_st4 j) (s39_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s39_C4 : sp s39_chk4 1 0 := span_ok (by decide +kernel)
theorem s39_I4 : LevelNF true s39_T 4 1 s39_st4 := levelStepF s39_B s39_W s39_I3 s39_C4
theorem s39_L : LowN true s39_R s39_T 5 := lowSearchF s39_B s39_I4 (by omega) (by decide +kernel)

def s35_T : Nat := dup64 0xeeeaeee0eee0eae0
def s35_R : List Nat := [0, 1, 2, 3, 4, 5]
def s35_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,10,26),(5,10,42)]
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
theorem s35_S0 : SliceN true s35_R s35_T (dup64 0xcccccccccccccccc,7,[2, 3, 0, 4, 5]) := mkSlice (w:=2) s35_B s36_B s36_L (by decide +kernel)
theorem s35_S1 : SliceN true s35_R s35_T (dup64 0xc0c0c0c0c0c0c0c,6,[3, 0, 4, 5]) := mkSlice (w:=2) s35_B s23_B s23_L (by decide +kernel)
theorem s35_S2 : SliceN true s35_R s35_T (dup64 0xff00ff00ff00ff,5,[2, 0, 4, 5, 1]) := mkSlice (w:=0) s35_B s38_B s38_L (by decide +kernel)
theorem s35_S3 : SliceN true s35_R s35_T (dup64 0xf0f0f0f0f0f0f0f,7,[3, 0, 4, 5, 1]) := mkSlice (w:=0) s35_B s22_B s22_L (by decide +kernel)
theorem s35_S4 : SliceN true s35_R s35_T (dup64 0xff000000ff0000,4,[0, 2, 1, 5]) := mkSlice (w:=16) s35_B s21_B s21_L (by decide +kernel)
theorem s35_S5 : SliceN true s35_R s35_T (dup64 0xff00ff00000000,4,[0, 2, 1, 4]) := mkSlice (w:=32) s35_B s21_B s21_L (by decide +kernel)
theorem s35_S6 : SliceN true s35_R s35_T (dup64 0xf0f0f0f00000000,4,[0, 3, 1, 4]) := mkSlice (w:=32) s35_B s21_B s21_L (by decide +kernel)
theorem s35_S7 : SliceN true s35_R s35_T (dup64 0xffff0000ffff,5,[0, 1, 2, 3, 5]) := mkSlice (w:=0) s35_B s39_B s39_L (by decide +kernel)
theorem s35_S8 : SliceN true s35_R s35_T (dup64 0xffffffff,5,[0, 1, 2, 3, 4]) := mkSlice (w:=0) s35_B s39_B s39_L (by decide +kernel)
theorem s35_S9 : SliceN true s35_R s35_T (dup64 65535,4,[0, 2, 1, 3]) := mkSlice (w:=0) s35_B s21_B s21_L (by decide +kernel)
theorem s35_S10 : SliceN true s35_R s35_T (dup64 0xf0f00000f0f0000,4,[0, 3, 1, 5]) := mkSlice (w:=16) s35_B s21_B s21_L (by decide +kernel)
def s35_zAt : Nat → SliceD
  | 0 => (dup64 0xcccccccccccccccc,7,[2,3,0,4,5])
  | 1 => (dup64 0xc0c0c0c0c0c0c0c,6,[3,0,4,5])
  | 2 => (dup64 0xff00ff00ff00ff,5,[2,0,4,5,1])
  | 3 => (dup64 0xf0f0f0f0f0f0f0f,7,[3,0,4,5,1])
  | 4 => (dup64 0xff000000ff0000,4,[0,2,1,5])
  | 5 => (dup64 0xff00ff00000000,4,[0,2,1,4])
  | 6 => (dup64 0xf0f0f0f00000000,4,[0,3,1,4])
  | 7 => (dup64 0xffff0000ffff,5,[0,1,2,3,5])
  | 8 => (dup64 0xffffffff,5,[0,1,2,3,4])
  | 9 => (dup64 65535,4,[0,2,1,3])
  | 10 => (dup64 0xf0f00000f0f0000,4,[0,3,1,5])
  | _ => (0,0,[])
theorem s35_Y : ∀ i < 11, SliceN true s35_R s35_T (s35_zAt i) := by
  intro i hi; interval_cases i
  · exact s35_S0
  · exact s35_S1
  · exact s35_S2
  · exact s35_S3
  · exact s35_S4
  · exact s35_S5
  · exact s35_S6
  · exact s35_S7
  · exact s35_S8
  · exact s35_S9
  · exact s35_S10
noncomputable def s35_cT : BTree (Nat × List (Nat × Nat × Nat)) := TN (TN (TN (
  TL [(0,[]),(1,[]),(2,[]),(0,[(3,1,2)]),(0,[(0,1,2)]),(3,[(0,0,1)]),(1,[(0,0,1)]),(4,[])]) (
  TL [(0,[(1,1,3)]),(0,[(1,1,4),(0,5,3)]),(0,[(2,1,4)]),(0,[(3,1,3)]),(3,[(3,0,2)]),(0,[(0,3,4)]),(3,[(0,2,3)]),(0,[(0,3,4),(1,3,4)])])) (
  TL [(8,[]),(3,[(3,0,1)]),(0,[(2,1,2)]),(3,[(2,0,1)]),(0,[(0,2,3)]),(3,[(0,1,2)]),(9,[]),(0,[(1,2,3)])])) (TN (TN (
  TL [(5,[]),(0,[(0,1,2),(1,5,4)]),(6,[]),(0,[(1,1,2)]),(3,[(1,0,1)]),(7,[]),(0,[(1,1,2),(0,5,3)]),(3,[(1,0,1),(0,5,2)])]) (
  TL [(0,[(1,3,4)]),(0,[(2,3,4)])])) (
  TL [(10,[]),(0,[(2,2,4)]),(0,[(3,2,3)]),(3,[(3,1,2)]),(0,[(0,1,3)]),(3,[(0,0,2)]),(1,[(0,0,2)]),(0,[(0,1,3),(1,5,4)])]))
noncomputable def s35_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s35_cT.get (0,[]) i
noncomputable def s35_cutAt (i : Nat) : CutV := mkCutF true s35_zAt (s35_cAt i)
noncomputable def s35_kwT : BTree KwD := TN (TN (
  TL [(49,10,33,26,17,42),(42,17,34,25,10,49),(26,33,18,41,10,49),(42,17,10,49,34,25),(49,10,33,26,48,11),(9,50,8,51,1,58),(49,10,17,42,48,11),(49,10,33,26,32,11)]) (
  TL [(49,10,33,26,1,42),(42,1,10,49,34,9),(37,18,36,51,33,22),(9,18,8,51,1,26),(25,50,24,51,17,58),(5,50,36,51,1,54)])) (
  TL [(9,34,8,51,1,58),(26,33,2,41,10,49),(49,10,17,42,16,11),(9,18,8,51,1,58),(42,17,2,25,10,49),(49,10,48,11,33,26),(5,10,4,11,1,14),(5,50,20,51,1,54)])
noncomputable def s35_kwAt (i : Nat) : KwD := s35_kwT.get (0,0,0,0,0,0) i
noncomputable def s35_kcT : BTree (List Nat) := TN (
  TL [[2,0,3],[4,5,2],[6,5,1],[7,8,9],[10,11,12],[13,0,6],[2,16,17],[5,2,4]]) (
  TL [[19,1,10],[3,2,0],[6,13,0],[6,20,12]])
noncomputable def s35_kcAt (i : Nat) : List Nat := s35_kcT.get [] i
def s35_permAt : Nat → List Nat
  | 0 => []
  | 1 => [4]
  | _ => []
noncomputable def s35_t : FTabs := ⟨42, s35_cutAt, [(5,32),(6,64),(9,512),(49,0x2000000000000),(26,67108864),(42,0x40000000000),(21,2097152),(14,16384),(37,0x2000000000),(22,4194304),(25,33554432),(41,0x20000000000),(38,0x4000000000),(11,2048),(51,0x8000000000000),(54,0x40000000000000),(58,0x400000000000000),(13,8192)], 22, s35_kwAt, 12, s35_kcAt, 2, s35_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s35_W : FTabsP true s35_R s35_T s35_t :=
  ⟨cutsGoodF s35_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s35_T (s35_kwAt j)) 22 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s35_kcAt j).all (fun e => Nat.blt e 22)) 12 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s35_T (s35_permAt j)) 2 0 = true) i (Nat.zero_le i) hi⟩
def s35_st4 (_ : Nat) : List Nat := []
theorem s35_I4 : LevelNF true s35_T 4 0 s35_st4 := by intro j hj; omega
noncomputable def s35_stT5 : BTree (Nat × Nat) := 
  TL [(0x601900400100e,23),(0x600400300100e,26),(0x1b00400300100e,23),(0x1c00400300100e,29),(0x400300200101e,29)]
noncomputable def s35_st5 (i : Nat) : List Nat := getW swAt (s35_stT5.get (0,0) i)
noncomputable def s35_hT5 : BTree (List Nat) := 
  TL [[],[],[],[],[23]]
noncomputable def s35_h5 (i : Nat) : List Nat := s35_hT5.get [] i
noncomputable def s35_chk5 (j : Nat) : Bool := stOKF true s35_T s35_t 4 0 s35_st4 (s35_st5 j) (s35_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s35_C5 : sp s35_chk5 5 0 := span_ok (by decide +kernel)
theorem s35_I5 : LevelNF true s35_T 5 5 s35_st5 := levelStepF s35_B s35_W s35_I4 s35_C5
noncomputable def s35_stT6 : BTree (Nat × Nat) := TN (
  TL [(0x401f00300100e,94214),(0x600400300100e,94240),(0x400300100e021,94214),(0x400300100e022,94214),(0x1c00400300100e,94214),(0x600400300100e,118807),(0x400300100e023,94214),(0x6004024002001,23)]) (
  TL [(0x6004003002001,37),(0x26004003002001,23),(0x6019004002001,23),(0x6004003002001,26),(0x1b004003002001,23),(0x4003002027001,94214),(0x400300200101e,94214),(0x1c004003002001,29)])
noncomputable def s35_st6 (i : Nat) : List Nat := getW swAt (s35_stT6.get (0,0) i)
noncomputable def s35_hT6 : BTree (List Nat) := TN (
  TL [[2,0xea668443a98a0b,4099089],[0,0xfa2c503a9b114],[],[],[0,61454868],[0,61454610],[],[0x9008006003007,0xfa200803e8b80,0xfa2e2c03e8b8a]]) (
  TL [[0x900800a00b,4098944],[61456,4098944],[0x101f00900300e008,94238,61442944],[0x100e02000900800b,3,61447040],[0x2200801700b009,61451136],[0x900800e],[0x8009001,0xea7285003e8c01],[0x2801700e00b008,0xea72a0c3a9bb80]])
noncomputable def s35_h6 (i : Nat) : List Nat := s35_hT6.get [] i
noncomputable def s35_chk6 (j : Nat) : Bool := stOKF true s35_T s35_t 5 5 s35_st5 (s35_st6 j) (s35_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s35_C6_0 : sp s35_chk6 8 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s35_C6_1 : sp s35_chk6 8 8 := span_ok (by decide +kernel)
theorem s35_C6 : sp s35_chk6 16 0 := (range_split s35_C6_0 s35_C6_1)
theorem s35_I6 : LevelNF true s35_T 6 16 s35_st6 := levelStepF s35_B s35_W s35_I5 s35_C6
noncomputable def s35_stT7 : BTree (Nat × Nat) := TN (
  TL [(0x600400300100e,23),(0x4003002001028,94214),(0x16004003002001,94214),(0x4003002001029,94214),(0x400300200102a,94214),(0x400300200102b,94214),(0x6004003002001,94223),(0x400300200102c,94214)]) (
  TL [(0x400300200102d,94214),(0x401f003002001,94214),(0x6004003002001,94240),(0x4003002001021,94214),(0x4003002001022,94214),(0x1c004003002001,94214),(0x6004003002001,118807),(0x4003002001023,94214)])
noncomputable def s35_st7 (i : Nat) : List Nat := getW swAt (s35_stT7.get (0,0) i)
noncomputable def s35_hT7 : BTree (List Nat) := TN (
  TL [[4098,0xfa400c03e8802,0xfa201803e9804,0xfa602003e9007,0xea665303a9884c,0xea6ed303a9b24c,0xea685343a9904d,0xea70d343a9aa4d,0xea765383a9c84e,0xea7cd383a9ea4e],[0x1001004005006003,0x9008002,0xea7e8081388c01,0x4e250103aa1204,0x4e270143aa0a05,0xfa202003e8b86],[0x100400200300c00d,0x901100800e,0xfa200803e8b80,0xfa204803e8bcf,0x4e28c483aa1912,0xea8844c03e8813,20491027],[0x100e002003004012,0x9011008,0x4e2d00403e8b81,0xfa2e1803e8803,4098056],[0x1009008013014003,33558540,0xfa2a2003e8b86],[0x100100801501600e,0x17011009003002,0xfbe00c138b401,0xfa402403e9386,4127378],[0x100200e018019008,0x9011003,0xfa400c03e9380,4128787],[0x100101101a00b009,0xe008003002,0x4e2e8101388c01,0xfa6e18138c404,0xfc6e5003e9b8a]]) (
  TL [[0x100100801b01c00e,0x17011009003002,0x4e3281403e8803,0xfa4e18138d405,0xfbe04803e9289],[0x100e01d009008003,0x1700200101e,0xfa46083a98b80,0xea8a82c03e8a82,0x4e370443aa3a11],[0x1009003021019008,69634,0xfbee0c3a99b80,0xfa2e1003e9004,0x4e38c503aa5114],[0x102300800900b003,8193,0xfa2f003aa59c0,0xfbe2283a9ab86],[0x100102500300e008,0x9024002,61455238],[0x100800902700e026,0x3002001011,0xfa260c3a9cb80,0xfc06103aa6a83,0xfbe03c03f3185,61504020],[0x102900b009017008,50339841,0xea9e4483a9db80],[0x100e02a00800b009,0x3002001017,0xfa6f0003e91c0,0xfcaa243a9eb86]])
noncomputable def s35_h7 (i : Nat) : List Nat := s35_hT7.get [] i
noncomputable def s35_chk7 (j : Nat) : Bool := stOKF true s35_T s35_t 6 16 s35_st6 (s35_st7 j) (s35_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s35_C7_0 : sp s35_chk7 8 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s35_C7_1 : sp s35_chk7 8 8 := span_ok (by decide +kernel)
theorem s35_C7 : sp s35_chk7 16 0 := (range_split s35_C7_0 s35_C7_1)
theorem s35_I7 : LevelNF true s35_T 7 16 s35_st7 := levelStepF s35_B s35_W s35_I6 s35_C7
noncomputable def s35_stT8 : BTree (Nat × Nat) := 
  TL [(0x6004003002001,23)]
noncomputable def s35_st8 (i : Nat) : List Nat := getW swAt (s35_stT8.get (0,0) i)
noncomputable def s35_hT8 : BTree (List Nat) := 
  TL [[8193,0xea661083a98b80,0xea6e9083a9a942,0xea7610c3a9cb42,0xea8090c3a9e943,0xea781103aa0b43,0xea7e9103a9f144,0xea861303aa1344,0xea909303aa294c,0xea881343aa4b4c,0xea8e9343aa314d,0xea961383aa534d,0xea9e9383aa694e,61506382]]
noncomputable def s35_h8 (i : Nat) : List Nat := s35_hT8.get [] i
noncomputable def s35_chk8 (j : Nat) : Bool := stOKF true s35_T s35_t 7 16 s35_st7 (s35_st8 j) (s35_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s35_C8 : sp s35_chk8 1 0 := span_ok (by decide +kernel)
theorem s35_I8 : LevelNF true s35_T 8 1 s35_st8 := levelStepF s35_B s35_W s35_I7 s35_C8
theorem s35_L : LowN true s35_R s35_T 9 := lowSearchF s35_B s35_I8 (by omega) (by decide +kernel)

def s75_T : Nat := dup64 0xeeeaeee0eee0eae0
def s75_R : List Nat := [0, 1, 2, 3, 4, 5]
def s75_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,10,26),(5,10,42)]
theorem s75_B : baseOK s75_T s75_R s75_E = true := by decide +kernel
theorem s75_L : LowN false s75_R s75_T 9 := lower_down s35_L

def s41_T : Nat := dup64 0xfeeeeeeafcecece8
def s41_R : List Nat := [0, 1, 2, 3, 4, 5]
def s41_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,2,18),(5,1,33)]
theorem s41_B : baseOK s41_T s41_R s41_E = true := by decide +kernel
theorem s41_S0 : SliceN true s41_R s41_T (dup64 0xffffffff,8,[1, 2, 0, 3, 4]) := mkSlice (w:=0) s41_B s30_B s30_L (by decide +kernel)
def s41_zAt : Nat → SliceD
  | 0 => (dup64 0xffffffff,8,[1,2,0,3,4])
  | _ => (0,0,[])
theorem s41_Y : ∀ i < 1, SliceN true s41_R s41_T (s41_zAt i) := by
  intro i hi; interval_cases i
  · exact s41_S0
noncomputable def s41_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s41_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s41_cT.get (0,[]) i
noncomputable def s41_cutAt (i : Nat) : CutV := mkCutF true s41_zAt (s41_cAt i)
noncomputable def s41_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s41_kcAt (_ : Nat) : List Nat := []
def s41_permAt (_ : Nat) : List Nat := []
noncomputable def s41_t : FTabs := ⟨1, s41_cutAt, [(3,8),(5,32),(10,1024),(18,262144),(33,0x200000000),(28,0x10000000),(6,64),(13,8192),(21,2097152),(38,0x4000000000),(41,0x20000000000),(42,0x40000000000),(49,0x2000000000000),(50,0x4000000000000)], 0, s41_kwAt, 0, s41_kcAt, 0, s41_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s41_W : FTabsP true s41_R s41_T s41_t :=
  ⟨cutsGoodF s41_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s41_T (s41_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s41_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s41_T (s41_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s41_st7 (_ : Nat) : List Nat := []
theorem s41_I7 : LevelNF true s41_T 7 0 s41_st7 := by intro j hj; omega
noncomputable def s41_stT8 : BTree (Nat × Nat) := 
  TL [(0x6004003002001,23)]
noncomputable def s41_st8 (i : Nat) : List Nat := getW swAt (s41_stT8.get (0,0) i)
noncomputable def s41_hT8 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s41_h8 (i : Nat) : List Nat := s41_hT8.get [] i
noncomputable def s41_chk8 (j : Nat) : Bool := stOKF true s41_T s41_t 7 0 s41_st7 (s41_st8 j) (s41_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s41_C8 : sp s41_chk8 1 0 := span_ok (by decide +kernel)
theorem s41_I8 : LevelNF true s41_T 8 1 s41_st8 := levelStepF s41_B s41_W s41_I7 s41_C8
theorem s41_L : LowN true s41_R s41_T 9 := lowSearchF s41_B s41_I8 (by omega) (by decide +kernel)

def s76_T : Nat := dup64 0xfeeeeeeafcecece8
def s76_R : List Nat := [0, 1, 2, 3, 4, 5]
def s76_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,2,18),(5,1,33)]
theorem s76_B : baseOK s76_T s76_R s76_E = true := by decide +kernel
theorem s76_L : LowN false s76_R s76_T 9 := lower_down s41_L

def s42_T : Nat := dup64 0xeeeaece8eeeaece8
def s42_R : List Nat := [0, 1, 2, 3, 4]
def s42_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,1,17)]
theorem s42_B : baseOK s42_T s42_R s42_E = true := by decide +kernel
theorem s42_S0 : SliceN true s42_R s42_T (dup64 0xff00ff00ff00ff,5,[0, 1, 2, 4]) := mkSlice (w:=0) s42_B s31_B s31_L (by decide +kernel)
def s42_zAt : Nat → SliceD
  | 0 => (dup64 0xff00ff00ff00ff,5,[0,1,2,4])
  | _ => (0,0,[])
theorem s42_Y : ∀ i < 1, SliceN true s42_R s42_T (s42_zAt i) := by
  intro i hi; interval_cases i
  · exact s42_S0
noncomputable def s42_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s42_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s42_cT.get (0,[]) i
noncomputable def s42_cutAt (i : Nat) : CutV := mkCutF true s42_zAt (s42_cAt i)
noncomputable def s42_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s42_kcAt (_ : Nat) : List Nat := []
def s42_permAt (_ : Nat) : List Nat := []
noncomputable def s42_t : FTabs := ⟨1, s42_cutAt, [(3,8),(5,32),(10,1024),(17,131072),(6,64),(13,8192),(22,4194304),(25,33554432),(26,67108864)], 0, s42_kwAt, 0, s42_kcAt, 0, s42_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s42_W : FTabsP true s42_R s42_T s42_t :=
  ⟨cutsGoodF s42_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s42_T (s42_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s42_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s42_T (s42_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s42_st4 (_ : Nat) : List Nat := []
theorem s42_I4 : LevelNF true s42_T 4 0 s42_st4 := by intro j hj; omega
noncomputable def s42_stT5 : BTree (Nat × Nat) := 
  TL [(0x6004003002001,0)]
noncomputable def s42_st5 (i : Nat) : List Nat := getW swAt (s42_stT5.get (0,0) i)
noncomputable def s42_hT5 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s42_h5 (i : Nat) : List Nat := s42_hT5.get [] i
noncomputable def s42_chk5 (j : Nat) : Bool := stOKF true s42_T s42_t 4 0 s42_st4 (s42_st5 j) (s42_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s42_C5 : sp s42_chk5 1 0 := span_ok (by decide +kernel)
theorem s42_I5 : LevelNF true s42_T 5 1 s42_st5 := levelStepF s42_B s42_W s42_I4 s42_C5
theorem s42_L : LowN true s42_R s42_T 6 := lowSearchF s42_B s42_I5 (by omega) (by decide +kernel)

def s91_T : Nat := dup64 0xeeeaece8eeeaece8
def s91_R : List Nat := [0, 1, 2, 3, 4]
def s91_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,1,17)]
theorem s91_B : baseOK s91_T s91_R s91_E = true := by decide +kernel
theorem s91_L : LowN false s91_R s91_T 6 := lower_down s42_L

def s67_T : Nat := dup64 0xeaeaeac8eaeaeac8
def s67_R : List Nat := [0, 1, 2, 3, 4]
def s67_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,1,17)]
theorem s67_B : baseOK s67_T s67_R s67_E = true := by decide +kernel
theorem s67_L : LowN false s67_R s67_T 5 := lower_down s20_L

def s87_T : Nat := dup64 0xe8a8e8a8e8a8e8a8
def s87_R : List Nat := [0, 1, 2, 3]
def s87_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
theorem s87_B : baseOK s87_T s87_R s87_E = true := by decide +kernel
theorem s87_L : LowN false s87_R s87_T 5 := lower_down s34_L

def s82_T : Nat := dup64 0xeeeaeae8eeeaeae8
def s82_R : List Nat := [0, 1, 2, 3, 4]
def s82_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem s82_B : baseOK s82_T s82_R s82_E = true := by decide +kernel
theorem s82_L : LowN false s82_R s82_T 8 := lower_down s30_L

def s81_T : Nat := dup64 0xfeeeeeeafeeeeeea
def s81_R : List Nat := [0, 1, 2, 3, 4]
def s81_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10),(4,2,18)]
theorem s81_B : baseOK s81_T s81_R s81_E = true := by decide +kernel
theorem s81_L : LowN false s81_R s81_T 7 := lower_down s36_L

def s77_T : Nat := dup64 0xeaaac888eaaac888
def s77_R : List Nat := [0, 1, 2, 3, 4]
def s77_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,6,14),(4,1,17)]
theorem s77_B : baseOK s77_T s77_R s77_E = true := by decide +kernel
theorem s77_L : LowN false s77_R s77_T 5 := lower_down s38_L

def s83_T : Nat := dup64 0xeae8eae8eae8eae8
def s83_R : List Nat := [0, 1, 2, 3]
def s83_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s83_B : baseOK s83_T s83_R s83_E = true := by decide +kernel
theorem s83_L : LowN false s83_R s83_T 5 := lower_down s31_L

def s47_T : Nat := mk128 0xfefafef0eeeaeee0 0xeeeaeee0ece8ece0
def s47_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def s47_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10),(4,3,19),(5,9,41),(6,9,73)]
theorem s47_B : baseOK s47_T s47_R s47_E = true := by decide +kernel
theorem s47_S0 : SliceN false s47_R s47_T (dup64 0x3333333333333333,8,[0, 2, 5, 6, 3, 4]) := mkSlice (w:=0) s47_B s61_B s61_L (by decide +kernel)
theorem s47_S1 : SliceN false s47_R s47_T (dup64 0x33003300330033,7,[0, 2, 5, 6, 4]) := mkSlice (w:=0) s47_B s69_B s69_L (by decide +kernel)
theorem s47_S2 : SliceN false s47_R s47_T (dup64 0x333300003333,7,[0, 2, 5, 6, 3]) := mkSlice (w:=0) s47_B s69_B s69_L (by decide +kernel)
theorem s47_S3 : SliceN false s47_R s47_T (dup64 0xff00ff00ff00ff,9,[2, 0, 4, 1, 5, 6]) := mkSlice (w:=0) s47_B s74_B s74_L (by decide +kernel)
theorem s47_S4 : SliceN false s47_R s47_T (dup64 0x330000003300,6,[0, 2, 5, 6]) := mkSlice (w:=8) s47_B s70_B s70_L (by decide +kernel)
theorem s47_S5 : SliceN false s47_R s47_T (dup64 0x33000000330000,6,[0, 2, 5, 6]) := mkSlice (w:=16) s47_B s70_B s70_L (by decide +kernel)
theorem s47_S6 : SliceN false s47_R s47_T (dup64 0x555500000000,4,[1, 2, 6, 3]) := mkSlice (w:=32) s47_B s68_B s68_L (by decide +kernel)
theorem s47_S7 : SliceN false s47_R s47_T (mk128 0x555500005555 0,4,[1, 2, 5, 3]) := mkSlice (w:=64) s47_B s68_B s68_L (by decide +kernel)
theorem s47_S8 : SliceN false s47_R s47_T (dup64 0xffffffff,7,[0, 1, 2, 3, 6, 4]) := mkSlice (w:=0) s47_B s85_B s85_L (by decide +kernel)
theorem s47_S9 : SliceN false s47_R s47_T (dup64 0xf0f0f0f,5,[0, 1, 3, 6, 4]) := mkSlice (w:=0) s47_B s73_B s73_L (by decide +kernel)
theorem s47_S10 : SliceN false s47_R s47_T (dup64 0xffffffff00000000,7,[0, 2, 1, 3, 6, 4]) := mkSlice (w:=32) s47_B s92_B s92_L (by decide +kernel)
theorem s47_S11 : SliceN false s47_R s47_T (0xffffffffffffffff,7,[0, 1, 2, 3, 5, 4]) := mkSlice (w:=0) s47_B s85_B s85_L (by decide +kernel)
theorem s47_S12 : SliceN false s47_R s47_T (mk128 0xffffffffffffffff 0,7,[0, 2, 1, 3, 5, 4]) := mkSlice (w:=64) s47_B s92_B s92_L (by decide +kernel)
theorem s47_S13 : SliceN false s47_R s47_T (dup64 16711935,6,[0, 2, 1, 4, 6]) := mkSlice (w:=0) s47_B s86_B s86_L (by decide +kernel)
theorem s47_S14 : SliceN false s47_R s47_T (dup64 0x333300000000,4,[0, 2, 6, 3]) := mkSlice (w:=32) s47_B s68_B s68_L (by decide +kernel)
theorem s47_S15 : SliceN false s47_R s47_T (mk128 0xffffffff00000000 0,5,[2, 0, 3, 1, 4]) := mkSlice (w:=96) s47_B s93_B s93_L (by decide +kernel)
theorem s47_S16 : SliceN false s47_R s47_T (0xffffffff,6,[1, 2, 0, 3, 4]) := mkSlice (w:=0) s47_B s88_B s88_L (by decide +kernel)
theorem s47_S17 : SliceN false s47_R s47_T (dup64 0xffff0000ffff,9,[2, 3, 1, 0, 5, 6]) := mkSlice (w:=0) s47_B s75_B s75_L (by decide +kernel)
theorem s47_S18 : SliceN false s47_R s47_T (0xf0f0f0f0f0f0f0f,5,[0, 1, 3, 5, 4]) := mkSlice (w:=0) s47_B s73_B s73_L (by decide +kernel)
theorem s47_S19 : SliceN false s47_R s47_T (dup64 0xffff0000ffff0000,9,[1, 0, 2, 5, 6, 3]) := mkSlice (w:=16) s47_B s76_B s76_L (by decide +kernel)
theorem s47_S20 : SliceN false s47_R s47_T (dup64 0xffff0000,6,[0, 1, 2, 3, 6]) := mkSlice (w:=16) s47_B s91_B s91_L (by decide +kernel)
theorem s47_S21 : SliceN false s47_R s47_T (mk128 0xf0f0f0f 0,4,[0, 3, 1, 4]) := mkSlice (w:=64) s47_B s68_B s68_L (by decide +kernel)
theorem s47_S22 : SliceN false s47_R s47_T (0xf0f0f0f00000000,4,[0, 3, 1, 4]) := mkSlice (w:=32) s47_B s68_B s68_L (by decide +kernel)
theorem s47_S23 : SliceN false s47_R s47_T (dup64 0xf0f00000f0f0000,5,[0, 1, 3, 5, 6]) := mkSlice (w:=16) s47_B s67_B s67_L (by decide +kernel)
theorem s47_S24 : SliceN false s47_R s47_T (0xff00ff00ff00ff,6,[0, 2, 1, 4, 5]) := mkSlice (w:=0) s47_B s86_B s86_L (by decide +kernel)
theorem s47_S25 : SliceN false s47_R s47_T (16711935,5,[2, 0, 1, 4]) := mkSlice (w:=0) s47_B s87_B s87_L (by decide +kernel)
theorem s47_S26 : SliceN false s47_R s47_T (dup64 0x33003300000000,4,[0, 2, 6, 4]) := mkSlice (w:=32) s47_B s68_B s68_L (by decide +kernel)
theorem s47_S27 : SliceN false s47_R s47_T (dup64 0xff000000ff0000,8,[0, 2, 1, 5, 6]) := mkSlice (w:=16) s47_B s82_B s82_L (by decide +kernel)
theorem s47_S28 : SliceN false s47_R s47_T (dup64 0xff000000ff00,7,[1, 0, 2, 5, 6]) := mkSlice (w:=8) s47_B s81_B s81_L (by decide +kernel)
theorem s47_S29 : SliceN false s47_R s47_T (mk128 0xf0f0f0f00000000 0,4,[0, 3, 1, 4]) := mkSlice (w:=96) s47_B s68_B s68_L (by decide +kernel)
theorem s47_S30 : SliceN false s47_R s47_T (dup64 0x5555000055550000,5,[1, 2, 5, 6, 3]) := mkSlice (w:=16) s47_B s77_B s77_L (by decide +kernel)
theorem s47_S31 : SliceN false s47_R s47_T (0xffff0000,5,[1, 0, 2, 3]) := mkSlice (w:=16) s47_B s83_B s83_L (by decide +kernel)
def s47_zAt : Nat → SliceD
  | 0 => (dup64 0x3333333333333333,8,[0,2,5,6,3,4])
  | 1 => (dup64 0x33003300330033,7,[0,2,5,6,4])
  | 2 => (dup64 0x333300003333,7,[0,2,5,6,3])
  | 3 => (dup64 0xff00ff00ff00ff,9,[2,0,4,1,5,6])
  | 4 => (dup64 0x330000003300,6,[0,2,5,6])
  | 5 => (dup64 0x33000000330000,6,[0,2,5,6])
  | 6 => (dup64 0x555500000000,4,[1,2,6,3])
  | 7 => (mk128 0x555500005555 0,4,[1,2,5,3])
  | 8 => (dup64 0xffffffff,7,[0,1,2,3,6,4])
  | 9 => (dup64 0xf0f0f0f,5,[0,1,3,6,4])
  | 10 => (dup64 0xffffffff00000000,7,[0,2,1,3,6,4])
  | 11 => (0xffffffffffffffff,7,[0,1,2,3,5,4])
  | 12 => (mk128 0xffffffffffffffff 0,7,[0,2,1,3,5,4])
  | 13 => (dup64 16711935,6,[0,2,1,4,6])
  | 14 => (dup64 0x333300000000,4,[0,2,6,3])
  | 15 => (mk128 0xffffffff00000000 0,5,[2,0,3,1,4])
  | 16 => (0xffffffff,6,[1,2,0,3,4])
  | 17 => (dup64 0xffff0000ffff,9,[2,3,1,0,5,6])
  | 18 => (0xf0f0f0f0f0f0f0f,5,[0,1,3,5,4])
  | 19 => (dup64 0xffff0000ffff0000,9,[1,0,2,5,6,3])
  | 20 => (dup64 0xffff0000,6,[0,1,2,3,6])
  | 21 => (mk128 0xf0f0f0f 0,4,[0,3,1,4])
  | 22 => (0xf0f0f0f00000000,4,[0,3,1,4])
  | 23 => (dup64 0xf0f00000f0f0000,5,[0,1,3,5,6])
  | 24 => (0xff00ff00ff00ff,6,[0,2,1,4,5])
  | 25 => (16711935,5,[2,0,1,4])
  | 26 => (dup64 0x33003300000000,4,[0,2,6,4])
  | 27 => (dup64 0xff000000ff0000,8,[0,2,1,5,6])
  | 28 => (dup64 0xff000000ff00,7,[1,0,2,5,6])
  | 29 => (mk128 0xf0f0f0f00000000 0,4,[0,3,1,4])
  | 30 => (dup64 0x5555000055550000,5,[1,2,5,6,3])
  | 31 => (0xffff0000,5,[1,0,2,3])
  | _ => (0,0,[])
theorem s47_Y : ∀ i < 32, SliceN false s47_R s47_T (s47_zAt i) := by
  intro i hi; interval_cases i
  · exact s47_S0
  · exact s47_S1
  · exact s47_S2
  · exact s47_S3
  · exact s47_S4
  · exact s47_S5
  · exact s47_S6
  · exact s47_S7
  · exact s47_S8
  · exact s47_S9
  · exact s47_S10
  · exact s47_S11
  · exact s47_S12
  · exact s47_S13
  · exact s47_S14
  · exact s47_S15
  · exact s47_S16
  · exact s47_S17
  · exact s47_S18
  · exact s47_S19
  · exact s47_S20
  · exact s47_S21
  · exact s47_S22
  · exact s47_S23
  · exact s47_S24
  · exact s47_S25
  · exact s47_S26
  · exact s47_S27
  · exact s47_S28
  · exact s47_S29
  · exact s47_S30
  · exact s47_S31
noncomputable def s47_cT : BTree (Nat × List (Nat × Nat × Nat)) := TN (TN (TN (TN (
  TL [(0,[]),(1,[]),(2,[]),(3,[(0,0,1),(1,6,3)]),(4,[]),(5,[]),(6,[]),(7,[])]) (
  TL [(4,[(1,2,3)]),(17,[(0,0,4),(1,6,3)]),(17,[(0,0,4)]),(17,[(0,0,4),(1,0,4)]),(17,[(1,0,4)]),(30,[]),(19,[(1,2,3)]),(17,[(0,4,5)])])) (
  TL [(17,[]),(17,[(0,3,4),(1,6,2)]),(20,[]),(17,[(0,3,4),(1,6,0)]),(21,[]),(17,[(0,3,4),(1,6,5)]),(17,[(0,3,4)]),(3,[(1,1,4)])])) (TN (
  TL [(2,[(0,2,3)]),(15,[]),(16,[]),(17,[(0,0,3),(1,6,2)]),(18,[]),(19,[(0,1,2),(1,6,0)]),(3,[(0,0,1)]),(19,[(0,1,2)])]) (
  TL [(25,[]),(26,[]),(1,[(0,1,2)]),(27,[]),(28,[(0,2,3)]),(4,[(0,1,2)]),(28,[(0,2,3),(1,2,3)]),(4,[(1,1,2),(0,1,2)])]))) (TN (TN (TN (
  TL [(8,[]),(2,[(0,1,2)]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[])]) (
  TL [(17,[(0,4,5),(1,6,3)]),(17,[(0,4,5),(1,4,5)]),(17,[(1,4,5)]),(31,[])])) (
  TL [(17,[(1,3,4)]),(19,[(1,1,3)]),(17,[(1,3,4),(0,6,0)]),(3,[(1,1,4),(0,6,0)]),(17,[(1,3,5),(0,6,4)]),(22,[]),(23,[]),(24,[])])) (TN (
  TL [(3,[(0,0,1),(1,6,5)]),(17,[(0,0,3),(1,6,5)]),(19,[(0,1,2),(1,6,4)]),(17,[(0,0,3)]),(0,[(1,0,1)]),(3,[(1,0,1)]),(17,[(1,0,3)]),(19,[(1,1,2)])]) (
  TL [(28,[(1,2,3)]),(4,[(1,1,2)]),(28,[(0,3,4)]),(29,[]),(4,[(0,2,3)]),(28,[(0,3,4),(1,3,4)]),(4,[(0,2,3),(1,2,3)]),(28,[(1,3,4)])])))
noncomputable def s47_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s47_cT.get (0,[]) i
noncomputable def s47_cutAt (i : Nat) : CutV := mkCutF false s47_zAt (s47_cAt i)
noncomputable def s47_kwT : BTree KwD := TN (TN (TN (
  TL [(100,9,68,41,36,73),(41,68,44,5,9,100),(73,36,9,100,76,5),(100,9,96,5,36,73),(100,9,96,5,68,41),(100,9,67,5,36,73),(6,104,36,10,2,100),(100,9,68,41,36,10)]) (
  TL [(41,68,9,100,44,5),(73,36,9,100,72,5),(19,36,50,5,17,6),(5,50,1,6,36,19),(100,9,66,5,36,73),(100,9,33,5,36,73),(5,104,4,73,9,100),(100,9,104,5,36,73)])) (TN (
  TL [(19,4,18,5,17,6),(6,9,4,10,2,5),(5,18,1,6,4,19),(100,9,97,5,36,73),(100,9,98,5,36,73),(100,9,34,5,36,10),(41,68,36,73,9,100),(73,36,9,100,68,41)]) (
  TL [(100,9,104,5,68,41),(5,82,4,81,1,6),(5,50,4,49,1,6),(6,9,2,5,36,73),(73,36,9,6,72,5),(41,68,9,100,36,5),(5,104,68,41,9,100),(73,18,72,19,65,10)]))) (TN (TN (
  TL [(10,36,9,100,72,5),(5,18,4,19,1,6),(100,9,34,5,68,41),(41,68,9,100,40,5),(5,18,36,19,1,6),(6,104,68,10,34,100),(41,76,40,73,9,100),(73,44,9,100,72,41)]) (
  TL [(5,104,4,41,9,100),(100,9,34,5,36,73),(5,50,36,19,3,6),(5,50,36,19,1,6),(73,36,9,100,104,5),(5,104,36,41,9,100),(100,9,66,5,68,41),(41,68,9,100,104,5)])) (TN (
  TL [(41,68,40,5,9,100),(41,68,36,5,9,100),(6,9,4,10,3,5),(73,36,9,100,68,5),(73,36,72,5,9,100),(100,9,97,5,68,41),(73,36,76,5,9,100),(100,9,36,73,68,41)]) (
  TL [(6,104,4,10,34,100),(5,50,33,6,4,19),(6,104,4,10,98,100),(5,104,97,100,4,41),(6,104,4,10,66,100),(5,82,65,6,4,19)])))
noncomputable def s47_kwAt (i : Nat) : KwD := s47_kwT.get (0,0,0,0,0,0) i
noncomputable def s47_kcT : BTree (List Nat) := TN (TN (TN (
  TL [[1,0,2],[1,7,8],[9,10,11],[14,0,15],[16,17,18],[22,0,23],[24,0,15],[25,0,23]]) (
  TL [[16,60,61]])) (
  TL [[38,39,27],[40,39,27],[9,41,33],[43,41,44],[45,39,44],[45,39,27],[9,46,47],[40,48,47]])) (TN (
  TL [[25,0,27],[9,1,28,29,19,0],[30,31,32],[9,30,24,19,29,31],[9,3,33],[34,17,35],[9,36,33],[9,37,33]]) (
  TL [[49,3,33],[50,10,11],[9,51,52],[40,48,53],[54,48,47],[9,20,33],[16,56,57],[16,58,59]]))
noncomputable def s47_kcAt (i : Nat) : List Nat := s47_kcT.get [] i
def s47_permAt : Nat → List Nat
  | 0 => []
  | 1 => [5]
  | _ => []
noncomputable def s47_t : FTabs := ⟨76, s47_cutAt, [(5,32),(10,1024),(19,524288),(6,64),(100,mk128 0x1000000000 0),(73,mk128 512 0),(41,0x20000000000),(49,0x2000000000000),(81,mk128 131072 0)], 62, s47_kwAt, 33, s47_kcAt, 2, s47_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s47_W : FTabsP false s47_R s47_T s47_t :=
  ⟨cutsGoodF s47_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s47_T (s47_kwAt j)) 62 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s47_kcAt j).all (fun e => Nat.blt e 62)) 33 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s47_T (s47_permAt j)) 2 0 = true) i (Nat.zero_le i) hi⟩
def s47_st5 (_ : Nat) : List Nat := []
theorem s47_I5 : LevelNF false s47_T 5 0 s47_st5 := by intro j hj; omega
noncomputable def s47_stT6 : BTree (Nat × Nat) := 
  TL [(0x602f02e002001,98352)]
noncomputable def s47_st6 (i : Nat) : List Nat := getW swAt (s47_stT6.get (0,0) i)
noncomputable def s47_hT6 : BTree (List Nat) := 
  TL [[86027]]
noncomputable def s47_h6 (i : Nat) : List Nat := s47_hT6.get [] i
noncomputable def s47_chk6 (j : Nat) : Bool := stOKF false s47_T s47_t 5 0 s47_st5 (s47_st6 j) (s47_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s47_C6 : sp s47_chk6 1 0 := span_ok (by decide +kernel)
theorem s47_I6 : LevelNF false s47_T 6 1 s47_st6 := levelStepF s47_B s47_W s47_I5 s47_C6
noncomputable def s47_stT7 : BTree (Nat × Nat) := TN (
  TL [(0x4003031009001,0x18032006),(0x4003031009001,0x33017006),(0x4003034009001,0x18032006),(0x6004003009001,0x18035017),(0x4003009002001,0x37036006),(0x2f02e003002001,0x18017006),(0x602f031002001,98352),(0x602f003002001,225334)]) (
  TL [(0x402e003002001,0x18030006),(0x6004003038001,98327),(0x6004003002001,225337),(0x6004003002001,225333)])
noncomputable def s47_st7 (i : Nat) : List Nat := getW swAt (s47_stT7.get (0,0) i)
noncomputable def s47_hT7 : BTree (List Nat) := TN (
  TL [[0x600500900a,4108801],[0x600500a,0xfba81c03eca01],[0x600500b00a,4108801],[0x700f011001,4141594],[0x1301200f010007,4141579],[0x1500500b,61442576],[0x102502e03803700b,86063,61442433],[0x103f03103c03e00b,37]]) (
  TL [[77835,61442574],[0x4600800b007],[0x100b02301203c007,77839],[0x101301200f03c010,45091,4141440]])
noncomputable def s47_h7 (i : Nat) : List Nat := s47_hT7.get [] i
noncomputable def s47_chk7 (j : Nat) : Bool := stOKF false s47_T s47_t 6 1 s47_st6 (s47_st7 j) (s47_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s47_C7_0 : sp s47_chk7 8 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s47_C7_1 : sp s47_chk7 4 8 := span_ok (by decide +kernel)
theorem s47_C7 : sp s47_chk7 12 0 := (range_split s47_C7_0 s47_C7_1)
theorem s47_I7 : LevelNF false s47_T 7 12 s47_st7 := levelStepF s47_B s47_W s47_I6 s47_C7
noncomputable def s47_stT8 : BTree (Nat × Nat) := TN (TN (
  TL [(0x403a003009001,0x18017006),(0x6004003009001,0x18032017),(0x6004003009001,208919),(0x3031009002001,0x18017006004),(0x4003009002001,0x18030017006),(0x4003009002001,0x18017036006),(0x4003009002001,0x37018017006),(0x600400303b001,98327)]) (
  TL [(0x6004003002001,0x33017036),(0x4003031002001,0x33017006),(0x6004003002001,0x33030017),(0x4003034002001,0x18032006),(0x6004003002001,0x33017042),(0x2f003031002001,0x18017006),(0x602f003002001,0x18030017),(0x602f003002001,0x18017036)])) (TN (
  TL [(0x6004003002001,245783),(0x600400303d001,98327),(0x403e003002001,0x18017006),(0x6004003002001,258071),(0x4003040002001,0x18017006),(0x6004003002001,98369),(0x4003031002001,0x18032006),(0x4003034002001,0x18017006)]) (
  TL [(0x602f003002001,0x37018017),(0x402e003002001,0x18017006),(0x4003031002001,0x18030006),(0x4003002001043,0x18017006),(0x6004003002001,0x18039017),(0x6004003002001,0x18035017),(0x6004003002001,225334)]))
noncomputable def s47_st8 (i : Nat) : List Nat := getW swAt (s47_stT8.get (0,0) i)
noncomputable def s47_hT8 : BTree (List Nat) := TN (TN (
  TL [[0x1006005004003002,32775,0xfa202003e89c1],[0x1005009003007002,6,0xfa802803e99c1,0xea6223c03ea00b,4110362],[0x6005008003002,0x4e2470403e8941,0xfa201803ea144,0xfaa02803ea009,0xea6613413898ca,0xea6c13803ef14d,4124692],[0x100500f00b00900a,6,0xfca82403f2202,0xea668383a98a0d,4123151],[0xb00f010007,4125198],[0xd01200f009011,0xfae8343a9ba0c,0xea7288c03ef20e],[0x1300f010008007,61458721],[0x101400800b004007,90133,0xfa250403e8940,0x4e2862403e8946,0x4e2c62c138a18a]]) (
  TL [[0x1025007012008011,0x100203000e00d001,0xc006003005,4125056],[0x100100800a025013,0x31006003005002,0xfc86043a99980,20535815],[0x1001008012025010,0x6003005002032,4125056],[0x100100c00700a02e,0x1013006003005002,208914,0xfac6043a9a980,4102277],[0x100e025008012011,0x1005002031013001,24579,0xfae21803ef180],[0x100203503601500b,0x2f00600502502e,0xea7a8503a9d981],[0x102500203902e00b,0x603a005,0xea7a43c03e9981],[0x100501503c03b00b,0x602502e00203d,61471259]])) (TN (
  TL [[0x100801a01900b007,110606,0xfa250403e8940,0x4e2e62403e8946,20496779],[0x100802200900f007,0x2301300b,0xfa650403ea140,0xfa6518138f184,0x4e40628138f989,20515211],[0x101d00700f00900b,0x1002023025001024,0x8006003005,0xfa662003f9985,0x4e4283803e998b],[0x100b00800900f007,0x2600e023,0xfa650403ea140,0xfa6518138f184,0x4e4462c1390189],[0x100402c00900c00b,0x100500202500102b,0x8006003,0x4e4c84803e9987],[0x100e00b00f009008,0x1302d023,0xfd650403ea940,0x4e4e62403fd946,20529547],[0x100100700c00900a,0x1012006003005002,0xf02302e,0xfac6043a98980,4102277],[0x100100900700a00b,0x1008006003005002,49199,4137345]]) (
  TL [[0x103104000b02e025,0x6002041005015,61471001],[0x100b001009042013,0xf00500202301d,0xfba62003f21c0,0xfc863003eb18b,0xea826403a9d98e],[0x104400f00c00900b,37,0xfa661c3aa0981,61467154],[0x100400100b008007,0x1006003005002009,0x4600e00c,0xea8680404041c1],[0x104900700803c012,0x100200f00b023001,0xd009003005,61483546],[0x103c00d009012011,0x100200b02300700f,0xc006003005,0xea8e8683a9b980],[0x100c00b00f009007,0x2301001304a,0xfd65043a9c940,0xff65183aa2984,0xea7e62c3aa3989]]))
noncomputable def s47_h8 (i : Nat) : List Nat := s47_hT8.get [] i
noncomputable def s47_chk8 (j : Nat) : Bool := stOKF false s47_T s47_t 7 12 s47_st7 (s47_st8 j) (s47_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s47_C8_0 : sp s47_chk8 8 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s47_C8_1 : sp s47_chk8 8 8 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s47_C8_2 : sp s47_chk8 8 16 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s47_C8_3 : sp s47_chk8 7 24 := span_ok (by decide +kernel)
theorem s47_C8 : sp s47_chk8 31 0 := (range_split s47_C8_0 (range_split s47_C8_1 (range_split s47_C8_2 s47_C8_3)))
theorem s47_I8 : LevelNF false s47_T 8 31 s47_st8 := levelStepF s47_B s47_W s47_I7 s47_C8
noncomputable def s47_stT9 : BTree (Nat × Nat) := TN (
  TL [(0x4003009002001,0x18017006),(0x4003002001044,0x18017006),(0x4045003002001,0x18017006),(0x4003002001046,0x18017006),(0x6004003002001,0x18047017),(0x403a003002001,0x18017006),(0x6004003002001,0x18032017),(0x6004003002001,208919)]) (
  TL [(0x602f003002001,98327),(0x4003031002001,0x18017006),(0x6004003002001,0x18030017),(0x6004003002001,0x18017036),(0x6004003002001,0x37018017)])
noncomputable def s47_st9 (i : Nat) : List Nat := getW swAt (s47_stT9.get (0,0) i)
noncomputable def s47_hT9 : BTree (List Nat) := TN (
  TL [[0x100c009003002001,0x600500e00d,0x4e2270803e8802,0xfaa01803ea005,0xea6672c3a989c8,0xea687303a9b20b,0xfa20343a9aa0c,0x4e2a734138a0cd,0xfaa04403ea010,0xea725503a9b854,0xea745543a9c055,0xea7a56c3a9d85b],[0x100b017008004007,0x1003005001018016,0x1c00e00d00c009,0x4e2800403e8941,0x4e2860c3a9fa01,0xea84814138a185,0xea82818138a186,0xfa252003e8947,0x4e2864003e894d,0x4e28644000a851,20492690],[0x100902001f01e01d,0xe00d00c,0x4e2270003e8940,0xfa611403e8841,0xfa411803f2145,0xfa251c03f5946,0x4e2a62003e8948,0x4e2262c03e994b,0x4e2263003e914c,0xfa6040138c98e,0xfa605003e9011,0x4e344501388894,0x4e3625403e9015,0xfd606c138e115],[0x100b00800f009007,0x1003005002001023,0x1302700e006,0xea86804138e9c1,0xea8e8183aa29c2,0xfa652003ea147,0xfa6534138f18b,0x4e46644138f990,20515218],[0x100902801200c007,0x100102902300f010,0xd00300201302a,0xfc850403ea140,0xff651c138f084,0x4e4a634139218c,0xea9846c3aa4890],[0x1006005003002001,0xe00d00c009,0xfa20043a98980,0x4e2820803e8802,0xfa6114138a982,0xfa411803fd945,0xfa60400400146,0xfa605003e9011,0xff606c03e9015],[0x100300c002007001,0x1013006005009012,13,0xfa65043a99980,0x4e52214138f884,0xea9e2403aa688f,61509850],[0x100500e003002001,6,0x4e281043a9a980,0x4e461101388941,0x4e541141392144,0xeaaa5343aa984d,0xeab21503aac04e]]) (
  TL [[0x34002005,0x4e32504138b041,0x4e4a5101390844,0x4e5a5141396045,0xeaba5343aad84d,0xeabc5383aae04e,0xeac25503aaf854],[0x100b01300f00a009,0x2300e006005043,0xeac66043a9b940,0x4e5c61c03e9942,0xea9a62c03e9948,0xeab66483aa998c,61548948],[0x100901200c00b007,0x104702301000f039,0x5002001032045,0xfa65043a9c940,0xfa651c3ab3885,0xeaba6343aaa98c,0x625c3ab288f,0x4e5e3680003197,26843],[0x101100f00b00d009,0x6005023048,0xfd65043a9d940,0xff651c3ab4984,0xeaa462c3ab598a,0xeabe6343aa898c,0x4e5e640139818f,0xeada86c1398991],[0x101300803100c007,0x100f01000e00d009,0x204c00104b023,0xfd65043a9e940,0xeac263403fd947,0xc6600001898,61565209]])
noncomputable def s47_h9 (i : Nat) : List Nat := s47_hT9.get [] i
noncomputable def s47_chk9 (j : Nat) : Bool := stOKF false s47_T s47_t 8 31 s47_st8 (s47_st9 j) (s47_h9 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s47_C9_0 : sp s47_chk9 8 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s47_C9_1 : sp s47_chk9 5 8 := span_ok (by decide +kernel)
theorem s47_C9 : sp s47_chk9 13 0 := (range_split s47_C9_0 s47_C9_1)
theorem s47_I9 : LevelNF false s47_T 9 13 s47_st9 := levelStepF s47_B s47_W s47_I8 s47_C9
noncomputable def s47_stT10 : BTree (Nat × Nat) := 
  TL [(0x6004003002001,98327)]
noncomputable def s47_st10 (i : Nat) : List Nat := getW swAt (s47_stT10.get (0,0) i)
noncomputable def s47_hT10 : BTree (List Nat) := 
  TL [[0x1006003005002001,135220,0xea661043a98940,0xea6e1103a9a941,0xea701143a9c944,0xea765183a9d145,0xea806243a9e949,0xea7e6283a9f14a,0xea861343aa098b,0xea881383aa294d,0xea8e1503aa314e,61491540]]
noncomputable def s47_h10 (i : Nat) : List Nat := s47_hT10.get [] i
noncomputable def s47_chk10 (j : Nat) : Bool := stOKF false s47_T s47_t 9 13 s47_st9 (s47_st10 j) (s47_h10 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s47_C10 : sp s47_chk10 1 0 := span_ok (by decide +kernel)
theorem s47_I10 : LevelNF false s47_T 10 1 s47_st10 := levelStepF s47_B s47_W s47_I9 s47_C10
theorem s47_L : LowN false s47_R s47_T 11 := lowSearchF s47_B s47_I10 (by omega) (by decide +kernel)

def stopT : Nat := s0_T
theorem stopB : baseOK stopT [0, 1, 2, 3, 4, 5, 6] s0_E = true := s0_B
theorem stopL : LowN true [0, 1, 2, 3, 4, 5, 6] stopT 10 := s0_L
def target : (Fin 7 → Bool) → Bool := fun x => (mk128 73466133144211743 1230908898317636383 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5,6]
def graph : Sig := W stopT
theorem graph_proper : proper graph := (baseOK_ok stopB).prop
def sample (r : Row) (i : Fin 7) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 7 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [←theList,List.map_ofFn]; rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem theTable : ∀ r : Row, bit r (neg graph) = target (sample r) := by unfold target; decide +kernel
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates theInputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sampled]; rfl
theorem physical_true (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x)=target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true graph k theInputs.toFinset := by
  have b := baseOK_ok stopB
  have goalEq : (execute C.gates theInputs).getD C.output zero = neg graph := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j,hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable r).symm)
  have out := get_rep (u:=true) (execute C.gates theInputs) C.output
  rw [goalEq] at out; unfold Repr at out; rw [nrm_neg] at out
  have pg : bit 0 graph = false := by change bit 0 (W stopT) = false; have := b.plain; unfold plainWord at this; simpa using this
  rw [nrm_id pg] at out
  obtain ⟨k,S,hk,run,sub⟩ := extract (u:=true) C.gates theInputs legal (by simp) graph_proper (out.resolve_right (fun h => h graph_proper))
  have ns : theInputs.all plainWord = true := b.plainR
  rw [nrm_map ns] at sub
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r,s,hd,iso⟩ := b.ess a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem excludes {u : Bool} {L : Nat} (low : LowN u [0,1,2,3,4,5,6] stopT L) : ∀ k, k < L → ¬Live u graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit; omega
theorem mtopL : LowN false [0, 1, 2, 3, 4, 5, 6] stopT 11 := s47_L
theorem hmon_step (r1 r2 : Row) (gs : List Gate) (w : List Sig)
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hnm : ∀ g ∈ gs, isNot g = false)
    (hw : ∀ a ∈ w, bit r1 a = true → bit r2 a = true) :
    ∀ a ∈ execute gs w, bit r1 a = true → bit r2 a = true := by
  induction gs generalizing w with
  | nil => exact hw
  | cons g gs ih =>
    apply ih (w ++ [gv w g]) (fun x hx => hleg x (by simp [hx])) (fun x hx => hnm x (by simp [hx]))
    intro a ha h1; rcases List.mem_append.mp ha with ha | ha
    · exact hw a ha h1
    · rw [List.mem_singleton.mp ha] at h1 ⊢
      have hgl := hleg g (by simp); have hgn := hnm g (by simp)
      have hgd : ∀ i, bit r1 (w.getD i zero) = true → bit r2 (w.getD i zero) = true := by
        intro i hi; rw [List.getD_eq_getElem?_getD] at hi ⊢; cases hx : w[i]? with
        | none => rw [hx] at hi; simp [bit_zero] at hi
        | some v => rw [hx] at hi; exact hw v (List.mem_of_getElem? hx) hi
      obtain ⟨op, ins⟩ := g; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hgl
      rcases hgl.1 with rfl | rfl | rfl
      · rcases ins with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · simp [gv, bit_one]
        · simp [gv, bit_prime, bit_one] at h1 ⊢; exact hgd i h1
        · simp [gv, bit_prime, bit_one] at h1 ⊢; exact ⟨hgd i h1.1, hgd j h1.2⟩
        · have := hgl.2; simp at this
      · rcases ins with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · simp [gv, bit_zero] at h1
        · simp [gv, bit_prime, bit_zero] at h1 ⊢; exact hgd i h1
        · simp [gv, bit_prime, bit_zero] at h1 ⊢; rcases h1 with h1 | h1; exact Or.inl (hgd i h1); exact Or.inr (hgd j h1)
        · have := hgl.2; simp at this
      · simp [isNot] at hgn
theorem execute_append (gs1 gs2 : List Gate) (w : List Sig) :
    execute (gs1 ++ gs2) w = execute gs2 (execute gs1 w) := by
  induction gs1 generalizing w with
  | nil => rfl
  | cons g gs1 ih => exact ih (w ++ [gv w g])
theorem split_one_not (gs : List Gate) (h : gs.countP isNot = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ isNot g = true ∧ (∀ q ∈ pre, isNot q = false) ∧ (∀ q ∈ post, isNot q = false) := by
  induction gs with
  | nil => simp at h
  | cons g gs ih =>
    cases hg : isNot g
    · rw [List.countP_cons, hg] at h; simp at h
      obtain ⟨pre, g', post, rfl, hg', hpre, hpost⟩ := ih h
      refine ⟨g :: pre, g', post, rfl, hg', ?_, hpost⟩
      intro q hq; rcases List.mem_cons.mp hq with rfl | hq; exact hg; exact hpre q hq
    · rw [List.countP_cons, hg] at h; simp at h
      refine ⟨[], g, gs, rfl, hg, by simp, ?_⟩
      exact h
theorem getD_mon {w : List Sig} {r1 r2 : Row} {i : Nat}
    (hw : ∀ a ∈ w, bit r1 a = true → bit r2 a = true) (h1 : bit r1 (w.getD i zero) = true) :
    bit r2 (w.getD i zero) = true := by
  rw [List.getD_eq_getElem?_getD] at h1 ⊢; cases hx : w[i]? with
  | none => rw [hx] at h1; simp [bit_zero] at h1
  | some v => rw [hx] at h1; exact hw v (List.mem_of_getElem? hx) h1
theorem in_0_false : ∀ a ∈ theInputs, bit ⟨0,by omega⟩ a = false := by
  intro a ha; simp only [theInputs, rootsW, List.map, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [bit_W]; decide)
theorem in_0_le (r : Row) : ∀ a ∈ theInputs, bit ⟨0,by omega⟩ a = true → bit r a = true := fun a ha h1 => by rw [in_0_false a ha] at h1; exact Bool.noConfusion h1
theorem in_127_true : ∀ a ∈ theInputs, bit ⟨127,by omega⟩ a = true := by
  intro a ha; simp only [theInputs, rootsW, List.map, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [bit_W]; decide)
theorem in_le_127 (r : Row) : ∀ a ∈ theInputs, bit r a = true → bit ⟨127,by omega⟩ a = true := fun a ha _ => in_127_true a ha
theorem g_bit0 : bit ⟨0,by omega⟩ graph = false := by unfold graph; rw [bit_W]; decide
theorem g_bit127 : bit ⟨127,by omega⟩ graph = true := by unfold graph; rw [bit_W]; decide
theorem tooSmall (h : PEqualNP.MetaComplexity.HasCircuitSize 7 target 11) : False := by
  classical
  obtain ⟨C,legal,hs,correct⟩ := h
  have hs' : C.gates.length ≤ 11 := hs
  have goalEq : (execute C.gates theInputs).getD C.output zero = neg graph := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j,hj⟩
    exact (theEval C legal C.output r).trans ((correct (sample r)).trans (theTable r).symm)
  have hsum : C.gates.countP isNot + C.gates.countP (fun g => !isNot g) = C.gates.length := by
    induction C.gates with
    | nil => rfl
    | cons g gs ih => cases hg : isNot g <;> simp [List.countP_cons, hg] <;> omega
  by_cases hge2 : 2 ≤ C.gates.countP isNot
  · obtain ⟨k,hk,run⟩ := physical_true C legal correct
    exact excludes (u:=true) (L:=10) stopL k (by omega) run
  · by_cases h0 : C.gates.countP isNot = 0
    · have hnm : ∀ g ∈ C.gates, isNot g = false := by
        intro g hg; cases hgn : isNot g; rfl; exfalso
        have := List.countP_pos_iff.mpr ⟨g, hg, hgn⟩; omega
      have hout := hmon_step ⟨0,by omega⟩ ⟨127,by omega⟩ C.gates theInputs legal hnm (in_0_le ⟨127,by omega⟩)
      have h1 : bit ⟨0,by omega⟩ ((execute C.gates theInputs).getD C.output zero) = true := by rw [goalEq, bit_neg, g_bit0]; rfl
      have h2 := getD_mon hout h1; rw [goalEq, bit_neg, g_bit127] at h2; exact Bool.noConfusion h2
    · have h1 : C.gates.countP isNot = 1 := by omega
      obtain ⟨pre, g, post, hgs, hgn, hpre, hpost⟩ := split_one_not C.gates h1
      have hlen_pre : pre.length ≤ 10 := by
        have := congrArg List.length hgs; simp at this; omega
      have hleg_pre : ∀ q ∈ pre, q.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 := fun q hq => legal q (hgs ▸ by simp [hq])
      have hleg_post : ∀ q ∈ post, q.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 := fun q hq => legal q (hgs ▸ by simp [hq])
      have hleg_g : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2 := legal g (hgs ▸ by simp)
      have hg_op : g.op = GateOp.not := by cases ho : g.op <;> simp [isNot, ho] at hgn ⊢
      have hex : execute C.gates theInputs = execute post (execute pre theInputs ++ [gv (execute pre theInputs) g]) := by
        rw [hgs, execute_append]; rfl
      obtain ⟨op, ins⟩ := g; simp only [] at hg_op; subst hg_op
      cases ins with
      | nil =>
        have hstep : ∀ a ∈ execute pre theInputs ++ [gv (execute pre theInputs) ⟨.not, []⟩], bit ⟨0,by omega⟩ a = true → bit ⟨127,by omega⟩ a = true := by
          intro a ha h0a; rcases List.mem_append.mp ha with ha | ha
          · exact hmon_step ⟨0,by omega⟩ ⟨127,by omega⟩ pre theInputs hleg_pre hpre (in_0_le ⟨127,by omega⟩) a ha h0a
          · rw [List.mem_singleton.mp ha]; simp [gv, neg_laws, bit_one]
        have hout := hmon_step ⟨0,by omega⟩ ⟨127,by omega⟩ post _ hleg_post hpost hstep
        have hb1 : bit ⟨0,by omega⟩ ((execute post (execute pre theInputs ++ [gv (execute pre theInputs) ⟨.not, []⟩])).getD C.output zero) = true := by
          rw [←hex, goalEq, bit_neg, g_bit0]; rfl
        have hb2 := getD_mon hout hb1; rw [←hex, goalEq, bit_neg, g_bit127] at hb2; exact Bool.noConfusion hb2
      | cons i rest =>
        have hgv : gv (execute pre theInputs) ⟨.not, i :: rest⟩ = neg ((execute pre theInputs).getD i zero) := rfl
        have heq_a : (execute pre theInputs).getD i zero = graph := by
          apply bit_ext; intro r
          have h0r := hmon_step ⟨0,by omega⟩ r pre theInputs hleg_pre hpre (in_0_le r)
          have hr63 := hmon_step r ⟨127,by omega⟩ pre theInputs hleg_pre hpre (in_le_127 r)
          cases hgr : bit r graph
          · cases har : bit r ((execute pre theInputs).getD i zero)
            · rfl
            · exfalso
              have ha63 := getD_mon hr63 har
              have hstep : ∀ v ∈ execute pre theInputs ++ [gv (execute pre theInputs) ⟨.not, i :: rest⟩], bit r v = true → bit ⟨127,by omega⟩ v = true := by
                intro v hv hrv; rcases List.mem_append.mp hv with hv | hv
                · exact hr63 v hv hrv
                · rw [List.mem_singleton.mp hv, hgv, bit_neg, har] at hrv; exact Bool.noConfusion hrv
              have hout := hmon_step r ⟨127,by omega⟩ post _ hleg_post hpost hstep
              have hb1 : bit r ((execute post (execute pre theInputs ++ [gv (execute pre theInputs) ⟨.not, i :: rest⟩])).getD C.output zero) = true := by
                rw [←hex, goalEq, bit_neg, hgr]; rfl
              have hb2 := getD_mon hout hb1; rw [←hex, goalEq, bit_neg, g_bit127] at hb2; exact Bool.noConfusion hb2
          · cases har : bit r ((execute pre theInputs).getD i zero)
            · exfalso
              have ha0 : bit ⟨0,by omega⟩ ((execute pre theInputs).getD i zero) = false := by
                cases h0a : bit ⟨0,by omega⟩ ((execute pre theInputs).getD i zero)
                · rfl
                · have := getD_mon h0r h0a; rw [har] at this; exact Bool.noConfusion this
              have hstep : ∀ v ∈ execute pre theInputs ++ [gv (execute pre theInputs) ⟨.not, i :: rest⟩], bit ⟨0,by omega⟩ v = true → bit r v = true := by
                intro v hv h0v; rcases List.mem_append.mp hv with hv | hv
                · exact h0r v hv h0v
                · rw [List.mem_singleton.mp hv, hgv, bit_neg, har]; rfl
              have hout := hmon_step ⟨0,by omega⟩ r post _ hleg_post hpost hstep
              have hb1 : bit ⟨0,by omega⟩ ((execute post (execute pre theInputs ++ [gv (execute pre theInputs) ⟨.not, i :: rest⟩])).getD C.output zero) = true := by
                rw [←hex, goalEq, bit_neg, g_bit0]; rfl
              have hb2 := getD_mon hout hb1; rw [←hex, goalEq, bit_neg, hgr] at hb2; exact Bool.noConfusion hb2
            · rfl
        have b := baseOK_ok stopB
        have out := get_rep (u:=false) (execute pre theInputs) i
        rw [heq_a] at out; unfold Repr at out; simp only [nrm_false] at out
        obtain ⟨k, S, hk, run, sub⟩ := extract (u:=false) pre theInputs hleg_pre (fun _ => hpre) graph_proper (out.resolve_right (fun h => h graph_proper))
        have ns : theInputs.all plainWord = true := b.plainR
        rw [nrm_map ns] at sub
        have eq : S = theInputs.toFinset := by
          ext a; constructor
          · exact fun h => List.mem_toFinset.mpr (sub a h)
          · intro ha; obtain ⟨r, s, hd, iso⟩ := b.ess a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
        have le := List.countP_le_length (p := fun g => !isNot g) (l := pre)
        exact excludes (u:=false) (L:=11) mtopL k (by omega) (eq ▸ run)

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 16]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [17]⟩], 18⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 12 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by unfold target; decide +kernel⟩

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 12 ≤ t := by
  intro t h
  by_contra! small
  obtain ⟨C, legal, size, eval⟩ := h
  exact tooSmall ⟨C, legal, by omega, eval⟩

end PEqualNP.Outside.V_meta_96646__k12_aux

theorem PEqualNP.Outside.V_meta_96646__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (1355210956196344839166904740609463071 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (1355210956196344839166904740609463071 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_96646__k12_aux.upper, PEqualNP.Outside.V_meta_96646__k12_aux.lower⟩
