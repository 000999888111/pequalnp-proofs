import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130053__k12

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
  · simp only [cost,ite_eq_left h,ite_eq_left (this.mpr h)]
  · simp only [cost,ite_eq_right h,ite_eq_right (fun x => h (this.mp x))]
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
      simp [eqv]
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
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all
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
def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2
def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws
def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 0xffffffffffffffff
def xN : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000
  | 5 => 0xffffffff00000000
  | _ => 0x0000000000000000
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
    rw [nbeq h0,nbeq h1,nbeq h2,ite_eq_right h0,ite_eq_right h1,ite_eq_right h2]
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
  Nat.beq m 0 || Nat.beq m d || (bif u then P.any (fun x => Nat.beq x m || Nat.beq x (Nat.xor d m)) else P.any (Nat.beq m))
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
    rw [cost,ite_eq_left c]
    exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  rw [←rf_land dom v]
  cases u
  · simp only [av,Bool.cond_false,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with (h | h) | ⟨x,hx,h⟩
    · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h]; exact hP x hx
  · simp only [av,Bool.cond_true,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with (h | h) | ⟨x,hx,h | h⟩
    · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
    · rw [←Nat.eq_of_beq_eq_true h]; exact hP x hx
    · have e := hP x hx
      rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
      have e' := avail_inv rfl e
      rwa [inv_inv'] at e'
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
        rw [Bool.cond_true] at hv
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
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) : CutV → Bool
  | (d, L, p, P) =>
    let kp := Nat.add k p
    Nat.blt kp (Nat.add L (Nat.add rest.length 3)) &&
    let sc := Nat.add L (Nat.add (Nat.add (sumc d rest) (cn d z)) (Nat.add (keepC d ka a) (keepC d kb b)))
    Nat.blt kp sc &&
    (bif av u d P z then true else Nat.blt (Nat.add kp 1) sc && av u d P a && av u d P b) &&
    keepB u d P ka a && keepB u d P kb b && rest.all (av u d P)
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
  · rw [kept,ite_eq_left rfl,mass_cons]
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
  rcases c with ⟨d,L,p,P⟩
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩ := hc
  simp only [cutEval,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨_,⟨⟨⟨⟨hkp,hzb⟩,h2⟩,h3⟩,h1⟩⟩ := h
  have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' P ∧ Available u bank' (RF f (nb o a b)) ∧
      k + q < L + ((sumc d rest + cn d (nb o a b)) + (keepC d ka a + keepC d kb b)) := by
    cases hz : av u d P (nb o a b)
    · rw [hz,Bool.cond_false,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq] at hzb
      obtain ⟨next,n1,n2,n3,_⟩ := pay_nb o a b ho hr hP (av_ok dom hP hzb.1.2) (av_ok dom hP hzb.2)
      exact ⟨_,next,n1,n2,n3,hzb.1.1⟩
    · exact ⟨_,bank,hr,hP,av_ok dom hP hz,Nat.blt_eq.mp hkp⟩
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
  dsimp at *; omega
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
    simp only [same,Bool.cond_false,Bool.or_eq_true,Bool.not_eq_true'] at hx
    rcases hx with hx | hx
    · rw [hx] at hp; exact Bool.noConfusion hp
    · rw [hx] at hn; exact Bool.noConfusion hn
  · obtain ⟨v,hv,hne⟩ := live_row_difference run (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W,bit_W,t1,t2]; simp)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    apply hne
    rw [bit_W,bit_W]
    simpa only [same,Bool.cond_true,beq_iff_eq] using hx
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
      · rw [ite_eq_left h] at e2 ⊢
        exact e2
      · rw [ite_eq_right h] at e1 ⊢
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
  · rw [hc,Bool.cond_false] at h3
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
  · rw [hc,Bool.cond_true] at h3
    have v := (H.valid own).2
    rw [bit_W,bit_W] at v
    rw [v.1,v.2] at h3
    exact Bool.noConfusion h3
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
    · simp only [Bool.cond_false,List.mem_cons,ih]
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
inductive RTree (α : Type)
  | empty
  | leaf (v : α)
  | node (l r : RTree α)
def RTree.get? {α : Type} : RTree α → Nat → Option α
  | .empty, _ => none
  | .leaf v, _ => some v
  | .node l r, i => bif Nat.beq (Nat.land i 1) 0 then l.get? (Nat.shiftRight i 1) else r.get? (Nat.shiftRight i 1)
def RTree.All {α : Type} (P : α → Prop) : RTree α → Prop
  | .empty => True
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P
theorem RTree.get_all {α : Type} {P : α → Prop} {t : RTree α} (h : t.All P) {i : Nat} {v : α}
    (hg : t.get? i = some v) : P v := by
  induction t generalizing i with
  | empty => cases hg
  | leaf x => cases hg; exact h
  | node l r ihl ihr =>
    unfold RTree.get? at hg
    cases hb : Nat.beq (Nat.land i 1) 0
    · rw [hb, Bool.cond_false] at hg; exact ihr h.2 hg
    · rw [hb, Bool.cond_true] at hg; exact ihl h.1 hg
def RTree.allB {α : Type} (p : α → Bool) : RTree α → Bool
  | .empty => true
  | .leaf v => p v
  | .node l r => l.allB p && r.allB p
theorem RTree.allB_ok {α : Type} {p : α → Bool} {t : RTree α} (h : t.allB p = true) :
    t.All (fun v => p v = true) := by
  induction t with
  | empty => trivial
  | leaf v => exact h
  | node l r ihl ihr =>
    simp only [RTree.allB, Bool.and_eq_true] at h
    exact ⟨ihl h.1, ihr h.2⟩
def RTree.map {α β : Type} (f : α → β) : RTree α → RTree β
  | .empty => .empty
  | .leaf v => .leaf (f v)
  | .node l r => .node (l.map f) (r.map f)
theorem RTree.all_map {α β : Type} {f : α → β} {P : α → Prop} {Q : β → Prop} {t : RTree α}
    (ht : t.All P) (hf : ∀ x, P x → Q (f x)) : (t.map f).All Q := by
  induction t with
  | empty => trivial
  | leaf v => exact hf v ht
  | node l r ihl ihr => exact ⟨ihl ht.1, ihr ht.2⟩
inductive BTree (α : Type)
  | leaf (xs : List α)
  | node (l r : BTree α)
def BTree.get {α : Type} : BTree α → Nat → List α
  | .leaf xs, _ => xs
  | .node l r, i => bif Nat.beq (Nat.land i 1) 0 then l.get (Nat.shiftRight i 1) else r.get (Nat.shiftRight i 1)
def h6Aux (acc : Nat) : List Nat → Nat
  | [] => Nat.land acc 63
  | x :: xs =>
    let v := Nat.land (Nat.xor (Nat.shiftRight x 13) (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 43) (Nat.shiftRight x 59)))) 63
    h6Aux (Nat.land (Nat.xor (Nat.mul acc 3) v) 63) xs
def h6 (s : List Nat) : Nat := h6Aux 0 s
abbrev Tabs := Nat × Nat × RTree CutV × RTree (Nat × Nat) × RTree KwD
def Tabs.nc (t : Tabs) : Nat := t.1
def Tabs.ns (t : Tabs) : Nat := t.2.1
def Tabs.cuts (t : Tabs) : RTree CutV := t.2.2.1
def Tabs.seps (t : Tabs) : RTree (Nat × Nat) := t.2.2.2.1
def Tabs.kws (t : Tabs) : RTree KwD := t.2.2.2.2
abbrev StP := List Nat × List Nat
def hintOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.beq i 0 then
    let kid := kidN rest a b z ka kb
    (next.get (h6 kid)).any (fun p => beqL kid p.1)
  else bif Nat.blt (i - 1) t.ns then (match t.seps.get? (i - 1) with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt (i - 1 - t.ns) t.nc then (match t.cuts.get? (i - 1 - t.ns) with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else (match t.kws.get? (i - 1 - t.ns - t.nc) with
    | some q => !u && Nat.beq (kidN rest a b z ka kb).length (k+1) && kwList (kidN rest a b z ka kb) q
    | none => false)
def kidOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  Nat.blt k (Nat.add (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) 0) ||
  hints.any (hintOK u k next t rest a b z kk.1 kk.2)
def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  (opsOf u).all fun o =>
    let z := nb o p.1 p.2.1
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      keeps.all (kidOK u k next t p.2.2 hints p.1 p.2.1 z)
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
def stOK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : List Nat × List Nat) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  (pairs st.1).all (fun pr => pairOK u k next t st.1 pr st.2)
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  t.cuts.All (CutP u R T) ∧ t.seps.All (fun q => sepOK T q = true) ∧ t.kws.All (fun q => kwOK T q = true)
theorem TabsP.c {u R T t} (h : TabsP u R T t) : t.cuts.All (CutP u R T) := h.1
theorem TabsP.s {u R T t} (h : TabsP u R T t) : t.seps.All (fun q => sepOK T q = true) := h.2.1
theorem TabsP.k {u R T t} (h : TabsP u R T t) : t.kws.All (fun q => kwOK T q = true) := h.2.2
theorem cutsGoodT {u R T} {Z : List SliceD} {C : RTree (Nat × List (Nat × Nat × Nat))}
    (hZ : ∀ s ∈ Z, SliceN u R T s)
    (hC : C.allB (fun c => Nat.blt c.1 Z.length) = true) : (C.map (mkCut u Z)).All (CutP u R T) := by
  refine RTree.all_map (RTree.allB_ok hC) ?_
  intro q hq
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using hq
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
def LevelNT (u : Bool) (T k : Nat) (D : BTree StP) : Prop :=
  ∀ b, ∀ p ∈ D.get b, Impossible u (W T) k ((p.1).map W).toFinset
theorem stStep {u R T E t k next st} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : LevelNT u T k next)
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
  have hx : pairOK u k next t st.1 p st.2 = true := List.all_eq_true.mp hz p hp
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
    rcases hk with hk | hk
    · exfalso
      rw [Nat.blt_eq] at hk
      have : k < p.2.2.length + (bl ja + bl jb) + 0 := hk
      omega
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hk
      unfold hintOK at hi
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^64 := by
        intro x hx
        have hx' : x = nb o p.1 p.2.1 ∨ x ∈ st.1 := by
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
      cases h0 : Nat.beq i 0
      · rw [h0,Bool.cond_false] at hi
        cases h1 : Nat.blt (i - 1) t.ns
        · rw [h1,Bool.cond_false] at hi
          cases h2 : Nat.blt (i - 1 - t.ns) t.nc
          · rw [h2,Bool.cond_false] at hi
            cases hg : t.kws.get? (i - 1 - t.ns - t.nc) with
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
                    · rw [Bool.cond_false,List.length_cons,ih,List.length_cons]
                    · rfl
                unfold kidN kidW
                cases ja <;> cases jb <;> simp [kept,il]
              subst hu
              exact kw_sound nd' sz sub q (RTree.get_all ht.k hg) hkw
          · rw [h2,Bool.cond_true] at hi
            cases hg : t.cuts.get? (i - 1 - t.ns) with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some c =>
              rw [hg] at hi
              exact cut_sound (RTree.get_all ht.c hg) (opk ho4) nk hi
        · rw [h1,Bool.cond_true] at hi
          cases hg : t.seps.get? (i - 1) with
          | none => rw [hg] at hi; exact Bool.noConfusion hi
          | some q =>
            rw [hg] at hi
            exact sep_sound (RTree.get_all ht.s hg) hi
      · rw [h0,Bool.cond_true] at hi
        obtain ⟨q, hq, e⟩ := List.any_eq_true.mp hi
        rw [←kid_fin, beqL_ok e]
        exact hn _ q hq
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
def bad2 (f : Nat → Bool) : List Nat → Option (List Nat)
  | [] => some []
  | x :: xs =>
    match bad2 f xs with
    | none => none
    | some bs =>
      bif f x then some bs
      else match bs with
        | [] => some [x]
        | [y] => some [x, y]
        | _ => none
theorem bad2_ok {f : Nat → Bool} {l bs : List Nat} (h : bad2 f l = some bs) :
    ∀ x ∈ l, x ∉ bs → f x = true := by
  induction l generalizing bs with
  | nil => intro x hx; cases hx
  | cons a xs ih =>
    unfold bad2 at h
    cases hb : bad2 f xs with
    | none => rw [hb] at h; cases h
    | some bs' =>
      rw [hb] at h; dsimp at h
      cases hfa : f a
      · rw [hfa, Bool.cond_false] at h
        cases bs' with
        | nil =>
          injection h with h; subst h; intro x hx hnx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact False.elim (hnx (by simp))
          · exact ih hb x hx (by simp)
        | cons y ys =>
          cases ys with
          | nil =>
            injection h with h; subst h; intro x hx hnx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact False.elim (hnx (by simp))
            · exact ih hb x hx (fun hxy => hnx (by simp at hxy ⊢; right; exact hxy))
          | cons _ _ => cases h
      · rw [hfa, Bool.cond_true] at h
        injection h with h; subst h; intro x hx hnx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hfa
        · exact ih hb x hx hnx
def allIn2 (a b : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => (Nat.beq x a || Nat.beq x b) && allIn2 a b xs
theorem allIn2_ok {a b : Nat} {bs : List Nat} (h : allIn2 a b bs = true) :
    ∀ x ∈ bs, x = a ∨ x = b := by
  induction bs with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    simp only [allIn2, Bool.and_eq_true, Bool.or_eq_true] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1.imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true
    · exact ih h.2 x hx
theorem not_mem1_ok {x : Nat} {l : List Nat} (h : !(mem1 x l) = true) : x ∉ l := by
  intro hm
  have : mem1 x l = true := List.any_eq_true.mpr ⟨x, hm, Nat.beq_refl x⟩
  rw [this] at h; exact Bool.noConfusion h
theorem sumc_perm {d : Nat} {l1 l2 : List Nat} (hp : l1.Perm l2) : sumc d l1 = sumc d l2 := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [sumc, ih]
  | swap x y l => simp only [sumc, Nat.add_eq]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
def splitHints (t : Tabs) : List Nat → Bool × List (Nat × Nat) × List CutV × List KwD
  | [] => (false, [], [], [])
  | i :: hs =>
    let r := splitHints t hs
    bif Nat.beq i 0 then (true, r.2.1, r.2.2.1, r.2.2.2)
    else bif Nat.blt (i - 1) t.ns then
      match t.seps.get? (i - 1) with
      | some q => (r.1, q :: r.2.1, r.2.2.1, r.2.2.2)
      | none => r
    else bif Nat.blt (i - 1 - t.ns) t.nc then
      match t.cuts.get? (i - 1 - t.ns) with
      | some c => (r.1, r.2.1, c :: r.2.2.1, r.2.2.2)
      | none => r
    else
      match t.kws.get? (i - 1 - t.ns - t.nc) with
      | some q => (r.1, r.2.1, r.2.2.1, q :: r.2.2.2)
      | none => r
theorem splitHints_ok {t : Tabs} {hs : List Nat} :
    ((splitHints t hs).1 = true → ∃ i ∈ hs, Nat.beq i 0 = true) ∧
    (∀ q ∈ (splitHints t hs).2.1, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = true ∧ t.seps.get? (i - 1) = some q) ∧
    (∀ c ∈ (splitHints t hs).2.2.1, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = false ∧ Nat.blt (i - 1 - t.ns) t.nc = true ∧ t.cuts.get? (i - 1 - t.ns) = some c) ∧
    (∀ q ∈ (splitHints t hs).2.2.2, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = false ∧ Nat.blt (i - 1 - t.ns) t.nc = false ∧ t.kws.get? (i - 1 - t.ns - t.nc) = some q) := by
  induction hs with
  | nil => simp [splitHints]
  | cons i hs ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    have lift0 : (splitHints t hs).1 = true → ∃ j ∈ i :: hs, Nat.beq j 0 = true :=
      fun h => let ⟨j, hj, e⟩ := h0 h; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift1 : ∀ q ∈ (splitHints t hs).2.1, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = true ∧ t.seps.get? (j - 1) = some q :=
      fun q hq => let ⟨j, hj, e⟩ := h1 q hq; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift2 : ∀ c ∈ (splitHints t hs).2.2.1, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = false ∧ Nat.blt (j - 1 - t.ns) t.nc = true ∧ t.cuts.get? (j - 1 - t.ns) = some c :=
      fun c hc => let ⟨j, hj, e⟩ := h2 c hc; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift3 : ∀ q ∈ (splitHints t hs).2.2.2, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = false ∧ Nat.blt (j - 1 - t.ns) t.nc = false ∧ t.kws.get? (j - 1 - t.ns - t.nc) = some q :=
      fun q hq => let ⟨j, hj, e⟩ := h3 q hq; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    unfold splitHints
    cases hi0 : Nat.beq i 0
    · simp only [Bool.cond_false]
      cases hi1 : Nat.blt (i - 1) t.ns
      · simp only [Bool.cond_false]
        cases hi2 : Nat.blt (i - 1 - t.ns) t.nc
        · simp only [Bool.cond_false]
          cases hg : t.kws.get? (i - 1 - t.ns - t.nc) with
          | none => exact ⟨lift0, lift1, lift2, lift3⟩
          | some q0 =>
            refine ⟨lift0, lift1, lift2, fun q hq => ?_⟩
            rcases List.mem_cons.mp hq with rfl | hq
            · exact ⟨i, List.mem_cons_self .., hi0, hi1, hi2, hg⟩
            · exact lift3 q hq
        · simp only [Bool.cond_true]
          cases hg : t.cuts.get? (i - 1 - t.ns) with
          | none => exact ⟨lift0, lift1, lift2, lift3⟩
          | some c0 =>
            refine ⟨lift0, lift1, fun c hc => ?_, lift3⟩
            rcases List.mem_cons.mp hc with rfl | hc
            · exact ⟨i, List.mem_cons_self .., hi0, hi1, hi2, hg⟩
            · exact lift2 c hc
      · simp only [Bool.cond_true]
        cases hg : t.seps.get? (i - 1) with
        | none => exact ⟨lift0, lift1, lift2, lift3⟩
        | some q0 =>
          refine ⟨lift0, fun q hq => ?_, lift2, lift3⟩
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨i, List.mem_cons_self .., hi0, hi1, hg⟩
          · exact lift1 q hq
    · simp only [Bool.cond_true]
      exact ⟨fun _ => ⟨i, List.mem_cons_self .., hi0⟩, lift1, lift2, lift3⟩
abbrev SepS := (Nat × Nat) × List Nat
abbrev CutS := Nat × Nat × Nat × List Nat × List Nat × Nat
abbrev SepP := (Nat × Nat) × Bool × Bool
abbrev CutP0 := Nat × Nat × Nat × List Nat × Nat × Nat × Bool × Bool
def mkSepsS (u : Bool) (s : List Nat) (ss : List (Nat × Nat)) : List SepS :=
  ss.filterMap fun q => match bad2 (same u q) s with | some bs => some (q, bs) | none => none
def mkCutsS (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) : List CutS :=
  let sLen1 := Nat.add s.length 1
  cs.filterMap fun c => match c with
    | (d, L, pr, P) =>
      bif Nat.blt (Nat.add k pr) (Nat.add L sLen1) then
        match bad2 (av u d P) s with | some bs => some (d, L, pr, P, bs, sumc d s) | none => none
      else none
def mkSepsP (a b : Nat) (sepsS : List SepS) : List SepP :=
  sepsS.filterMap fun q => bif allIn2 a b q.2 then some (q.1, !(mem1 a q.2), !(mem1 b q.2)) else none
def mkCutsP (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      bif allIn2 a b bs then some (d, Nat.add k pr, Nat.add L tot, P, cn d a, cn d b, !(mem1 a bs), !(mem1 b bs)) else none
def mkSepsZ (u : Bool) (z : Nat) (sepsP : List SepP) : List (Bool × Bool) :=
  sepsP.filterMap fun q => bif same u q.1 z then some q.2 else none
def mkCutsZ (u : Bool) (z : Nat) (cutsP : List CutP0) : List (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  cutsP.filterMap fun c => match c with
    | (d, kp, lt, P, ca, cb, ava, avb) =>
      let ltz := Nat.add lt (cn d z)
      bif Nat.blt kp ltz then
        let avz := av u d P z
        bif avz || (ava && avb) then some (kp, ltz, ca, cb, ava, avb, avz) else none
      else none
def pairOKF (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  let a := p.1; let b := p.2.1; let rest := p.2.2
  let sepsP := mkSepsP a b sepsS
  let cutsP := mkCutsP k a b cutsS
  (opsOf u).all fun o =>
    let z := nb o a b
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      let sepsZ := mkSepsZ u z sepsP
      sepsZ.any (fun q => q.1 && q.2) ||
        let remK := keeps.filter fun kk =>
          !(Nat.blt k (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) ||
            sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
        remK.isEmpty ||
          let cutsZ := mkCutsZ u z cutsP
          remK.all fun kk =>
            cutsZ.any (fun c => match c with
              | (kp, ltz, ca, cb, ava, avb, avz) =>
                (!kk.1 || ava) && (!kk.2 || avb) &&
                Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
                  (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz) ||
            (un && (let kid := kidN rest a b z kk.1 kk.2; (next.get (h6 kid)).any (fun q => beqL kid q.1))) ||
            (!u && !kws.isEmpty && (let kid := kidN rest a b z kk.1 kk.2; Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid)))
def stOKF (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKF u k next sh.1 (mkSepsS u st.1 sh.2.1) (mkCutsS u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem pairs_perm : ∀ (l : List Nat), ∀ q ∈ pairs l, (q.1 :: q.2.1 :: q.2.2).Perm l
  | [], _, hq => by cases hq
  | x :: xs, q, hq => by
    simp only [pairs, List.mem_append, List.mem_map] at hq
    rcases hq with ⟨⟨y, r⟩, hy, rfl⟩ | ⟨⟨a, b, r⟩, hab, rfl⟩
    · have hp1 : ∀ (m : List Nat), ∀ pr ∈ picks m, (pr.1 :: pr.2).Perm m := by
        intro m; induction m with
        | nil => intro pr hpr; cases hpr
        | cons z zs ihz =>
          intro pr hpr; simp only [picks, List.mem_cons, List.mem_map] at hpr
          rcases hpr with rfl | ⟨⟨w, rw_⟩, hw, rfl⟩
          · exact List.Perm.refl _
          · exact (List.Perm.swap _ _ _).trans ((ihz _ hw).cons z)
      exact (hp1 xs _ hy).cons x
    · have h1 := (pairs_perm xs (a, b, r) hab).cons x
      exact ((List.Perm.swap x b r).cons a).trans ((List.Perm.swap x a (b :: r)).trans h1)
theorem stOKF_sound {u T t k next st} (h : stOKF u T t k next st = true) :
    stOK u T t k next st = true := by
  unfold stOKF at h; simp only [Bool.and_eq_true] at h
  obtain ⟨⟨ha, hT⟩, hpairs⟩ := h
  unfold stOK; simp only [Bool.and_eq_true, ha, hT, true_and]
  obtain ⟨nd, _⟩ := asc_nodup ha
  obtain ⟨hsh0, hsh1, hsh2, hsh3⟩ := splitHints_ok (t := t) (hs := st.2)
  rw [List.all_eq_true]; intro p hp
  have hpf := List.all_eq_true.mp hpairs p hp
  have hperm : (p.1 :: p.2.1 :: p.2.2).Perm st.1 := pairs_perm st.1 p hp
  have hndp : (p.1 :: p.2.1 :: p.2.2).Nodup := hperm.nodup_iff.mpr nd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hndp
  have hlen : p.2.2.length + 2 = st.1.length := by have := hperm.length_eq; simp at this; omega
  unfold pairOK; unfold pairOKF at hpf; rw [List.all_eq_true] at hpf ⊢
  intro o ho; have hfo := hpf o ho; simp only [Bool.or_eq_true] at hfo ⊢
  rcases hfo with ((hz | h0) | hf) | hrest
  · exact Or.inl (Or.inl (Or.inl hz))
  · exact Or.inl (Or.inl (Or.inr h0))
  · exact Or.inl (Or.inr hf)
  · right; rw [List.all_eq_true]; intro kk hkk; simp only [kidOK, Bool.or_eq_true]
    cases hbud : Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2)))
    · right
      let sepsZ := mkSepsZ u (nb o p.1 p.2.1) (mkSepsP p.1 p.2.1 (mkSepsS u st.1 (splitHints t st.2).2.1))
      have sep_hit : ∀ qr ∈ sepsZ, (!kk.1 || qr.1) && (!kk.2 || qr.2) = true →
          st.2.any (hintOK u k next t p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) kk.1 kk.2) = true := by
        intro qr hqr hqok
        simp only [sepsZ, mkSepsZ, mkSepsP, mkSepsS, List.mem_filterMap] at hqr
        obtain ⟨⟨q0, sa, sb⟩, ⟨⟨q1, bs⟩, ⟨q2, hq2, hbad⟩, hall⟩, hsz⟩ := hqr
        cases hbd : bad2 (same u q2) st.1 with
        | none => rw [hbd] at hbad; cases hbad
        | some bs' =>
          rw [hbd] at hbad; cases hbad
          cases ha2 : allIn2 p.1 p.2.1 bs with
          | false => rw [ha2, Bool.cond_false] at hall; cases hall
          | true =>
            rw [ha2, Bool.cond_true] at hall; cases hall
            cases hsz' : same u q1 (nb o p.1 p.2.1) with
            | false => rw [hsz', Bool.cond_false] at hsz; cases hsz
            | true =>
              rw [hsz', Bool.cond_true] at hsz; cases hsz
              obtain ⟨i, hi, hi0, hi1, hg⟩ := hsh1 q1 hq2
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_true, hg, sepEval, hsz', true_and, Bool.and_eq_true]
              simp only [Bool.and_eq_true] at hqok
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · cases hkk1 : kk.1
                · rfl
                · rw [hkk1] at hqok
                  have h1 : !(mem1 p.1 bs) = true := by simpa using hqok.1
                  simpa using bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h1)
              · cases hkk2 : kk.2
                · rfl
                · rw [hkk2] at hqok
                  have h2 : !(mem1 p.2.1 bs) = true := by simpa using hqok.2
                  simpa using bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h2)
              · rw [List.all_eq_true]; intro x hx
                apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                · exact hndp.1.2 hx
                · exact hndp.2.1 hx
      rcases hrest with hsepsAll | hrest
      · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hsepsAll
        simp only [Bool.and_eq_true] at hqok
        exact sep_hit qr hqr (by simp [hqok.1, hqok.2])
      · cases hseps1 : sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2))
        · have hmemRem : kk ∈ keeps.filter (fun kk =>
              !(Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2))) ||
                sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))) := by
            rw [List.mem_filter]; refine ⟨hkk, ?_⟩; simp only [hbud, Bool.false_or, hseps1, Bool.not_false]
          rcases hrest with hempty | hallRem
          · rw [List.isEmpty_iff] at hempty; rw [hempty] at hmemRem; cases hmemRem
          · have hkk_ok := List.all_eq_true.mp hallRem kk hmemRem
            simp only [Bool.or_eq_true] at hkk_ok
            rcases hkk_ok with (hcut | hnext) | hkw
            · obtain ⟨cz, hcz, hczok⟩ := List.any_eq_true.mp hcut
              simp only [mkCutsZ, mkCutsP, mkCutsS, List.mem_filterMap] at hcz
              obtain ⟨⟨d, kp, lt, P, ca, cb, ava, avb⟩, ⟨⟨d1, L, pr, P1, bs, tot⟩, ⟨⟨d2, L2, pr2, P2⟩, hc2, hbad⟩, hall⟩, hczm⟩ := hcz
              cases hlt0 : Nat.blt (Nat.add k pr2) (Nat.add L2 (Nat.add st.1.length 1)) with
              | false => rw [hlt0, Bool.cond_false] at hbad; cases hbad
              | true =>
                rw [hlt0, Bool.cond_true] at hbad
                cases hbd : bad2 (av u d2 P2) st.1 with
                | none => rw [hbd] at hbad; cases hbad
                | some bs' =>
                  rw [hbd] at hbad; cases hbad
                  cases ha2 : allIn2 p.1 p.2.1 bs with
                  | false => rw [ha2, Bool.cond_false] at hall; cases hall
                  | true =>
                    rw [ha2, Bool.cond_true] at hall; cases hall
                    cases hlt1 : Nat.blt (Nat.add k pr2) (Nat.add (Nat.add L2 (sumc d2 st.1)) (cn d2 (nb o p.1 p.2.1))) with
                    | false => rw [hlt1, Bool.cond_false] at hczm; cases hczm
                    | true =>
                      rw [hlt1, Bool.cond_true] at hczm
                      cases hav0 : av u d2 P2 (nb o p.1 p.2.1) || (!(mem1 p.1 bs) && !(mem1 p.2.1 bs)) with
                      | false => rw [hav0, Bool.cond_false] at hczm; cases hczm
                      | true =>
                        rw [hav0, Bool.cond_true] at hczm; cases hczm
                        obtain ⟨i, hi, hi0, hi1, hi2, hg⟩ := hsh2 (d2, L2, pr2, P2) hc2
                        rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
                        simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_false, hi2, Bool.cond_true, hg, cutEval, Bool.and_eq_true]
                        have hsum : sumc d2 st.1 = cn d2 p.1 + cn d2 p.2.1 + sumc d2 p.2.2 := by
                          rw [←sumc_perm hperm]; simp only [sumc, Nat.add_eq]; omega
                        have hrest_av : p.2.2.all (av u d2 P2) = true := by
                          rw [List.all_eq_true]; intro x hx
                          apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                          intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                          · exact hndp.1.2 hx
                          · exact hndp.2.1 hx
                        simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.add_eq] at hczok hlt0
                        have hka : keepB u d2 P2 kk.1 p.1 = true := by
                          cases hkk1 : kk.1
                          · rfl
                          · rw [hkk1] at hczok
                            have h1 : !(mem1 p.1 bs) = true := by simpa using hczok.1.1
                            simpa [keepB] using bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h1)
                        have hkb : keepB u d2 P2 kk.2 p.2.1 = true := by
                          cases hkk2 : kk.2
                          · rfl
                          · rw [hkk2] at hczok
                            have h2 : !(mem1 p.2.1 bs) = true := by simpa using hczok.1.2
                            simpa [keepB] using bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h2)
                        have hsc : (bif av u d2 P2 (nb o p.1 p.2.1) then k + pr2 else k + pr2 + 1) <
                            L2 + ((sumc d2 p.2.2 + cn d2 (nb o p.1 p.2.1)) + (keepC d2 kk.1 p.1 + keepC d2 kk.2 p.2.1)) := by
                          have h1 := hczok.2
                          cases hkk1 : kk.1 <;> cases hkk2 : kk.2 <;> simp only [hkk1, hkk2, keepC, Bool.cond_true, Bool.cond_false] at h1 ⊢ <;> omega
                        refine ⟨?_, ⟨⟨⟨⟨?_, ?_⟩, hka⟩, hkb⟩, hrest_av⟩⟩
                        · rw [Nat.blt_eq]; simp only [Nat.add_eq]; omega
                        · rw [Nat.blt_eq]; simp only [Nat.add_eq]
                          cases havz : av u d2 P2 (nb o p.1 p.2.1) <;> simp only [havz, Bool.cond_true, Bool.cond_false] at hsc <;> omega
                        · cases havz : av u d2 P2 (nb o p.1 p.2.1)
                          · rw [havz, Bool.false_or, Bool.and_eq_true] at hav0
                            simp only [havz, Bool.cond_false, Bool.and_eq_true, Nat.blt_eq, Nat.add_eq] at hsc ⊢
                            exact ⟨⟨hsc, bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hav0.1)⟩,
                              bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hav0.2)⟩
                          · rfl
            · simp only [Bool.and_eq_true] at hnext
              obtain ⟨i, hi, hi0⟩ := hsh0 hnext.1
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_true]; exact hnext.2
            · simp only [Bool.and_eq_true] at hkw
              obtain ⟨q, hq, hqok⟩ := List.any_eq_true.mp hkw.2.2
              obtain ⟨i, hi, hi0, hi1, hi2, hg⟩ := hsh3 q hq
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_false, hi2, Bool.cond_false, hg, Bool.and_eq_true]
              exact ⟨⟨hkw.1.1, hkw.2.1⟩, hqok⟩
        · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hseps1
          exact sep_hit qr hqr hqok
    · exact Or.inl (by simpa [Nat.add_zero] using hbud)
def stK {α : Type} (n : Nat) (f : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f m) (Nat.succ n)
theorem stK_eq {α : Type} (n : Nat) (f : Nat → α) : stK n f = f n := by
  cases n <;> rfl
def avF (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  stK (Nat.land v d) fun m =>
    Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (P.any (Nat.beq m))
          (stK (Nat.xor d m) fun dm => P.any (fun x => Nat.beq x m || Nat.beq x dm)) u)
        true (Nat.beq m d))
      true (Nat.beq m 0)
theorem avF_eq (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : avF u d P v = av u d P v := by
  unfold avF av
  dsimp only
  simp only [stK_eq]
  cases h0 : Nat.beq (Nat.land v d) 0 <;> cases hd : Nat.beq (Nat.land v d) d <;> cases u <;> simp [h0, hd]
def cnF (d v : Nat) : Nat :=
  stK (Nat.land v d) fun m =>
    Bool.rec (motive := fun _ => Nat)
      (Bool.rec (motive := fun _ => Nat) 0 1 (Nat.beq m d))
      1 (Nat.beq m 0)
theorem cnF_eq (d v : Nat) : cnF d v = cn d v := by
  unfold cnF cn
  dsimp only
  simp only [stK_eq]
  cases h0 : Nat.beq (Nat.land v d) 0 <;> cases hd : Nat.beq (Nat.land v d) d <;> simp [h0, hd]
def btreeGetF {α : Type} : BTree α → Nat → List α
  | .leaf xs, _ => xs
  | .node l r, i => stK i fun i =>
    Bool.rec (motive := fun _ => List α)
      (btreeGetF r (Nat.shiftRight i 1))
      (btreeGetF l (Nat.shiftRight i 1))
      (Nat.beq (Nat.land i 1) 0)
theorem btreeGetF_eq {α : Type} (t : BTree α) (i : Nat) : btreeGetF t i = t.get i := by
  induction t generalizing i with
  | leaf xs => rfl
  | node l r ihl ihr =>
    unfold btreeGetF BTree.get
    rw [stK_eq]
    cases Nat.beq (Nat.land i 1) 0 <;> simp [ihl, ihr]
def h6AuxF (acc : Nat) : List Nat → Nat
  | [] => Nat.land acc 63
  | x :: xs =>
    stK (Nat.land (Nat.xor (Nat.mul acc 3)
      (Nat.land (Nat.xor (Nat.shiftRight x 13) (Nat.xor (Nat.shiftRight x 29)
        (Nat.xor (Nat.shiftRight x 43) (Nat.shiftRight x 59)))) 63)) 63) fun acc' =>
      h6AuxF acc' xs
theorem h6AuxF_eq (acc : Nat) (l : List Nat) : h6AuxF acc l = h6Aux acc l := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    unfold h6AuxF h6Aux
    rw [stK_eq]
    exact ih _
def sumcF (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cnF d v) (sumcF d l)
theorem sumcF_eq (d : Nat) (l : List Nat) : sumcF d l = sumc d l := by
  induction l with
  | nil => rfl
  | cons v l ih => simp [sumcF, sumc, cnF_eq, ih]
def mkCutsSF (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) : List CutS :=
  let sLen1 := Nat.add s.length 1
  cs.filterMap fun c => match c with
    | (d, L, pr, P) =>
      Bool.rec (motive := fun _ => Option CutS) none
        (match bad2 (avF u d P) s with | some bs => some (d, L, pr, P, bs, sumcF d s) | none => none)
        (Nat.blt (Nat.add k pr) (Nat.add L sLen1))
theorem mkCutsSF_eq (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) :
    mkCutsSF u k s cs = mkCutsS u k s cs := by
  unfold mkCutsSF mkCutsS
  dsimp only
  congr 1; funext c
  rcases c with ⟨d, L, pr, P⟩
  have hav : avF u d P = av u d P := funext (avF_eq u d P)
  cases h : Nat.blt (Nat.add k pr) (Nat.add L (Nat.add s.length 1)) <;> simp [h, hav, sumcF_eq]
def mkCutsPF (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      Bool.rec (motive := fun _ => Option CutP0) none
        (some (d, Nat.add k pr, Nat.add L tot, P, cnF d a, cnF d b, !(mem1 a bs), !(mem1 b bs)))
        (allIn2 a b bs)
theorem mkCutsPF_eq (k a b : Nat) (cutsS : List CutS) :
    mkCutsPF k a b cutsS = mkCutsP k a b cutsS := by
  unfold mkCutsPF mkCutsP
  congr 1; funext c
  rcases c with ⟨d, L, pr, P, bs, tot⟩
  cases h : allIn2 a b bs <;> simp [h, cnF_eq]
def mkCutsZF (u : Bool) (z : Nat) (cutsP : List CutP0) : List (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  cutsP.filterMap fun c => match c with
    | (d, kp, lt, P, ca, cb, ava, avb) =>
      stK (Nat.add lt (cnF d z)) fun ltz =>
        Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
          (let avz := avF u d P z
           Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
             (some (kp, ltz, ca, cb, ava, avb, avz)) (avz || (ava && avb)))
          (Nat.blt kp ltz)
theorem mkCutsZF_eq (u : Bool) (z : Nat) (cutsP : List CutP0) :
    mkCutsZF u z cutsP = mkCutsZ u z cutsP := by
  unfold mkCutsZF mkCutsZ
  congr 1; funext c
  rcases c with ⟨d, kp, lt, P, ca, cb, ava, avb⟩
  dsimp only
  simp only [stK_eq, cnF_eq, avF_eq]
  cases Nat.blt kp (Nat.add lt (cn d z))
  · rfl
  · cases av u d P z <;> cases ava <;> cases avb <;> rfl
def pairOKK (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  let a := p.1; let b := p.2.1; let rest := p.2.2
  let sepsP := mkSepsP a b sepsS
  let cutsP := mkCutsPF k a b cutsS
  (opsOf u).all fun o =>
    stK (nb o a b) fun z =>
      mem1 z s || Nat.beq z 0 || Nat.beq z full ||
        let sepsZ := mkSepsZ u z sepsP
        sepsZ.any (fun q => q.1 && q.2) ||
          let remK := keeps.filter fun kk =>
            !(Nat.blt k (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) ||
              sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
          remK.isEmpty ||
            let cutsZ := mkCutsZF u z cutsP
            remK.all fun kk =>
              cutsZ.any (fun c => match c with
                | (kp, ltz, ca, cb, ava, avb, avz) =>
                  (!kk.1 || ava) && (!kk.2 || avb) &&
                  Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
                    (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz) ||
              (let kid := kidN rest a b z kk.1 kk.2
               (un && stK (h6AuxF 0 kid) fun hk => (btreeGetF next hk).any (fun q => beqL kid q.1)) ||
               (!u && !kws.isEmpty && (Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid))))
theorem pairOKK_eq (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) :
    pairOKK u k next un sepsS cutsS kws s p = pairOKF u k next un sepsS cutsS kws s p := by
  unfold pairOKK pairOKF
  dsimp only
  simp only [mkCutsPF_eq]
  congr 1; funext o
  simp only [stK_eq, mkCutsZF_eq, h6AuxF_eq, btreeGetF_eq, h6, Bool.or_assoc]
def stOKK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKK u k next sh.1 (mkSepsS u st.1 sh.2.1) (mkCutsSF u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem stOKK_eq (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) :
    stOKK u T t k next st = stOKF u T t k next st := by
  unfold stOKK stOKF
  simp only [mkCutsSF_eq]
  congr 1; congr 1; funext p
  exact pairOKK_eq ..
def stOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (p : StP) : Bool :=
  stOKK u T t k next p
def levelOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (D : List StP) : Bool :=
  D.all (stOKP u T t k next)
theorem levelLeaf {u R T E t k next xs} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hI : LevelNT u T k next) (h : levelOKP u T t k next xs = true) :
    LevelNT u T (k+1) (.leaf xs) := by
  intro _ p hp
  exact stStep hB ht hI (stOKF_sound (stOKK_eq u T t k next p ▸ List.all_eq_true.mp h p hp))
theorem levelEmpty {u T k} : LevelNT u T k (.leaf []) := by
  intro _ _ hp; cases hp
theorem levelNode {u T k l r} (hl : LevelNT u T k l) (hr : LevelNT u T k r) :
    LevelNT u T k (.node l r) := by
  intro b p hp
  unfold BTree.get at hp
  cases hb : Nat.beq (Nat.land b 1) 0
  · rw [hb, Bool.cond_false] at hp; exact hr _ p hp
  · rw [hb, Bool.cond_true] at hp; exact hl _ p hp
theorem lowSearchT {u R T E K D} (hB : baseOK T R E = true) (hI : LevelNT u T K D)
    (b : Nat) (h : (D.get b).any (fun p => beqL (R.map xN) (p.1)) = true) : LowN u R T (K+1) := by
  apply lowOf hB
  obtain ⟨q, hq, e⟩ := List.any_eq_true.mp h
  have := hI b q hq
  rw [←beqL_ok e] at this
  simpa only [rootsW,List.map_map,Function.comp_def] using this
def wiresLe (r s : Row) (w : List Sig) : Prop :=
  ∀ i, bit r (w.getD i zero) = true → bit s (w.getD i zero) = true
theorem mono_step {r s : Row} {w : List Sig} {g : Gate}
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnot : isNot g = false) (hle : wiresLe r s w) :
    wiresLe r s (w ++ [gv w g]) := by
  have hv : bit r (gv w g) = true → bit s (gv w g) = true := by
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · clear hnot
      induction l with
      | nil => simp [gv, bit_one]
      | cons a l ih =>
        change bit r (prime false _ _) = true → bit s (prime false _ _) = true
        simp only [bit_prime, Bool.false_eq_true, ite_false, Bool.and_eq_true]
        exact fun ⟨h1, h2⟩ => ⟨hle a h1, ih h2⟩
    · clear hnot
      induction l with
      | nil => simp [gv, bit_zero]
      | cons a l ih =>
        change bit r (prime true _ _) = true → bit s (prime true _ _) = true
        simp only [bit_prime, ite_true, Bool.or_eq_true]
        exact fun h => h.elim (fun h1 => Or.inl (hle a h1)) (fun h2 => Or.inr (ih h2))
    · simp [isNot] at hnot
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
    simpa only [List.getD_eq_getElem?_getD] using hle i
  · by_cases heq : i = w.length
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hv
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [bit_zero]
theorem mono_exec {r s : Row} (gs : List Gate) (w : List Sig)
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnot : ∀ g ∈ gs, isNot g = false) (hle : wiresLe r s w) :
    wiresLe r s (execute gs w) := by
  induction gs generalizing w with
  | nil => exact hle
  | cons g gs ih =>
    exact ih (w ++ [gv w g])
      (fun a ha => hleg a (by simp [ha]))
      (fun a ha => hnot a (by simp [ha]))
      (mono_step (hleg g (by simp)) (hnot g (by simp)) hle)
theorem execute_append (gs1 gs2 : List Gate) (w : List Sig) :
    execute (gs1 ++ gs2) w = execute gs2 (execute gs1 w) :=
  List.foldl_append ..
theorem split_one_not (gs : List Gate) (h1 : gs.countP isNot = 1) :
    ∃ gs1 g gs2, gs = gs1 ++ g :: gs2 ∧ isNot g = true ∧
      (∀ x ∈ gs1, isNot x = false) ∧ (∀ x ∈ gs2, isNot x = false) := by
  induction gs with
  | nil => simp at h1
  | cons x xs ih =>
    rw [List.countP_cons] at h1
    cases hx : isNot x
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1
      obtain ⟨gs1, g, gs2, rfl, hg, h1', h2'⟩ := ih h1
      exact ⟨x :: gs1, g, gs2, rfl, hg, fun a ha => by rcases List.mem_cons.mp ha with rfl | ha; exact hx; exact h1' a ha, h2'⟩
    · simp only [hx, ↓reduceIte] at h1
      have h0 : xs.countP isNot = 0 := by omega
      have hall : ∀ y ∈ xs, isNot y = false := by
        intro y hy
        cases hy' : isNot y
        · rfl
        · have : 0 < xs.countP isNot := List.countP_pos_iff.mpr ⟨y, hy, hy'⟩
          omega
      exact ⟨[], x, xs, rfl, hx, by simp, hall⟩
theorem wiresLe_append_not {r s : Row} {w : List Sig} {h : Sig}
    (hle : wiresLe r s w) (hn : bit r (neg h) = true → bit s (neg h) = true) :
    wiresLe r s (w ++ [neg h]) := by
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
    simpa only [List.getD_eq_getElem?_getD] using hle i
  · by_cases heq : i = w.length
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hn
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [bit_zero]
theorem one_not_collapse {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (h1 : gs.countP isNot = 1)
    (h0r : ∀ r : Row, wiresLe ⟨0, by omega⟩ r w0)
    (hr1 : ∀ r : Row, wiresLe r ⟨63, by omega⟩ w0)
    (hT0 : bit ⟨0, by omega⟩ T = true) (hT1 : bit ⟨63, by omega⟩ T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    ∃ gs1, gs1.length < gs.length ∧
      (∀ g ∈ gs1, g ∈ gs) ∧
      (∀ g ∈ gs1, isNot g = false) ∧
      (∃ i, (execute gs1 w0).getD i zero = neg T) := by
  obtain ⟨gs1, g, gs2, rfl, hgnot, h1not, h2not⟩ := split_one_not gs h1
  have hleg1 : ∀ x ∈ gs1, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  have hleg2 : ∀ x ∈ gs2, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  let w1 := execute gs1 w0
  have hgop : g.op = .not := by cases ho : g.op <;> simp [isNot, ho] at hgnot ⊢
  let h : Sig := (g.inputs.map (fun i => w1.getD i zero)).headD zero
  have hgv : gv w1 g = neg h := by simp [gv, hgop, h]
  have hw2 : execute (gs1 ++ g :: gs2) w0 = execute gs2 (w1 ++ [neg h]) := by
    rw [execute_append]
    change execute gs2 (w1 ++ [gv w1 g]) = _
    rw [hgv]
  have hout2 : (execute gs2 (w1 ++ [neg h])).getD outIdx zero = T := hw2 ▸ hout
  have h0w1 : ∀ r : Row, wiresLe ⟨0, by omega⟩ r w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (h0r r)
  have hrw1 : ∀ r : Row, wiresLe r ⟨63, by omega⟩ w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (hr1 r)
  have h_eq : h = neg T := by
    have h01_ne : bit ⟨0, by omega⟩ h ≠ bit ⟨63, by omega⟩ h := by
      intro heq
      have hle_all : wiresLe ⟨0, by omega⟩ ⟨63, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 ⟨63, by omega⟩) (by rw [bit_neg, bit_neg, heq]; exact id)
      have hfinal := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_all outIdx
      rw [hout2, hT0, hT1] at hfinal
      exact Bool.noConfusion (hfinal rfl)
    have hle_h : bit ⟨0, by omega⟩ h = true → bit ⟨63, by omega⟩ h = true := by
      cases hi : g.inputs with
      | nil => simp [h, hi, bit_zero]
      | cons idx _ =>
        simp only [h, hi, List.map_cons, List.headD_cons]
        exact h0w1 ⟨63, by omega⟩ idx
    have hh0 : bit ⟨0, by omega⟩ h = false := by
      cases hb : bit ⟨0, by omega⟩ h
      · rfl
      · exact False.elim (h01_ne (hb.trans (hle_h hb).symm))
    have hh1 : bit ⟨63, by omega⟩ h = true := by
      cases hb : bit ⟨63, by omega⟩ h
      · exact False.elim (h01_ne (hh0.trans hb.symm))
      · rfl
    apply bit_ext
    intro r
    rw [bit_neg]
    cases hbr : bit r h
    · have hle_r : wiresLe ⟨0, by omega⟩ r (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 r) (by rw [bit_neg, bit_neg, hh0, hbr]; exact id)
      have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_r outIdx
      rw [hout2, hT0] at hfin
      rw [hfin rfl]; rfl
    · have hle_r : wiresLe r ⟨63, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (hrw1 r) (by rw [bit_neg, bit_neg, hbr, hh1]; exact id)
      have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_r outIdx
      rw [hout2, hT1] at hfin
      cases htr : bit r T
      · rfl
      · exact Bool.noConfusion (hfin htr)
  refine ⟨gs1, by simp, fun x hx => by simp [hx], h1not, ?_⟩
  cases hi : g.inputs with
  | nil =>
    have : h = zero := by simp [h, hi]
    rw [this] at h_eq
    have := congrArg (bit ⟨63, by omega⟩) h_eq
    rw [bit_zero, bit_neg, hT1] at this
    exact Bool.noConfusion this
  | cons idx _ =>
    refine ⟨idx, ?_⟩
    simpa [h, hi, w1] using h_eq


theorem wiresLe_of_all {r s : Row} {w0 : List Sig}
    (h : w0.all (fun w => !bit r w || bit s w) = true) : wiresLe r s w0 := by
  intro i hi
  simp only [List.getD_eq_getElem?_getD] at hi ⊢
  by_cases hlt : i < w0.length
  · rw [List.getElem?_eq_getElem hlt, Option.getD_some] at hi ⊢
    have hm := List.all_eq_true.mp h w0[i] (List.getElem_mem hlt)
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hm
    rcases hm with h0 | h1
    · rw [hi] at h0; exact Bool.noConfusion h0
    · exact h1
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none, bit_zero] at hi
    exact Bool.noConfusion hi

theorem one_drop_implies_one_not {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    {r0 r1 : Row}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hle01 : wiresLe r0 r1 w0)
    (hT0 : bit r0 T = true) (hT1 : bit r1 T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    1 ≤ gs.countP isNot := by
  by_contra hlt
  have h0 : gs.countP isNot = 0 := by omega
  have hno : ∀ g ∈ gs, isNot g = false := fun g hg =>
    Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
  have hfin := mono_exec gs w0 hleg hno hle01 outIdx
  rw [hout, hT0, hT1] at hfin
  exact Bool.noConfusion (hfin rfl)

theorem two_drops_implies_two_nots {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    {r0 r1 r2 r3 : Row}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hle01 : wiresLe r0 r1 w0) (hle12 : wiresLe r1 r2 w0) (hle23 : wiresLe r2 r3 w0)
    (hT0 : bit r0 T = true) (hT1 : bit r1 T = false)
    (hT2 : bit r2 T = true) (hT3 : bit r3 T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    2 ≤ gs.countP isNot := by
  have hge1 := one_drop_implies_one_not hleg hle01 hT0 hT1 hout
  by_contra hlt
  have h1 : gs.countP isNot = 1 := by omega
  obtain ⟨gs1, g, gs2, rfl, hgnot, h1not, h2not⟩ := split_one_not gs h1
  have hleg1 : ∀ x ∈ gs1, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  have hleg2 : ∀ x ∈ gs2, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  let w1 := execute gs1 w0
  have hgop : g.op = .not := by cases ho : g.op <;> simp [isNot, ho] at hgnot ⊢
  let h : Sig := (g.inputs.map (fun i => w1.getD i zero)).headD zero
  have hgv : gv w1 g = neg h := by simp [gv, hgop, h]
  have hout2 : (execute gs2 (w1 ++ [neg h])).getD outIdx zero = T := by
    rw [execute_append] at hout
    change (execute gs2 (w1 ++ [gv w1 g])).getD outIdx zero = T at hout
    rwa [hgv] at hout
  have hw01 : wiresLe r0 r1 w1 := mono_exec gs1 w0 hleg1 h1not hle01
  have hw12 : wiresLe r1 r2 w1 := mono_exec gs1 w0 hleg1 h1not hle12
  have hw23 : wiresLe r2 r3 w1 := mono_exec gs1 w0 hleg1 h1not hle23
  have hh_mono : ∀ {a b : Row}, wiresLe a b w1 → bit a h = true → bit b h = true := by
    intro a b hab
    cases hi : g.inputs with
    | nil => simp [h, hi, bit_zero]
    | cons idx _ => simp only [h, hi, List.map_cons, List.headD_cons]; exact hab idx
  cases hb1 : bit r1 h
  · have hb0 : bit r0 h = false := by
      cases h0 : bit r0 h
      · rfl
      · have := hh_mono hw01 h0; rw [hb1] at this; exact Bool.noConfusion this
    have hle_neg : wiresLe r0 r1 (w1 ++ [neg h]) :=
      wiresLe_append_not hw01 (by rw [bit_neg, bit_neg, hb0, hb1]; exact id)
    have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_neg outIdx
    rw [hout2, hT0, hT1] at hfin; exact Bool.noConfusion (hfin rfl)
  · have hb2 : bit r2 h = true := hh_mono hw12 hb1
    have hb3 : bit r3 h = true := hh_mono hw23 hb2
    have hle_neg : wiresLe r2 r3 (w1 ++ [neg h]) :=
      wiresLe_append_not hw23 (by rw [bit_neg, bit_neg, hb2, hb3]; exact id)
    have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_neg outIdx
    rw [hout2, hT2, hT3] at hfin; exact Bool.noConfusion (hfin rfl)

namespace LB
abbrev RE {α : Type} : RTree α := RTree.empty
abbrev RL {α : Type} := @RTree.leaf α
abbrev RN {α : Type} := @RTree.node α
abbrev BL {α : Type} := @BTree.leaf α
abbrev BN {α : Type} := @BTree.node α
abbrev LL {u R T E t k next xs} := @levelLeaf u R T E t k next xs
abbrev LN {u T k l r} := @levelNode u T k l r
abbrev K := levelOKP
-- Generic verifier adapted from b-chase's V_meta_127691__k13 (Apache-2.0).
-- All row-specific search states, hints and circuit gates are regenerated.
theorem phaseSlice {R T R' G E' d L vs w} {flip : Bool}
    (hB : baseOK G R' E' = true) (hL : LowN true R' G L)
    (h : sliceChk R (if flip then Nat.xor T full else T) R' G d vs w = true) :
    SliceN true R T (d,L,vs) := by
  have b := baseOK_ok hB
  simp only [sliceChk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    beq_iff_eq, Bool.not_eq_true', List.any_eq_true, Nat.blt_eq, List.contains_eq_mem,
    decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  let v := restrictRows f (observe (W T))
  have e : (if flip then inv v else v) = observe (W G) := by
    funext r
    have eq := (hr r.val r.isLt).2
    change (if flip then Nat.xor T full else T).testBit (f r).val = G.testBit r.val at eq
    have hf : full.testBit (f r).val = true := by rw [← bit_W (f r) full, W_full, bit_one]
    have obs : v r = T.testBit (f r).val := bit_W _ _
    change (if flip then inv v else v) r = bit r (W G)
    rw [bit_W, ← eq]
    cases flip
    · exact obs
    · change Bool.not (v r) = (Nat.xor T full).testBit (f r).val
      rw [obs, tb_xor, hf]
      cases T.testBit (f r).val <;> rfl
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · exact Or.inr (Or.inl ⟨false,funext fun r => (fe r _).trans (h r.val r.isLt)⟩)
    · exact Or.inr (Or.inl ⟨true,funext fun r => (fe r _).trans (h r.val r.isLt)⟩)
    · have eq : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [eq]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · intro hc
    apply observe_proper b.prop
    rw [← e]
    cases flip
    · exact hc
    · exact inv_constant hc
  · intro p bank run hit
    apply hL p bank run
    rw [← e]
    cases flip
    · exact hit
    · exact avail_inv rfl hit

theorem lowProjected {R T E d L vs k}
    (hB : baseOK T R E = true) (sl : SliceN true R T (d,L,vs))
    (h : k < L + sumc d (R.map xN)) : LowN true R T (k+1) := by
  have root := baseOK_ok hB
  obtain ⟨⟨f,roots,dom,rest,nc,lo⟩,_⟩ := sl
  apply lowOf hB
  intro j hj live
  have run := list_run live (rootsW R) root.nodup rfl
  have supply' : supply true (roots.map observe)
      (((rootsW R).map observe).map (restrictRows f)) := by
    intro v hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ha
    exact rest w hw
  have cost' : sumc d (R.map xN) ≤ mass (((rootsW R).map observe).map (restrictRows f)) := by
    simpa only [rootsW, RF, List.map_map, Function.comp_def] using sumc_ok dom (R.map xN)
  have bound := projected_bound f run nc Reach.start supply' lo
  change L + mass (((rootsW R).map observe).map (restrictRows f)) ≤ 0+j at bound
  omega

def w0 : Nat := 0x0000000000f0f0f0
def w1 : Nat := 0x00000000f0f0f0f0
def w2 : Nat := 0x00000000ff00ff00
def w3 : Nat := 0x00000000ffaaaaaa
def w4 : Nat := 0x00000000fff0f0f0
def w5 : Nat := 0x00000000ffff0000
def w6 : Nat := 0x00000000fffff0f0
def w7 : Nat := 0x0000cccc0000cccc
def w8 : Nat := 0x0000f0f00000f0f0
def w9 : Nat := 0x0000ff000000ff00
def w10 : Nat := 0x0000fff00000fff0
def w11 : Nat := 0x0000ffff0000ff00
def w12 : Nat := 0x00aa00aa00aa00aa
def w13 : Nat := 0x00cc00cc00cc00cc
def w14 : Nat := 0x00ee00aa00ee00aa
def w15 : Nat := 0x00f000f000f000f0
def w16 : Nat := 0x00f0f0f000f0f0f0
def w17 : Nat := 0x00ff000000ff0000
def w18 : Nat := 0x00ff00f000ff00f0
def w19 : Nat := 0x00ff0fff00aa0aaa
def w20 : Nat := 0x00ffffff00000000
def w21 : Nat := 0x0300ff000300ff00
def w22 : Nat := 0x0c0c00000c0c0000
def w23 : Nat := 0x0c0c0c0c0c0c0c0c
def w24 : Nat := 0x0f000f000f000f00
def w25 : Nat := 0x0f0f00000f0f0000
def w26 : Nat := 0x0f0f0f0f0f000000
def w27 : Nat := 0x0f0f0f0f0f000f00
def w28 : Nat := 0x0f0f0f0f0f0f0000
def w29 : Nat := 0x0f0f0f0f0faaaaaa
def w30 : Nat := 0x0fff0fff00000000
def w31 : Nat := 0x30f000f030f000f0
def w32 : Nat := 0x3300000033000000
def w33 : Nat := 0x33000000f3f0f0f0
def w34 : Nat := 0x3300330033003300
def w35 : Nat := 0x3322ffaa3322ffaa
def w36 : Nat := 0x3333000033330000
def w37 : Nat := 0x33f300f033f300f0
def w38 : Nat := 0x5500550055005500
def w39 : Nat := 0xaaaa0000aaaa0000
def w40 : Nat := 0xaaaaaaaaaaaaaaaa
def w41 : Nat := 0xc0c0ccccc0c0cccc
def w42 : Nat := 0xcc00cc00cc00cc00
def w43 : Nat := 0xcc00ff00cc00ff00
def w44 : Nat := 0xcc0ccc00cc0ccc00
def w45 : Nat := 0xcc88cc88cc88cc88
def w46 : Nat := 0xccc0ccc0ccc0ccc0
def w47 : Nat := 0xcccc0000cccc0000
def w48 : Nat := 0xcccccc00cccccc00
def w49 : Nat := 0xcccccccccccccccc
def w50 : Nat := 0xccccccccfcfcfcfc
def w51 : Nat := 0xccccffccccccffcc
def w52 : Nat := 0xeeeeaaaaeeeeaaaa
def w53 : Nat := 0xeeeeeeeeeeeeeeee
def w54 : Nat := 0xf000f000f000f000
def w55 : Nat := 0xf0f00000f0f00000
def w56 : Nat := 0xf0f000f0f0f000f0
def w57 : Nat := 0xf0f0f0f0f0000000
def w58 : Nat := 0xf0f0f0f0f000f000
def w59 : Nat := 0xf0f0f0f0f0f0f0f0
def w60 : Nat := 0xf0f0fff0f0f0fff0
def w61 : Nat := 0xf300f000f300f000
def w62 : Nat := 0xf3f0f0f0f3f0f0f0
def w63 : Nat := 0xf3f3f0f0f300f000
def w64 : Nat := 0xf3f3f0f0f3f3f0f0
def w65 : Nat := 0xfaaafaaafaaafaaa
def w66 : Nat := 0xfc00fc00fc00fc00
def w67 : Nat := 0xfcccfcccfcccfccc
def w68 : Nat := 0xfcf0fff0fcf0fff0
def w69 : Nat := 0xfcfc0000fcfc0000
def w70 : Nat := 0xfcfc00fcfcfc00fc
def w71 : Nat := 0xfcfcf0f0fcfcf0f0
def w72 : Nat := 0xfcfcfcfcfc00fc00
def w73 : Nat := 0xfcfcfcfcfcccfccc
def w74 : Nat := 0xfcfcfcfcfcfcfcfc
def w75 : Nat := 0xff000000ff000000
def w76 : Nat := 0xff000000fff0f0f0
def w77 : Nat := 0xff00f000ff00f000
def w78 : Nat := 0xff00ff00f000f000
def w79 : Nat := 0xff00ff00ff00ff00
def w80 : Nat := 0xff0cff00ff0cff00
def w81 : Nat := 0xff0fff00ff0fff00
def w82 : Nat := 0xff330000ff330000
def w83 : Nat := 0xffaaaaaaffaaaaaa
def w84 : Nat := 0xffaaffaaffaaffaa
def w85 : Nat := 0xffc0ffccffc0ffcc
def w86 : Nat := 0xffccff00ffccff00
def w87 : Nat := 0xfff00000fff00000
def w88 : Nat := 0xfff000f0fff000f0
def w89 : Nat := 0xfff0f0f0fff0f0f0
def w90 : Nat := 0xfff0fff0fff0fff0
def w91 : Nat := 0xffff0000ffff0000
def w92 : Nat := 0xffff00f0ffff00f0
def w93 : Nat := 0xfffff0f0ff00f000
def w94 : Nat := 0xfffff0f0fffff0f0
def w95 : Nat := 0xffffff00ffffff00
def w96 : Nat := 0xffffffff00000000
def w97 : Nat := 0xffffffff0000ff00
def w98 : Nat := 0xffffffff0f000f00
def w99 : Nat := 0xffffffff0f0f0000
def w100 : Nat := 0xffffffffaaaaaaaa
def w101 : Nat := 0xfffffffff000f000
def w102 : Nat := 0xfffffffff0f0f0f0
def w103 : Nat := 0xfffffffffaaafaaa
def w104 : Nat := 0xfffffffffc00fc00
def w105 : Nat := 0xffffffffff000000
def w106 : Nat := 0xffffffffff00f000
def w107 : Nat := 0xffffffffff00ff00
def w108 : Nat := 0xffffffffffaaaaaa
def w109 : Nat := 0xffffffffffaafaaa
def w110 : Nat := 0xfffffffffff0f0f0
def w111 : Nat := 0xffffffffffff0000
def s0_T : Nat := 0x6666666666666666
def s0_R : List Nat := [0,1]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := rfl
def s0_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_Y : ∀ q ∈ s0_Z, SliceN true s0_R s0_T q := by
  intro q h; cases h
def s0_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s0_t : Tabs := (0,4,s0_C.map (mkCut true s0_Z),(RN (RN (RL (1,0)) (RL (2,0))) (RN (RL (1,3)) (RL (2,3)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_W : TabsP true s0_R s0_T s0_t := ⟨cutsGoodT s0_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s0_D1 : BTree StP := BL []
theorem s0_I1 : LevelNT true s0_T 1 s0_D1 := levelEmpty
noncomputable def s0_G2x0 : List StP := [([w40,w49],[1,4,3,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_G2x0_ok : K true s0_T s0_t 1 s0_D1 s0_G2x0 = true := rfl
noncomputable def s0_D2 : BTree StP := (BL s0_G2x0)
theorem s0_I2 : LevelNT true s0_T 2 s0_D2 := (LL s0_B s0_W s0_I1 s0_G2x0_ok)
theorem s0_L : LowN true s0_R s0_T 3 := lowSearchT s0_B s0_I2 0 rfl
def s1_T : Nat := 0x2828282828282828
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s1_slice : SliceN true s1_R s1_T (0x00000000000000aa,3,[1,2]) := mkSlice (w := 1) s1_B s0_B s0_L rfl
theorem s1_L : LowN true s1_R s1_T 4 := lowProjected (k := 3) s1_B s1_slice (by decide)
def s2_T : Nat := 0x3e3e3e3e3e3e3e3e
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s2_slice : SliceN true s2_R s2_T (0x0000000000000055,3,[1,2]) := mkSlice (w := 0) s2_B s0_B s0_L rfl
theorem s2_L : LowN true s2_R s2_T 4 := lowProjected (k := 3) s2_B s2_slice (by decide)
def s3_T : Nat := 0xacacacacacacacac
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s3_Y : ∀ q ∈ s3_Z, SliceN true s3_R s3_T q := by
  intro q h; cases h
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s3_t : Tabs := (0,5,s3_C.map (mkCut true s3_Z),(RN (RN (RN (RL (2,0)) (RL (5,1))) (RL (2,6))) (RN (RL (2,1)) (RL (3,0)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s3_D1 : BTree StP := BL []
theorem s3_I1 : LevelNT true s3_T 1 s3_D1 := levelEmpty
noncomputable def s3_G2x0 : List StP := [([w40,w49,w59],[1,3,5,2,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s3_G2x0_ok : K true s3_T s3_t 1 s3_D1 s3_G2x0 = true := rfl
noncomputable def s3_D2 : BTree StP := (BL s3_G2x0)
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := (LL s3_B s3_W s3_I1 s3_G2x0_ok)
theorem s3_L : LowN true s3_R s3_T 3 := lowSearchT s3_B s3_I2 0 rfl
def s4_T : Nat := 0x0aec0aec0aec0aec
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := [(0x0000000000003333,4,[0,2,3]),(0x000000000000aaaa,4,[1,2,3]),(0x0000000000000f0f,3,[0,1,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s4_Y : ∀ q ∈ s4_Z, SliceN true s4_R s4_T q := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s4_B s1_B s1_L rfl,mkSlice (w := 1) s4_B s2_B s2_L rfl,mkSlice (w := 0) s4_B s3_B s3_L rfl,by simp⟩
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (1,[(1,0,2)]))) (RN (RL (1,[])) (RL (2,[]))))
def s4_t : Tabs := (4,20,s4_C.map (mkCut true s4_Z),(RN (RN (RN (RN (RN (RL (2,0)) (RL (7,13))) (RL (9,13))) (RN (RL (9,8)) (RL (2,14)))) (RN (RN (RN (RL (5,13)) (RL (11,10))) (RL (2,8))) (RN (RL (2,4)) (RL (6,0))))) (RN (RN (RN (RN (RL (5,4)) (RL (9,10))) (RL (2,1))) (RN (RL (2,10)) (RL (3,1)))) (RN (RN (RN (RL (5,1)) (RL (11,15))) (RL (6,12))) (RN (RL (6,4)) (RL (6,10)))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s4_D2 : BTree StP := BL []
theorem s4_I2 : LevelNT true s4_T 2 s4_D2 := levelEmpty
noncomputable def s4_G3x0 : List StP := [([0xaaa0aaa0aaa0aaa0,w49,w59,w79],[1,2,5,3,6,18,7,15]),([w40,0xcfcccfcccfcccfcc,w59,w79],[1,5,2,4,11,3,7])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s4_G3x0_ok : K true s4_T s4_t 2 s4_D2 s4_G3x0 = true := rfl
noncomputable def s4_D3 : BTree StP := (BL s4_G3x0)
theorem s4_I3 : LevelNT true s4_T 3 s4_D3 := (LL s4_B s4_W s4_I2 s4_G3x0_ok)
noncomputable def s4_G4x0 : List StP := [([w40,w59,w79,0xffccffccffccffcc],[5,2,4,9,11,17,1,14,8,3,23,21]),([w40,w49,w59,w79,w90],[1,5,2,8,3,10,12,16,9,4,6,22,0]),([w24,w40,w49,w59,w79],[2,1,5,4,3,9,6,10,7,12,13,21,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s4_G4x0_ok : K true s4_T s4_t 3 s4_D3 s4_G4x0 = true := rfl
noncomputable def s4_D4 : BTree StP := (BL s4_G4x0)
theorem s4_I4 : LevelNT true s4_T 4 s4_D4 := (LL s4_B s4_W s4_I3 s4_G4x0_ok)
noncomputable def s4_G5x0 : List StP := [([w40,w49,w59,w79],[1,6,3,2,19,20,4,8,22,21,24,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s4_G5x0_ok : K true s4_T s4_t 4 s4_D4 s4_G5x0 = true := rfl
noncomputable def s4_D5 : BTree StP := (BL s4_G5x0)
theorem s4_I5 : LevelNT true s4_T 5 s4_D5 := (LL s4_B s4_W s4_I4 s4_G5x0_ok)
theorem s4_L : LowN true s4_R s4_T 6 := lowSearchT s4_B s4_I5 0 rfl
def s5_T : Nat := 0x2e2e2e2e2e2e2e2e
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s5_Y : ∀ q ∈ s5_Z, SliceN true s5_R s5_T q := by
  intro q h; cases h
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s5_t : Tabs := (0,6,s5_C.map (mkCut true s5_Z),(RN (RN (RN (RL (1,0)) (RL (2,6))) (RL (1,7))) (RN (RN (RL (1,4)) (RL (5,6))) (RL (2,0)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s5_D1 : BTree StP := BL []
theorem s5_I1 : LevelNT true s5_T 1 s5_D1 := levelEmpty
noncomputable def s5_G2x0 : List StP := [([w40,w49,w59],[1,4,5,6,2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s5_G2x0_ok : K true s5_T s5_t 1 s5_D1 s5_G2x0 = true := rfl
noncomputable def s5_D2 : BTree StP := (BL s5_G2x0)
theorem s5_I2 : LevelNT true s5_T 2 s5_D2 := (LL s5_B s5_W s5_I1 s5_G2x0_ok)
theorem s5_L : LowN true s5_R s5_T 3 := lowSearchT s5_B s5_I2 0 rfl
def s6_T : Nat := 0x2eea2eea2eea2eea
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := [(0x0000000000005555,4,[1,2,3]),(0x000000000000cccc,4,[0,2,3]),(0x000000000000f0f0,3,[0,1,3]),(0x000000000000ff00,3,[0,1,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_Y : ∀ q ∈ s6_Z, SliceN true s6_R s6_T q := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s6_B s1_B s1_L rfl,mkSlice (w := 2) s6_B s2_B s2_L rfl,mkSlice (w := 4) s6_B s5_B s5_L rfl,mkSlice (w := 8) s6_B s5_B s5_L rfl,by simp⟩
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RN (RL (1,[])) (RL (3,[]))))
def s6_t : Tabs := (4,13,s6_C.map (mkCut true s6_Z),(RN (RN (RN (RN (RL (1,0)) (RL (9,8))) (RN (RL (10,8)) (RL (13,15)))) (RN (RN (RL (6,4)) (RL (11,15))) (RL (6,14)))) (RN (RN (RN (RL (6,2)) (RL (10,14))) (RL (5,4))) (RN (RN (RL (10,2)) (RL (13,12))) (RL (7,15))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s6_D3 : BTree StP := BL []
theorem s6_I3 : LevelNT true s6_T 3 s6_D3 := levelEmpty
noncomputable def s6_G4x0 : List StP := [([w40,w49,w54,w59,w79],[1,3,12,13,5,10,7,4,2,16])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_G4x0_ok : K true s6_T s6_t 3 s6_D3 s6_G4x0 = true := rfl
noncomputable def s6_D4 : BTree StP := (BL s6_G4x0)
theorem s6_I4 : LevelNT true s6_T 4 s6_D4 := (LL s6_B s6_W s6_I3 s6_G4x0_ok)
noncomputable def s6_G5x0 : List StP := [([w40,w49,w59,w79],[1,11,3,2,5,8,4,6,9,15,14,16,17,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_G5x0_ok : K true s6_T s6_t 4 s6_D4 s6_G5x0 = true := rfl
noncomputable def s6_D5 : BTree StP := (BL s6_G5x0)
theorem s6_I5 : LevelNT true s6_T 5 s6_D5 := (LL s6_B s6_W s6_I4 s6_G5x0_ok)
theorem s6_L : LowN true s6_R s6_T 6 := lowSearchT s6_B s6_I5 0 rfl
def s7_T : Nat := 0xaefcaefcaefcaefc
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := [(0x0000000000005555,3,[1,2,3]),(0x0000000000003333,3,[0,2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_Y : ∀ q ∈ s7_Z, SliceN true s7_R s7_T q := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s7_B s5_B s5_L rfl,mkSlice (w := 0) s7_B s3_B s3_L rfl,by simp⟩
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def s7_t : Tabs := (2,14,s7_C.map (mkCut true s7_Z),(RN (RN (RN (RN (RL (2,0)) (RL (3,1))) (RN (RL (9,8)) (RL (11,12)))) (RN (RN (RL (4,12)) (RL (6,14))) (RL (10,14)))) (RN (RN (RN (RL (4,0)) (RL (5,1))) (RN (RL (10,8)) (RL (15,14)))) (RN (RN (RL (9,1)) (RL (10,12))) (RL (2,1))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s7_D2 : BTree StP := BL []
theorem s7_I2 : LevelNT true s7_T 2 s7_D2 := levelEmpty
noncomputable def s7_G3x0 : List StP := [([w38,w49,w59,w79],[1,2,7,6,3]),([w40,w59,w74,w79],[5,3,4,13,12,8,1,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_G3x0_ok : K true s7_T s7_t 2 s7_D2 s7_G3x0 = true := rfl
noncomputable def s7_D3 : BTree StP := (BL s7_G3x0)
theorem s7_I3 : LevelNT true s7_T 3 s7_D3 := (LL s7_B s7_W s7_I2 s7_G3x0_ok)
noncomputable def s7_G4x0 : List StP := [([w40,w49,w59,w79],[1,5,2,3,14,4,7,11,9,10,6,15,16,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_G4x0_ok : K true s7_T s7_t 3 s7_D3 s7_G4x0 = true := rfl
noncomputable def s7_D4 : BTree StP := (BL s7_G4x0)
theorem s7_I4 : LevelNT true s7_T 4 s7_D4 := (LL s7_B s7_W s7_I3 s7_G4x0_ok)
theorem s7_L : LowN true s7_R s7_T 5 := lowSearchT s7_B s7_I4 0 rfl
def s8_T : Nat := 0x0ffe0ffe0ffe0ffe
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s8_slice : SliceN true s8_R s8_T (0x0000000000003333,4,[0,2,3]) := mkSlice (w := 0) s8_B s2_B s2_L rfl
theorem s8_L : LowN true s8_R s8_T 5 := lowProjected (k := 4) s8_B s8_slice (by decide)
def s9_T : Nat := 0x02fe02fe02fe02fe
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_slice : SliceN true s9_R s9_T (0x0000000000000f0f,3,[0,1,3]) := mkSlice (w := 0) s9_B s5_B s5_L rfl
theorem s9_L : LowN true s9_R s9_T 4 := lowProjected (k := 3) s9_B s9_slice (by decide)
def s10_T : Nat := 0x02ce02ce02ce02ce
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_slice : SliceN true s10_R s10_T (0x0000000000000f0f,3,[0,1,3]) := mkSlice (w := 0) s10_B s5_B s5_L rfl
theorem s10_L : LowN true s10_R s10_T 4 := lowProjected (k := 3) s10_B s10_slice (by decide)
def s11_T : Nat := 0x02cefefa02cefefa
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10),(4,2,18)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := [(0x0000000055555555,6,[1,2,3,4]),(0x000000000f0f0f0f,6,[0,1,3,4]),(0x0000000000ff00ff,5,[1,0,2,4]),(0x0000000000330033,3,[0,2,4]),(0x00000000cccccccc,5,[0,2,3,4]),(0x00000000ff00ff00,4,[0,1,2,4]),(0x00000000ffff0000,4,[0,1,2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_Y : ∀ q ∈ s11_Z, SliceN true s11_R s11_T q := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s11_B s4_B s4_L rfl,mkSlice (w := 0) s11_B s6_B s6_L rfl,mkSlice (w := 0) s11_B s7_B s7_L rfl,mkSlice (w := 0) s11_B s5_B s5_L rfl,mkSlice (w := 2) s11_B s8_B s8_L rfl,mkSlice (w := 8) s11_B s9_B s9_L rfl,mkSlice (w := 16) s11_B s10_B s10_L rfl,by simp⟩
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (0,[])) (RL (1,[(0,1,3),(1,4,0)]))) (RN (RL (1,[(3,1,3),(0,1,2)])) (RL (1,[(1,2,3),(0,4,1)])))) (RN (RN (RL (1,[(0,1,2)])) (RL (0,[(2,0,3)]))) (RL (2,[(3,0,3)])))) (RN (RN (RN (RL (0,[(0,0,2)])) (RL (0,[(0,0,3),(1,4,1)]))) (RN (RL (0,[(2,0,2)])) (RL (1,[(3,2,3)])))) (RN (RN (RL (3,[])) (RL (1,[(1,2,3)]))) (RL (0,[(0,0,3)]))))) (RN (RN (RN (RN (RL (1,[])) (RL (1,[(0,1,3)]))) (RN (RL (4,[])) (RL (0,[(3,2,3)])))) (RN (RN (RL (1,[(2,1,2)])) (RL (1,[(2,1,3)]))) (RL (6,[])))) (RN (RN (RN (RL (2,[])) (RL (4,[(1,1,3)]))) (RL (5,[]))) (RN (RN (RL (1,[(0,1,2),(0,1,3)])) (RL (0,[(1,2,3)]))) (RL (4,[(1,0,3)]))))))
def s11_t : Tabs := (27,35,s11_C.map (mkCut true s11_Z),(RN (RN (RN (RN (RN (RN (RL (17,21)) (RL (19,21))) (RL (12,8))) (RN (RL (6,2)) (RL (3,27)))) (RN (RN (RL (17,16)) (RL (12,28))) (RN (RL (5,21)) (RL (11,27))))) (RN (RN (RN (RN (RL (4,0)) (RL (22,26))) (RL (18,16))) (RN (RL (19,27)) (RL (4,8)))) (RN (RN (RL (10,8)) (RL (25,27))) (RN (RL (9,8)) (RL (17,0)))))) (RN (RN (RN (RN (RN (RL (1,0)) (RL (22,21))) (RL (18,2))) (RN (RL (18,26)) (RL (4,2)))) (RN (RN (RL (4,20)) (RL (17,27))) (RN (RL (10,26)) (RL (14,26))))) (RN (RN (RN (RL (10,2)) (RL (22,30))) (RN (RL (23,21)) (RL (11,26)))) (RN (RN (RL (3,2)) (RL (1,20))) (RN (RL (10,0)) (RL (18,20))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s11_D3 : BTree StP := BL []
theorem s11_I3 : LevelNT true s11_T 3 s11_D3 := levelEmpty
noncomputable def s11_G4x0 : List StP := [([w49,w71,0xfefefafafefefafa,w79,w91],[7,32,4,10,6,3,24,2,31,52])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_G4x0_ok : K true s11_T s11_t 3 s11_D3 s11_G4x0 = true := rfl
noncomputable def s11_D4 : BTree StP := (BL s11_G4x0)
theorem s11_I4 : LevelNT true s11_T 4 s11_D4 := (LL s11_B s11_W s11_I3 s11_G4x0_ok)
noncomputable def s11_G5x0 : List StP := [([w40,w42,w47,w59,w91],[2,16,3,1,11,6,19,12,13,5,20,14,42,43,44]),([w13,w40,w49,w59,w91,0xffff00ccffff00cc],[2,3,8,9,18,16,22,1,19,25,10,4,5,6]),([w13,w40,w49,w59,w82,w91],[2,3,16,22,1,5,9,8,10,4,18,6,48,47]),([w40,w49,w59,w79,w82,w91],[2,3,4,7,23,1,5,26,10,18,47,48]),([w49,w52,w59,w79,w91],[2,7,34,3,4,6,28,20,1,15,17,5,51,52]),([w40,w49,w71,w79,w91],[2,7,33,3,4,6,11,1,30,13,15,5,17,55,54,53,0]),([w40,w48,w59,w79,w91],[14,15,17,7,12,1,13,10,5,11,20,42,60,47])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_G5x0_ok : K true s11_T s11_t 4 s11_D4 s11_G5x0 = true := rfl
noncomputable def s11_D5 : BTree StP := (BL s11_G5x0)
theorem s11_I5 : LevelNT true s11_T 5 s11_D5 := (LL s11_B s11_W s11_I4 s11_G5x0_ok)
noncomputable def s11_G6x0 : List StP := [([w40,w42,w49,w59,w91],[2,3,6,14,12,11,1,5,4,16,35,40,38,39,45,0]),([w13,w40,w49,w59,w91],[2,3,6,18,8,9,4,11,1,5,19,16,22,41,46,45,47,39,0]),([w13,w40,w49,w59,w79,w91],[2,3,6,18,7,8,9,1,23,13,5,4,47,39,41,46,49,0]),([w40,w47,w49,w59,w79,w91],[8,4,9,1,11,7,6,13,5,19,27,42,53,45,50,0]),([w7,w40,w49,w59,w79,w91],[2,3,10,19,12,6,8,9,4,1,11,23,20,15,17,7,13,21,49,45,57,56,47,39]),([w40,w49,w59,w79,w91,w95],[2,7,3,12,14,1,10,21,29,8,5,9,4,47,39,58,59,45,42,0]),([w17,w40,w49,w59,w79,w91],[2,7,12,3,1,4,14,5,21,9,10,8,47,61,39,62,45,42])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_G6x0_ok : K true s11_T s11_t 5 s11_D5 s11_G6x0 = true := rfl
noncomputable def s11_D6 : BTree StP := (BL s11_G6x0)
theorem s11_I6 : LevelNT true s11_T 6 s11_D6 := (LL s11_B s11_W s11_I5 s11_G6x0_ok)
noncomputable def s11_G7x0 : List StP := [([w40,w49,w59,w79,w91],[2,7,12,3,4,6,14,11,1,5,17,15,37,36,45,39,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_G7x0_ok : K true s11_T s11_t 6 s11_D6 s11_G7x0 = true := rfl
noncomputable def s11_D7 : BTree StP := (BL s11_G7x0)
theorem s11_I7 : LevelNT true s11_T 7 s11_D7 := (LL s11_B s11_W s11_I6 s11_G7x0_ok)
theorem s11_L : LowN true s11_R s11_T 8 := lowSearchT s11_B s11_I7 0 rfl
def s12_T : Nat := 0x0288028802880288
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,1,9)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_slice : SliceN true s12_R s12_T (0x0000000000000f0f,4,[0,1,3]) := mkSlice (w := 0) s12_B s1_B s1_L rfl
theorem s12_L : LowN true s12_R s12_T 5 := lowProjected (k := 4) s12_B s12_slice (by decide)
def s13_T : Nat := 0x03ee03ee03ee03ee
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_slice : SliceN true s13_R s13_T (0x0000000000000f0f,4,[0,1,3]) := mkSlice (w := 0) s13_B s2_B s2_L rfl
theorem s13_L : LowN true s13_R s13_T 5 := lowProjected (k := 4) s13_B s13_slice (by decide)
def s14_T : Nat := 0x1a1a1a1a1a1a1a1a
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_slice : SliceN true s14_R s14_T (0x0000000000000033,3,[0,2]) := mkSlice (w := 0) s14_B s0_B s0_L rfl
theorem s14_L : LowN true s14_R s14_T 4 := lowProjected (k := 3) s14_B s14_slice (by decide)
def s15_T : Nat := 0x02ca02ca02ca02ca
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
def s15_Z : List SliceD := [(0x000000000000aaaa,3,[3,2,1]),(0x00000000000000ff,3,[1,0,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_Y : ∀ q ∈ s15_Z, SliceN true s15_R s15_T q := by
  unfold s15_Z
  simp only [List.forall_mem_cons]
  exact ⟨phaseSlice (w := 1) (flip := true) s3_B s3_L rfl,mkSlice (w := 0) s15_B s3_B s3_L rfl,by simp⟩
def s15_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def s15_t : Tabs := (2,11,s15_C.map (mkCut true s15_Z),(RN (RN (RN (RN (RL (6,4)) (RL (1,5))) (RL (6,2))) (RN (RN (RL (3,2)) (RL (9,13))) (RL (9,11)))) (RN (RN (RN (RL (1,0)) (RL (9,8))) (RL (6,14))) (RN (RL (3,11)) (RL (1,4))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_W : TabsP true s15_R s15_T s15_t := ⟨cutsGoodT s15_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s15_D2 : BTree StP := BL []
theorem s15_I2 : LevelNT true s15_T 2 s15_D2 := levelEmpty
noncomputable def s15_G3x0 : List StP := [([0x0a0a0a0a0a0a0a0a,w49,w59,w79],[6,7,1,4,8]),([w13,w40,w49,w59],[2,9,5,3,1])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_G3x0_ok : K true s15_T s15_t 2 s15_D2 s15_G3x0 = true := rfl
noncomputable def s15_D3 : BTree StP := (BL s15_G3x0)
theorem s15_I3 : LevelNT true s15_T 3 s15_D3 := (LL s15_B s15_W s15_I2 s15_G3x0_ok)
noncomputable def s15_G4x0 : List StP := [([w40,w49,w59,w79],[2,1,7,5,11,6,4,3,10,12,13,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_G4x0_ok : K true s15_T s15_t 3 s15_D3 s15_G4x0 = true := rfl
noncomputable def s15_D4 : BTree StP := (BL s15_G4x0)
theorem s15_I4 : LevelNT true s15_T 4 s15_D4 := (LL s15_B s15_W s15_I3 s15_G4x0_ok)
theorem s15_L : LowN true s15_R s15_T 5 := lowSearchT s15_B s15_I4 0 rfl
def s16_T : Nat := 0x2aea2aea2aea2aea
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,6,14)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_slice : SliceN true s16_R s16_T (0x000000000000cccc,3,[0,2,3]) := mkSlice (w := 2) s16_B s5_B s5_L rfl
theorem s16_L : LowN true s16_R s16_T 4 := lowProjected (k := 3) s16_B s16_slice (by decide)
def s17_T : Nat := 0xa8cca8cca8cca8cc
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_slice : SliceN true s17_R s17_T (0x000000000000f0f0,3,[0,1,3]) := mkSlice (w := 4) s17_B s3_B s3_L rfl
theorem s17_L : LowN true s17_R s17_T 4 := lowProjected (k := 3) s17_B s17_slice (by decide)
def s18_T : Nat := 0x002e002e002e002e
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_slice : SliceN true s18_R s18_T (0x00000000000000ff,3,[0,1,2]) := mkSlice (w := 0) s18_B s5_B s5_L rfl
theorem s18_L : LowN true s18_R s18_T 4 := lowProjected (k := 3) s18_B s18_slice (by decide)
def s19_T : Nat := 0x002eccaa002eccaa
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,18,22),(3,1,9),(4,2,18)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
def s19_Z : List SliceD := [(0x0000000055555555,5,[1,3,2,4]),(0x00000000cccccccc,5,[0,3,2,4]),(0x0000000044444444,4,[3,2,4]),(0x000000000f0f0f0f,6,[1,0,4,3]),(0x000000000c0c0c0c,4,[0,3,4]),(0x00000000f0f0f0f0,5,[0,1,3,4]),(0x00000000a0a0a0a0,3,[4,3,1]),(0x0000000000ff00ff,4,[0,1,4,2]),(0x0000000000cc00cc,3,[0,4,2]),(0x00000000aaaaaaaa,4,[4,3,2,1]),(0x0000000000ff0000,3,[0,1,2]),(0x0000000000000f0f,3,[1,0,3]),(0x00000000ffff0000,4,[0,1,2,3]),(0x000000000000f0f0,3,[1,0,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_Y : ∀ q ∈ s19_Z, SliceN true s19_R s19_T q := by
  unfold s19_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s19_B s12_B s12_L rfl,mkSlice (w := 2) s19_B s13_B s13_L rfl,mkSlice (w := 2) s19_B s14_B s14_L rfl,mkSlice (w := 0) s19_B s4_B s4_L rfl,mkSlice (w := 2) s19_B s2_B s2_L rfl,mkSlice (w := 4) s19_B s15_B s15_L rfl,phaseSlice (w := 5) (flip := true) s3_B s3_L rfl,mkSlice (w := 0) s19_B s16_B s16_L rfl,mkSlice (w := 2) s19_B s5_B s5_L rfl,phaseSlice (w := 1) (flip := true) s17_B s17_L rfl,mkSlice (w := 16) s19_B s5_B s5_L rfl,mkSlice (w := 0) s19_B s3_B s3_L rfl,mkSlice (w := 16) s19_B s18_B s18_L rfl,mkSlice (w := 4) s19_B s3_B s3_L rfl,by simp⟩
def s19_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (7,[(0,1,2)]))) (RL (3,[(0,0,2),(1,1,3)]))) (RN (RN (RL (3,[(2,1,3)])) (RL (3,[(1,2,3),(0,4,0)]))) (RL (2,[(3,1,2)])))) (RN (RN (RN (RL (3,[(1,1,3)])) (RL (3,[(0,0,2)]))) (RL (11,[]))) (RN (RN (RL (0,[(0,0,1),(0,0,3)])) (RL (3,[(0,2,3)]))) (RL (3,[(1,1,2)]))))) (RN (RN (RN (RN (RL (2,[])) (RL (3,[(2,0,3)]))) (RL (0,[(2,0,3)]))) (RN (RN (RL (1,[(1,0,1)])) (RL (1,[(1,1,2)]))) (RL (3,[(3,1,3)])))) (RN (RN (RN (RL (5,[(1,0,2)])) (RL (1,[(3,2,3)]))) (RL (2,[(1,0,1)]))) (RN (RL (9,[])) (RL (13,[])))))) (RN (RN (RN (RN (RN (RL (1,[])) (RL (3,[(0,0,3),(0,0,2)]))) (RL (0,[(0,0,3)]))) (RN (RN (RL (7,[])) (RL (5,[(2,1,3)]))) (RL (5,[])))) (RN (RN (RN (RL (4,[(1,0,1)])) (RL (5,[(0,1,3)]))) (RL (12,[]))) (RN (RN (RL (0,[(0,0,1)])) (RL (3,[(1,2,3)]))) (RL (3,[(3,1,2)]))))) (RN (RN (RN (RN (RL (3,[])) (RL (3,[(2,0,2)]))) (RL (0,[(1,1,2)]))) (RN (RN (RL (8,[])) (RL (3,[(1,0,2)]))) (RL (1,[(1,0,3)])))) (RN (RN (RN (RL (6,[])) (RL (3,[(0,0,2),(1,4,1)]))) (RL (5,[(2,0,2)]))) (RN (RL (10,[])) (RL (4,[])))))))
def s19_t : Tabs := (46,80,s19_C.map (mkCut true s19_Z),(RN (RN (RN (RN (RN (RN (RN (RL (1,0)) (RL (21,22))) (RL (10,9))) (RN (RL (11,9)) (RL (11,27)))) (RN (RN (RN (RL (18,26)) (RL (14,13))) (RL (7,22))) (RN (RL (5,9)) (RL (7,6))))) (RN (RN (RN (RN (RL (1,9)) (RL (3,22))) (RL (10,0))) (RN (RL (17,25)) (RL (14,30)))) (RN (RN (RN (RL (10,30)) (RL (19,27))) (RL (17,23))) (RN (RL (5,23)) (RL (14,2)))))) (RN (RN (RN (RN (RN (RL (10,26)) (RL (21,29))) (RL (5,8))) (RN (RL (1,2)) (RL (14,9)))) (RN (RN (RN (RL (18,16)) (RL (18,8))) (RL (14,26))) (RN (RL (19,26)) (RL (10,23))))) (RN (RN (RN (RN (RL (7,23)) (RL (10,27))) (RL (11,26))) (RN (RL (1,23)) (RL (17,26)))) (RN (RN (RN (RL (18,2)) (RL (21,20))) (RL (1,12))) (RN (RL (3,0)) (RL (17,24))))))) (RN (RN (RN (RN (RN (RN (RL (10,8)) (RL (21,25))) (RL (5,13))) (RN (RL (1,4)) (RL (1,25)))) (RN (RN (RN (RL (3,2)) (RL (17,20))) (RL (1,13))) (RN (RL (14,12)) (RL (10,4))))) (RN (RN (RN (RN (RL (10,2)) (RL (10,13))) (RL (10,6))) (RN (RL (18,0)) (RL (17,9)))) (RN (RN (RN (RL (17,16)) (RL (21,9))) (RL (18,23))) (RN (RL (1,16)) (RL (17,8)))))) (RN (RN (RN (RN (RN (RL (18,22)) (RL (3,8))) (RL (5,22))) (RN (RL (14,8)) (RL (14,22)))) (RN (RN (RN (RL (1,8)) (RL (19,24))) (RL (17,0))) (RN (RL (5,0)) (RL (14,0))))) (RN (RN (RN (RN (RL (19,23)) (RL (14,6))) (RL (21,23))) (RN (RL (5,4)) (RL (1,24)))) (RN (RN (RN (RL (3,23)) (RL (21,24))) (RL (5,12))) (RN (RL (10,12)) (RL (18,6)))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_W : TabsP true s19_R s19_T s19_t := ⟨cutsGoodT s19_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s19_D2 : BTree StP := BL []
theorem s19_I2 : LevelNT true s19_T 2 s19_D2 := levelEmpty
noncomputable def s19_G3x0 : List StP := [([w41,w47,w79,w84],[2,4,16,22,12,59,6]),([w22,w35,w49,w79],[12,9,1,3,22,19,31]),([w25,w35,w49,w79],[1,2,11,12,30,44,62,56,6]),([w49,w84,w85,w91],[1,12,68,16,10,45,22,44,56]),([w14,w42,w47,w59],[36,3,1,37,9,18,28,58,60]),([w40,w44,w47,w79],[1,2,3,23,9,5,33]),([w40,w42,w47,w80],[1,3,23,33,2,12,4,37]),([w14,w48,w59,w91],[1,37,3,55,18,28,30,58,60,36,43,13])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_G3x0_ok : K true s19_T s19_t 2 s19_D2 s19_G3x0 = true := rfl
noncomputable def s19_D3 : BTree StP := (BL s19_G3x0)
theorem s19_I3 : LevelNT true s19_T 3 s19_D3 := (LL s19_B s19_W s19_I2 s19_G3x0_ok)
noncomputable def s19_G4x0 : List StP := [([w23,w40,w48,w79,w91],[1,20,4,5,9,3,19,2,13,51,30,23]),([0x00c000cc00c000cc,w40,w49,w79,w91],[1,3,16,10,9,5,45,6,2,22]),([w14,w49,w59,w79,w91],[3,2,65,41,1,6,18,28,12,38,61]),([w40,w49,w79,w85,w91],[1,3,2,11,10,16,6,5,15,4,0]),([w40,w44,w49,w79,w91],[1,9,5,3,16,46,4,19,31,2,23,0]),([w48,0xeeeeeeaaeeeeeeaa,w59,w79,w91],[5,3,33,1,2,70,51,55,36,18,28,44,25,42,43,13,50,0]),([0x222222aa222222aa,w48,w59,w79,w91],[9,3,5,1,2,33,18,28,30,32,20,22,25,42,43,13]),([0x0c0c0c000c0c0c00,w40,w48,w79,w91],[1,9,5,3,4,20,46,2,13,51,30,23])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_G4x0_ok : K true s19_T s19_t 3 s19_D3 s19_G4x0 = true := rfl
noncomputable def s19_G4x1 : List StP := [([w22,w47,w49,w79,w84],[12,27,1,3,46,4,23,69,19,31,6,0]),([w25,w47,w49,w79,w84],[4,16,2,12,1,27,3,30,23,31,6,0]),([w22,w40,w42,w47,w79],[1,4,13,23,2,5,46,3,33,37,105,0]),([w40,w41,w47,w79],[1,2,13,6,16,5,4,17,10,22,9,101,105,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_G4x1_ok : K true s19_T s19_t 3 s19_D3 s19_G4x1 = true := rfl
noncomputable def s19_G4x2 : List StP := [([w35,w47,w49,w59,w79],[12,9,1,2,15,41,31,18,28,22,64,32,20,35,47,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_G4x2_ok : K true s19_T s19_t 3 s19_D3 s19_G4x2 = true := rfl
noncomputable def s19_G4x3 : List StP := [([w45,w47,w59,w79,w84],[7,22,12,2,27,1,32,20,31,35,47,18,28,93]),([w41,w49,w79,w84,w91],[16,12,10,1,4,2,3,76,55,22,6,59,44,0]),([w40,w47,w48,w59,w79],[1,9,5,3,2,39,33,18,28,29,43,13,32,20,25,42]),([w13,w40,w41,w79,w91],[1,2,4,13,16,10,6,12,105]),([w14,w47,w49,w59,w79],[1,6,41,3,2,19,18,28,12,36,32,20,38,61,0]),([w40,w47,w49,w79,w80],[1,3,16,2,9,4,19,27,46,23,5,0]),([w40,w46,w47,w79],[1,2,3,38,7,5,4,17,57,22,111,92]),([w40,w47,w49,w79,w81],[1,3,16,2,9,54,4,19,30,23,5,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_G4x3_ok : K true s19_T s19_t 3 s19_D3 s19_G4x3 = true := rfl
noncomputable def s19_G4x4 : List StP := [([w47,w49,w59,w79,0xffeeffaaffeeffaa],[2,12,3,41,1,36,15,32,20,9,31,35,47,18,28,6]),([w35,w49,w59,w79,w91],[1,12,2,15,11,18,28,6,30,32,20,35,47,64,62,0]),([w42,w47,w52,w59,w79],[36,39,1,2,5,33,32,20,37,3,18,28,25,42,0]),([w40,w42,w47,w59,w86],[1,2,3,5,33,39,18,28,75,32,20,37,43,13,29,25,42,93]),([0x000ccccc000ccccc,w40,w49,w79,w91],[1,5,15,6,10,2,16,4,30,23,54,101])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_G4x4_ok : K true s19_T s19_t 3 s19_D3 s19_G4x4 = true := rfl
noncomputable def s19_D4 : BTree StP := (BN (BN (BN (BL s19_G4x0) (BL s19_G4x1)) (BL s19_G4x2)) (BN (BL s19_G4x3) (BL s19_G4x4)))
theorem s19_I4 : LevelNT true s19_T 4 s19_D4 := (LN (LN (LN (LL s19_B s19_W s19_I3 s19_G4x0_ok) (LL s19_B s19_W s19_I3 s19_G4x1_ok)) (LL s19_B s19_W s19_I3 s19_G4x2_ok)) (LN (LL s19_B s19_W s19_I3 s19_G4x3_ok) (LL s19_B s19_W s19_I3 s19_G4x4_ok)))
noncomputable def s19_G5x0 : List StP := [([w23,w49,w79,w84,w91],[7,12,1,45,27,20,3,14,2,6,86,88,89]),([w45,w49,w59,w79,w84,w91],[4,15,12,27,7,8,11,10,88,94,0]),([w49,w79,w84,w90,w91],[11,2,7,1,4,15,8,35,80,24,14,38,12,92,96,100,85]),([w12,w49,w79,w90,w91],[7,2,1,24,3,11,15,19,35,6,103,96,89]),([w49,0xeeaaeeaaeeaaeeaa,w59,w79,w91],[33,1,5,4,7,11,73,8,15,10,27,24,34,6,96,91,94]),([w40,w46,w49,w79,w91],[5,7,1,8,11,3,15,57,21,14,103,111,92,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_G5x0_ok : K true s19_T s19_t 4 s19_D4 s19_G5x0 = true := rfl
noncomputable def s19_G5x1 : List StP := [([w40,w49,w59,w79,w86,w91],[1,3,2,4,9,19,27,13,111,96,95,81,121]),([w40,w48,w59,w79,w91],[2,1,9,34,4,3,17,8,26,24,53,49,96,121,0]),([w40,w48,w49,w59,w79,w91],[1,9,3,4,5,19,31,18,25,13,102,117,95,81,106,121,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_G5x1_ok : K true s19_T s19_t 4 s19_D4 s19_G5x1 = true := rfl
noncomputable def s19_G5x2 : List StP := [([w49,w59,w79,0xffaa0000ffaa0000,w84,w91],[2,4,40,12,8,63,1,15,31,6,14,88]),([w40,w49,w59,w79,0xff55ff00ff55ff00,w91],[1,7,2,40,3,4,8,9,14,5,95,89,111]),([w23,w40,w49,w79,w91,w95],[1,4,20,45,14,21,9,3,10,2,13,52,5,7,112,106,0]),([w7,w40,w47,w59,w79],[26,4,9,22,29,34,17,8,7,6,101,96]),([w40,w49,w79,w87,w91],[79,40,66,2,6,10,4,8,16,101,96,0]),([w40,w49,w79,w81,w91],[2,1,40,3,4,16,9,21,14,10,8,5,96,106,0]),([w49,w59,w79,w83,w91],[11,63,14,4,6,7,15,17,8,111,92]),([0xaaaaffaaaaaaffaa,w49,w59,w79,w91],[1,71,11,26,4,9,48,8,15,7,24,14,92,102])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_G5x2_ok : K true s19_T s19_t 4 s19_D4 s19_G5x2 = true := rfl
noncomputable def s19_G5x3 : List StP := [([w7,w40,w49,0xf0f0fcfcf0f0fcfc,w79],[1,5,6,10,22,4,29,8,13,16,32,3,96,119,116]),([w7,w25,w40,w49,w79],[1,5,6,4,10,23,11,14,8,21,3,13,16,2,96,119,124])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_G5x3_ok : K true s19_T s19_t 4 s19_D4 s19_G5x3 = true := rfl
noncomputable def s19_G5x4 : List StP := [([w22,w40,w47,w49,w79],[1,5,9,8,16,2,3,13,19,23,105,101,0]),([w49,w52,w59,w79,w91],[14,21,2,65,4,6,41,10,39,111,120,95,108,0]),([w25,w40,w47,w49,w79],[5,9,1,2,8,16,3,13,19,23,105,101,96,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_G5x4_ok : K true s19_T s19_t 4 s19_D4 s19_G5x4 = true := rfl
noncomputable def s19_G5x5 : List StP := [([w47,w49,w59,w79,w84,w91],[4,12,1,27,2,7,20,31,35,18,6,96,97,87,95,0]),([w25,w49,w79,w84,w91],[2,11,4,16,12,1,27,14,13,3,10,6,88,96,0]),([w13,w25,w40,w49,w79,w91],[1,4,13,16,10,2,21,11,6,14,5,3,37,106,105,96,0]),([w47,w49,w52,w59,w79],[4,5,1,2,6,39,41,10,17,36,3,111,101,108,98,0]),([w40,w47,w49,w79,w90],[1,3,38,25,7,4,2,17,8,29,15,5,111,92,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_G5x5_ok : K true s19_T s19_t 4 s19_D4 s19_G5x5 = true := rfl
noncomputable def s19_G5x6 : List StP := [([w12,w25,w49,w79,w91],[2,1,6,9,14,11,19,12,3,105,96,104]),([w40,w41,w49,w79,w91],[5,1,10,6,16,11,13,4,21,14,3,105,101,116,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_G5x6_ok : K true s19_T s19_t 4 s19_D4 s19_G5x6 = true := rfl
noncomputable def s19_G5x7 : List StP := [([w47,w49,w59,w79,w84],[4,3,1,12,2,7,15,24,27,26,48,8,29,6,92,96,97,98,0]),([w7,w49,w59,w79,w84],[4,10,24,12,22,29,3,7,27,48,8,2,15,6,96,91,99]),([w40,w42,w47,w59,w79],[3,29,1,2,4,5,8,17,24,26,34,113,83,114,0]),([w7,w13,w40,w59,w79],[2,1,7,4,5,29,22,8,10,24,34,6,92,96,83]),([w40,w47,w49,w59,w79,w86],[1,4,2,9,3,39,19,27,13,7,111,96,98,117,0]),([w40,w47,w49,w59,w79,w95],[1,4,9,2,54,3,39,19,18,30,44,11,13,7,20,78,5,82,117,118,0]),([w7,w40,w49,w79,w90],[1,4,3,22,29,25,38,10,8,15,24,7,2,5,96,123,122]),([0x00cccccc00cccccc,w40,w59,w79,w91],[11,14,21,4,6,7,15,17,8,111,92])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_G5x7_ok : K true s19_T s19_t 4 s19_D4 s19_G5x7 = true := rfl
noncomputable def s19_D5 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s19_G5x0) (BL s19_G5x1)) (BL [])) (BL s19_G5x2)) (BL s19_G5x3)) (BL s19_G5x4)) (BN (BL s19_G5x5) (BN (BL s19_G5x6) (BL s19_G5x7))))
theorem s19_I5 : LevelNT true s19_T 5 s19_D5 := (LN (LN (LN (LN (LN (LN (LL s19_B s19_W s19_I4 s19_G5x0_ok) (LL s19_B s19_W s19_I4 s19_G5x1_ok)) levelEmpty) (LL s19_B s19_W s19_I4 s19_G5x2_ok)) (LL s19_B s19_W s19_I4 s19_G5x3_ok)) (LL s19_B s19_W s19_I4 s19_G5x4_ok)) (LN (LL s19_B s19_W s19_I4 s19_G5x5_ok) (LN (LL s19_B s19_W s19_I4 s19_G5x6_ok) (LL s19_B s19_W s19_I4 s19_G5x7_ok))))
noncomputable def s19_G6x0 : List StP := [([w49,w59,w79,w84,w91],[2,4,7,11,48,24,27,15,3,26,8,85,92,96,81,95,0]),([w40,w49,w59,w79,w84,w91],[11,15,8,5,2,3,4,77,1,88,83,85,101,102]),([w12,w49,w59,w79,w91],[8,7,2,40,3,72,9,1,12,83,89,96,85,0]),([w38,w40,w49,w59,w79,w91],[2,7,3,17,34,18,26,96,83,107,85,106]),([w40,w49,w59,w79,w91,0xffffaaaaffffaaaa],[2,5,7,17,6,74,1,26,25,49,96,83,109,106]),([0x5555000055550000,w40,w49,w59,w79,w91],[11,9,8,17,7,4,5,49,14,1,111,83,95,110,90,0]),([w23,w40,w49,w79,w91],[1,5,7,3,20,45,4,21,2,14,112,83,106,111,92,0]),([w40,w42,w49,w59,w79,w91],[7,3,1,5,11,40,24,34,2,96,83,106,84,0]),([w13,w40,w49,w59,w79,w91],[1,3,7,2,5,4,18,26,25,21,92,83,115,96,106,101,0]),([w40,w49,w79,w90,w91],[1,2,3,11,38,66,17,4,7,8,5,15,106,92,96,103,88,111,84,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_G6x0_ok : K true s19_T s19_t 5 s19_D5 s19_G6x0 = true := rfl
noncomputable def s19_G6x1 : List StP := [([w40,w49,w59,w75,w79,w91],[14,6,5,4,11,15,7,17,8,21,3,52,111,92,81,95,125,82,106,0]),([w40,w49,w59,w79,w91,w95],[1,2,4,9,3,67,17,10,8,49,26,53,52,5,7,96,126,82,81,95,106,0]),([w9,w40,w49,w59,w79,w91],[1,11,26,4,9,15,7,67,8,24,14,5,17,50,92,126,102,81,106,95,0]),([w17,w40,w49,w59,w79,w91],[2,1,6,17,5,4,10,3,21,7,8,53,50,96,111,101,84,106])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_G6x1_ok : K true s19_T s19_t 5 s19_D5 s19_G6x1 = true := rfl
noncomputable def s19_G6x2 : List StP := [([w40,w47,w49,w59,w79],[5,7,8,1,3,26,9,19,29,25,83,117,101,92,0]),([w40,w47,w49,w59,w79,w91],[8,14,9,26,34,19,11,101,83,96,117,106,111,92,0]),([w7,w40,w49,w59,w79],[5,7,8,1,3,10,6,29,2,25,83,116,96,0]),([w7,w40,w49,w59,w79,w91],[5,10,24,6,21,2,40,25,96,83,116,106,0]),([w25,w40,w49,w79,w91],[1,2,5,11,14,21,16,17,10,13,8,3,6,105,106,96,88,84,101,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_G6x2_ok : K true s19_T s19_t 5 s19_D5 s19_G6x2 = true := rfl
noncomputable def s19_D6 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s19_G6x0) (BL [])) (BL [])) (BL s19_G6x1)) (BL [])) (BL [])) (BL s19_G6x2))
theorem s19_I6 : LevelNT true s19_T 6 s19_D6 := (LN (LN (LN (LN (LN (LN (LL s19_B s19_W s19_I5 s19_G6x0_ok) levelEmpty) levelEmpty) (LL s19_B s19_W s19_I5 s19_G6x1_ok)) levelEmpty) levelEmpty) (LL s19_B s19_W s19_I5 s19_G6x2_ok))
noncomputable def s19_G7x0 : List StP := [([w40,w49,w59,w79,w91],[1,2,4,6,3,21,7,11,17,10,8,14,26,25,84,83,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_G7x0_ok : K true s19_T s19_t 6 s19_D6 s19_G7x0 = true := rfl
noncomputable def s19_D7 : BTree StP := (BL s19_G7x0)
theorem s19_I7 : LevelNT true s19_T 7 s19_D7 := (LL s19_B s19_W s19_I6 s19_G7x0_ok)
theorem s19_L : LowN true s19_R s19_T 8 := lowSearchT s19_B s19_I7 0 rfl
def s20_T : Nat := 0x03aaeeaa03aaeeaa
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,24,28),(3,2,10),(4,8,24)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_slice : SliceN true s20_R s20_T (0x000000000f0f0f0f,6,[0,3,1,4]) := mkSlice (w := 0) s20_B s6_B s6_L rfl
theorem s20_L : LowN true s20_R s20_T 7 := lowProjected (k := 6) s20_B s20_slice (by decide)
def s21_T : Nat := 0x000ffefe000ffefe
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,16,24),(4,0,16)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s21_slice : SliceN true s21_R s21_T (0x0000000000ff00ff,5,[0,1,2,4]) := mkSlice (w := 0) s21_B s8_B s8_L rfl
theorem s21_L : LowN true s21_R s21_T 6 := lowProjected (k := 5) s21_B s21_slice (by decide)
def s22_T : Nat := 0x0eeefeee0eeefeee
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12),(4,12,28)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_slice : SliceN true s22_R s22_T (0x0000000033333333,4,[0,2,3,4]) := mkSlice (w := 0) s22_B s16_B s16_L rfl
theorem s22_L : LowN true s22_R s22_T 5 := lowProjected (k := 4) s22_B s22_slice (by decide)
def s23_T : Nat := 0x0efe0efe0efe0efe
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s23_slice : SliceN true s23_R s23_T (0x0000000000003333,3,[0,2,3]) := mkSlice (w := 0) s23_B s5_B s5_L rfl
theorem s23_L : LowN true s23_R s23_T 4 := lowProjected (k := 3) s23_B s23_slice (by decide)
def s24_T : Nat := 0xeac8eac8eac8eac8
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := rfl
def s24_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_Y : ∀ q ∈ s24_Z, SliceN true s24_R s24_T q := by
  intro q h; cases h
def s24_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s24_t : Tabs := (0,9,s24_C.map (mkCut true s24_Z),(RN (RN (RN (RN (RL (3,1)) (RL (9,12))) (RL (6,10))) (RN (RL (6,2)) (RL (9,0)))) (RN (RN (RL (3,2)) (RL (6,12))) (RN (RL (6,4)) (RL (9,1))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_W : TabsP true s24_R s24_T s24_t := ⟨cutsGoodT s24_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s24_D2 : BTree StP := BL []
theorem s24_I2 : LevelNT true s24_T 2 s24_D2 := levelEmpty
noncomputable def s24_G3x0 : List StP := [([w40,w49,w59,w79],[4,2,3,8,1,9,7,6,5])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_G3x0_ok : K true s24_T s24_t 2 s24_D2 s24_G3x0 = true := rfl
noncomputable def s24_D3 : BTree StP := (BL s24_G3x0)
theorem s24_I3 : LevelNT true s24_T 3 s24_D3 := (LL s24_B s24_W s24_I2 s24_G3x0_ok)
theorem s24_L : LowN true s24_R s24_T 4 := lowSearchT s24_B s24_I3 0 rfl
def s25_T : Nat := 0xaac0aac0aac0aac0
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_slice : SliceN true s25_R s25_T (0x000000000000cccc,3,[0,2,3]) := mkSlice (w := 2) s25_B s3_B s3_L rfl
theorem s25_L : LowN true s25_R s25_T 4 := lowProjected (k := 3) s25_B s25_slice (by decide)
def s26_T : Nat := 0xa8a8cc00a8a8cc00
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,18,19),(1,8,10),(2,17,21),(3,2,10),(4,3,19)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := rfl
def s26_Z : List SliceD := [(0x00000000aaaaaaaa,4,[1,4,2,3]),(0x00000000f0f0f0f0,4,[0,1,3,4]),(0x000000000c0c0c0c,3,[0,3,4]),(0x00000000ff00ff00,4,[0,1,2,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s26_Y : ∀ q ∈ s26_Z, SliceN true s26_R s26_T q := by
  unfold s26_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 1) s26_B s24_B s24_L rfl,mkSlice (w := 4) s26_B s25_B s25_L rfl,mkSlice (w := 2) s26_B s3_B s3_L rfl,mkSlice (w := 8) s26_B s17_B s17_L rfl,by simp⟩
def s26_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RN (RL (1,[])) (RL (3,[]))))
def s26_t : Tabs := (4,29,s26_C.map (mkCut true s26_Z),(RN (RN (RN (RN (RN (RL (10,8)) (RL (14,6))) (RN (RL (19,2)) (RL (21,5)))) (RN (RN (RL (10,12)) (RL (19,7))) (RN (RL (10,3)) (RL (27,26))))) (RN (RN (RN (RL (10,2)) (RL (19,3))) (RN (RL (19,22)) (RL (21,17)))) (RN (RN (RL (14,8)) (RL (21,0))) (RL (10,30))))) (RN (RN (RN (RN (RL (19,17)) (RL (14,26))) (RN (RL (19,18)) (RL (21,12)))) (RN (RN (RL (14,2)) (RL (19,26))) (RL (10,18)))) (RN (RN (RN (RL (10,6)) (RL (19,6))) (RN (RL (21,16)) (RL (21,20)))) (RN (RN (RL (10,26)) (RL (21,1))) (RL (11,3)))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s26_W : TabsP true s26_R s26_T s26_t := ⟨cutsGoodT s26_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s26_D2 : BTree StP := BL []
theorem s26_I2 : LevelNT true s26_T 2 s26_D2 := levelEmpty
noncomputable def s26_G3x0 : List StP := [([w9,w39,w49,w59],[2,1,3,9,26,4,6,20,23,5,7])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s26_G3x0_ok : K true s26_T s26_t 2 s26_D2 s26_G3x0 = true := rfl
noncomputable def s26_D3 : BTree StP := (BL s26_G3x0)
theorem s26_I3 : LevelNT true s26_T 3 s26_D3 := (LL s26_B s26_W s26_I2 s26_G3x0_ok)
noncomputable def s26_G4x0 : List StP := [([w39,w49,w59,w79,w91],[1,3,2,10,8,11,12,22,9,5,7,4,6,18,15,0]),([w9,w40,w49,w59,w91],[2,10,1,3,19,13,4,6,14,11,12,5,7,21,24,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s26_G4x0_ok : K true s26_T s26_t 3 s26_D3 s26_G4x0 = true := rfl
noncomputable def s26_D4 : BTree StP := (BL s26_G4x0)
theorem s26_I4 : LevelNT true s26_T 4 s26_D4 := (LL s26_B s26_W s26_I3 s26_G4x0_ok)
noncomputable def s26_G5x0 : List StP := [([w40,w49,w59,w79,w91],[28,25,17,1,8,27,2,16,29,32,31,30,33,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s26_G5x0_ok : K true s26_T s26_t 4 s26_D4 s26_G5x0 = true := rfl
noncomputable def s26_D5 : BTree StP := (BL s26_G5x0)
theorem s26_I5 : LevelNT true s26_T 5 s26_D5 := (LL s26_B s26_W s26_I4 s26_G5x0_ok)
theorem s26_L : LowN true s26_R s26_T 6 := lowSearchT s26_B s26_I5 0 rfl
def s27_T : Nat := 0x002efe2e002efe2e
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,4,12),(4,9,25)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := rfl
def s27_Z : List SliceD := [(0x0000000055555555,5,[1,3,2,4]),(0x0000000030303030,3,[0,3,4]),(0x0000000044444444,3,[4,2,3]),(0x000000000000ffff,5,[3,0,1,2]),(0x00000000000000ff,3,[0,1,2]),(0x00000000ffff0000,4,[0,1,2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_Y : ∀ q ∈ s27_Z, SliceN true s27_R s27_T q := by
  unfold s27_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s27_B s15_B s15_L rfl,mkSlice (w := 4) s27_B s5_B s5_L rfl,phaseSlice (w := 2) (flip := true) s3_B s3_L rfl,mkSlice (w := 0) s27_B s7_B s7_L rfl,mkSlice (w := 0) s27_B s5_B s5_L rfl,mkSlice (w := 16) s27_B s18_B s18_L rfl,by simp⟩
def s27_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (0,[])) (RL (0,[(2,1,3)]))) (RL (4,[]))) (RN (RL (2,[])) (RL (3,[])))) (RN (RN (RL (1,[])) (RL (5,[]))) (RN (RL (3,[(1,1,2)])) (RL (3,[(3,0,3)])))))
def s27_t : Tabs := (9,29,s27_C.map (mkCut true s27_Z),(RN (RN (RN (RN (RN (RL (1,0)) (RL (2,8))) (RN (RL (10,26)) (RL (12,0)))) (RN (RN (RL (2,6)) (RL (5,6))) (RN (RL (10,8)) (RL (18,22))))) (RN (RN (RN (RL (12,4)) (RL (2,26))) (RN (RL (17,25)) (RL (15,7)))) (RN (RN (RL (5,7)) (RL (9,0))) (RL (1,16))))) (RN (RN (RN (RN (RL (2,0)) (RL (2,25))) (RN (RL (12,28)) (RL (12,24)))) (RN (RN (RL (9,8)) (RL (5,29))) (RL (1,4)))) (RN (RN (RN (RL (12,8)) (RL (3,7))) (RN (RL (5,4)) (RL (17,16)))) (RN (RN (RL (9,25)) (RL (9,26))) (RL (1,25)))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_W : TabsP true s27_R s27_T s27_t := ⟨cutsGoodT s27_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s27_D3 : BTree StP := BL []
theorem s27_I3 : LevelNT true s27_T 3 s27_D3 := levelEmpty
noncomputable def s27_G4x0 : List StP := [([w9,w49,w53,w59,w79],[5,4,21,1,6,24,8,3,2,18,16])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G4x0_ok : K true s27_T s27_t 3 s27_D3 s27_G4x0 = true := rfl
noncomputable def s27_D4 : BTree StP := (BL s27_G4x0)
theorem s27_I4 : LevelNT true s27_T 4 s27_D4 := (LL s27_B s27_W s27_I3 s27_G4x0_ok)
noncomputable def s27_G5x0 : List StP := [([w49,w53,w59,w79,w91],[4,3,10,11,29,1,2,6,28,32,31,33,0]),([w15,w40,w49,w59,w79,w91],[1,2,8,7,12,11,9,4,5,3,23,17,25,26,37,35]),([w9,w40,w49,w59,w79],[1,2,5,4,9,19,22,8,7,6,13,20,10,12,3,36,38,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G5x0_ok : K true s27_T s27_t 4 s27_D4 s27_G5x0 = true := rfl
noncomputable def s27_D5 : BTree StP := (BL s27_G5x0)
theorem s27_I5 : LevelNT true s27_T 5 s27_D5 := (LL s27_B s27_W s27_I4 s27_G5x0_ok)
noncomputable def s27_G6x0 : List StP := [([w40,w49,w59,w79,w91],[1,2,5,3,9,4,27,10,7,11,13,14,6,15,30,36,31,32,34,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G6x0_ok : K true s27_T s27_t 5 s27_D5 s27_G6x0 = true := rfl
noncomputable def s27_D6 : BTree StP := (BL s27_G6x0)
theorem s27_I6 : LevelNT true s27_T 6 s27_D6 := (LL s27_B s27_W s27_I5 s27_G6x0_ok)
theorem s27_L : LowN true s27_R s27_T 7 := lowSearchT s27_B s27_I6 0 rfl
def s28_T : Nat := 0x03aa03aa03aa03aa
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s28_slice : SliceN true s28_R s28_T (0x0000000000000f0f,3,[0,3,1]) := mkSlice (w := 0) s28_B s5_B s5_L rfl
theorem s28_L : LowN true s28_R s28_T 4 := lowProjected (k := 3) s28_B s28_slice (by decide)
def s29_T : Nat := 0x000a33fa000a33fa
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8),(4,4,20)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := rfl
def s29_Z : List SliceD := [(0x000000000f0f0f0f,4,[0,1,4,3]),(0x00000000cccccccc,4,[0,2,4,3]),(0x0000000000330033,3,[0,2,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s29_Y : ∀ q ∈ s29_Z, SliceN true s29_R s29_T q := by
  unfold s29_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s29_B s28_B s28_L rfl,mkSlice (w := 2) s29_B s18_B s18_L rfl,mkSlice (w := 0) s29_B s5_B s5_L rfl,by simp⟩
def s29_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s29_t : Tabs := (3,12,s29_C.map (mkCut true s29_Z),(RN (RN (RN (RN (RL (3,2)) (RL (12,14))) (RL (6,22))) (RN (RN (RL (6,2)) (RL (17,21))) (RL (8,24)))) (RN (RN (RN (RL (5,21)) (RL (17,16))) (RL (8,10))) (RN (RN (RL (6,14)) (RL (17,25))) (RL (9,11))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s29_W : TabsP true s29_R s29_T s29_t := ⟨cutsGoodT s29_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s29_D4 : BTree StP := BL []
theorem s29_I4 : LevelNT true s29_T 4 s29_D4 := levelEmpty
noncomputable def s29_G5x0 : List StP := [([w40,w49,w59,w79,w91],[1,3,4,5,12,11,6,2,10,7,8,9,15,13,14])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s29_G5x0_ok : K true s29_T s29_t 4 s29_D4 s29_G5x0 = true := rfl
noncomputable def s29_D5 : BTree StP := (BL s29_G5x0)
theorem s29_I5 : LevelNT true s29_T 5 s29_D5 := (LL s29_B s29_W s29_I4 s29_G5x0_ok)
theorem s29_L : LowN true s29_R s29_T 6 := lowSearchT s29_B s29_I5 0 rfl
def stop_T : Nat := 0x030fff0f03aafaaa
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,24,26),(2,8,12),(3,4,12),(4,8,24),(5,0,32)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0x3333333333333333,8,[0,3,5,4,2]),(0x5555555555555555,8,[5,3,1,2,4]),(0x000000000f0f0f0f,4,[0,3,4,1]),(0x00000000ff00ff00,5,[0,2,1,4]),(0x000000000f000f00,3,[0,4,1]),(0x000000000f0f0000,3,[0,3,1]),(0x00000000ffffffff,7,[0,2,1,3,4]),(0xff00ff00ff00ff00,6,[0,5,2,1,4]),(0x0f0f0f0f0f0f0f0f,5,[0,5,3,4,1]),(0x0000000055555555,5,[3,2,1,4]),(0x0f000f000f000f00,4,[0,5,4,1]),(0x0f0f00000f0f0000,4,[0,5,3,1]),(0xaaaaaaaaaaaaaaaa,6,[4,2,1,5,3]),(0xcccccccccccccccc,7,[0,5,2,3,4]),(0x0000333300003333,5,[3,0,5,2]),(0x0000cccc0000cccc,5,[3,0,5,2]),(0x0000000033003300,4,[0,2,4]),(0x00000000c0c0c0c0,3,[0,3,4]),(0x0000000030303030,3,[0,3,4]),(0x0000000033330000,3,[0,3,2]),(0xffff0000ffff0000,6,[0,1,5,3,2]),(0x0000000055005500,4,[2,1,4]),(0xaaaa0000aaaa0000,4,[2,3,1,5]),(0x5555555500000000,4,[4,2,1,3]),(0x3030303030303030,4,[0,3,5,4]),(0xcccc0000cccc0000,4,[0,5,2,3]),(0x0000003300000033,3,[0,5,2]),(0x0033000000330000,3,[0,5,2]),(0x000000cc000000cc,3,[0,5,2]),(0x00cc000000cc0000,3,[0,5,2]),(0x3300330033003300,5,[0,5,2,4]),(0xc0c0c0c0c0c0c0c0,4,[0,3,5,4]),(0x3333000033330000,4,[0,3,5,2]),(0x4444444400000000,3,[4,2,3]),(0x0000000033333333,6,[0,3,2,4]),(0x00000000ffff0000,4,[0,1,2,3]),(0xaaaaaaaa00000000,4,[4,2,1,3]),(0x0000111100001111,3,[3,5,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_Y : ∀ q ∈ stop_Z, SliceN true stop_R stop_T q := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) stop_B s11_B s11_L rfl,mkSlice (w := 0) stop_B s19_B s19_L rfl,mkSlice (w := 0) stop_B s16_B s16_L rfl,mkSlice (w := 8) stop_B s13_B s13_L rfl,mkSlice (w := 8) stop_B s5_B s5_L rfl,mkSlice (w := 16) stop_B s5_B s5_L rfl,mkSlice (w := 0) stop_B s20_B s20_L rfl,mkSlice (w := 8) stop_B s21_B s21_L rfl,mkSlice (w := 0) stop_B s22_B s22_L rfl,mkSlice (w := 0) stop_B s12_B s12_L rfl,mkSlice (w := 8) stop_B s23_B s23_L rfl,mkSlice (w := 16) stop_B s23_B s23_L rfl,phaseSlice (w := 1) (flip := true) s26_B s26_L rfl,mkSlice (w := 2) stop_B s27_B s27_L rfl,mkSlice (w := 0) stop_B s7_B s7_L rfl,mkSlice (w := 2) stop_B s7_B s7_L rfl,mkSlice (w := 8) stop_B s2_B s2_L rfl,mkSlice (w := 6) stop_B s5_B s5_L rfl,mkSlice (w := 4) stop_B s5_B s5_L rfl,mkSlice (w := 16) stop_B s5_B s5_L rfl,mkSlice (w := 16) stop_B s29_B s29_L rfl,mkSlice (w := 8) stop_B s14_B s14_L rfl,phaseSlice (w := 17) (flip := true) s24_B s24_L rfl,phaseSlice (w := 32) (flip := true) s17_B s17_L rfl,mkSlice (w := 4) stop_B s10_B s10_L rfl,mkSlice (w := 18) stop_B s18_B s18_L rfl,mkSlice (w := 0) stop_B s5_B s5_L rfl,mkSlice (w := 16) stop_B s5_B s5_L rfl,mkSlice (w := 2) stop_B s5_B s5_L rfl,mkSlice (w := 18) stop_B s5_B s5_L rfl,mkSlice (w := 8) stop_B s8_B s8_L rfl,mkSlice (w := 6) stop_B s10_B s10_L rfl,mkSlice (w := 16) stop_B s9_B s9_L rfl,phaseSlice (w := 34) (flip := true) s3_B s3_L rfl,mkSlice (w := 0) stop_B s6_B s6_L rfl,mkSlice (w := 16) stop_B s28_B s28_L rfl,phaseSlice (w := 33) (flip := true) s17_B s17_L rfl,mkSlice (w := 0) stop_B s3_B s3_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (0,[(2,1,3),(1,1,2)]))) (RN (RL (20,[(1,1,4)])) (RL (0,[(0,1,3),(3,5,4)])))) (RN (RN (RL (3,[])) (RL (0,[(2,1,4),(1,5,2)]))) (RL (1,[(1,2,3),(1,0,1)])))) (RN (RN (RN (RL (0,[(1,0,2),(1,1,2),(3,6,4)])) (RL (1,[(0,1,3),(3,5,0)]))) (RN (RL (1,[(1,3,4),(1,2,3),(0,6,4)])) (RL (0,[(1,1,2),(0,5,4),(1,0,6)])))) (RN (RN (RL (1,[(3,0,3)])) (RL (0,[(2,3,4),(1,5,2)]))) (RL (13,[(1,2,4)]))))) (RN (RN (RN (RN (RL (12,[(1,1,2)])) (RL (6,[(3,2,4),(0,1,3)]))) (RN (RL (15,[])) (RL (1,[(1,1,4),(0,5,3)])))) (RN (RN (RL (0,[(0,3,4),(1,0,2)])) (RL (1,[(1,3,4),(0,5,1),(1,6,0),(3,3,7)]))) (RL (0,[(2,1,2)])))) (RN (RN (RN (RL (1,[(0,1,4),(3,2,4),(3,6,1)])) (RL (0,[(1,1,4),(0,5,3)]))) (RN (RL (1,[(1,0,1),(1,2,3),(0,6,1)])) (RL (0,[(3,2,3),(3,5,4)])))) (RN (RN (RL (1,[(0,1,4),(1,5,0)])) (RL (1,[(3,0,3),(0,1,4)]))) (RL (0,[(0,1,3),(1,5,4)])))))) (RN (RN (RN (RN (RN (RL (0,[(0,2,4),(1,0,2)])) (RL (13,[(2,2,3),(0,3,4)]))) (RN (RL (15,[(0,0,3)])) (RL (1,[(0,1,4),(1,5,0),(3,3,6)])))) (RN (RN (RL (21,[])) (RL (1,[(2,1,4),(0,3,4)]))) (RL (13,[(1,1,3)])))) (RN (RN (RN (RL (9,[(2,0,2)])) (RL (1,[(0,1,3),(0,1,4),(1,6,3)]))) (RN (RL (0,[(1,2,4)])) (RL (1,[(3,0,1)])))) (RN (RN (RL (1,[(0,1,4),(2,5,2)])) (RL (1,[(0,1,4),(1,0,3),(1,5,6)]))) (RL (1,[(2,1,2),(3,0,3)]))))) (RN (RN (RN (RN (RL (1,[(1,2,3),(0,5,1)])) (RL (6,[(0,1,3),(1,5,2)]))) (RN (RL (0,[(0,1,4),(0,1,3)])) (RL (0,[(3,2,3),(2,1,3)])))) (RN (RN (RL (23,[])) (RL (0,[(3,3,4),(3,5,1)]))) (RL (30,[(1,0,2)])))) (RN (RN (RN (RL (9,[(3,2,3)])) (RL (1,[(0,1,4),(3,1,3),(1,6,5)]))) (RL (29,[]))) (RN (RN (RL (1,[(0,1,3),(1,2,3)])) (RL (37,[]))) (RL (0,[(2,1,3),(1,5,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (3,[(1,1,2)])) (RL (1,[(3,2,4),(1,1,3)]))) (RN (RL (0,[(0,1,4)])) (RL (1,[(2,1,4),(0,1,4),(1,6,0)])))) (RN (RN (RL (0,[(0,1,4),(0,1,3),(1,0,2)])) (RL (0,[(2,1,3),(3,5,4)]))) (RL (0,[(1,1,2),(3,5,4)])))) (RN (RN (RN (RL (16,[])) (RL (7,[(1,0,4)]))) (RN (RL (0,[(1,3,4),(2,5,1)])) (RL (1,[(1,0,1),(1,0,4)])))) (RN (RN (RL (9,[(0,0,3)])) (RL (0,[(3,2,4),(1,2,4)]))) (RL (13,[(2,2,4)]))))) (RN (RN (RN (RN (RL (6,[(0,3,4),(1,1,2),(0,6,3)])) (RL (1,[(0,1,3),(1,5,0)]))) (RN (RL (0,[(0,1,3)])) (RL (1,[(2,1,4),(3,5,3)])))) (RN (RN (RL (0,[(1,3,4),(1,0,2)])) (RL (0,[(1,1,2),(0,5,3)]))) (RL (1,[(2,1,2),(1,5,3)])))) (RN (RN (RN (RL (7,[(3,3,4),(1,0,1)])) (RL (1,[(3,1,3),(1,5,4)]))) (RL (13,[]))) (RN (RN (RL (7,[(1,1,2),(1,5,0)])) (RL (0,[(0,1,3),(1,5,0)]))) (RL (32,[])))))) (RN (RN (RN (RN (RN (RL (8,[(1,0,1)])) (RL (1,[(3,2,4),(3,0,3)]))) (RN (RL (24,[])) (RL (1,[(0,1,4),(3,5,0)])))) (RN (RN (RL (0,[(1,0,2),(2,1,4),(1,6,2)])) (RL (20,[(1,0,3)]))) (RL (6,[(2,3,4),(1,1,2)])))) (RN (RN (RN (RL (18,[])) (RL (1,[(0,1,3),(0,1,4),(1,6,0),(3,3,7)]))) (RN (RL (0,[(2,2,4),(0,1,4)])) (RL (1,[(1,0,4),(0,5,1)])))) (RN (RN (RL (1,[(2,1,4),(0,1,4)])) (RL (0,[(2,1,3),(1,2,4)]))) (RL (0,[(2,1,3),(1,1,4)]))))) (RN (RN (RN (RN (RL (1,[(1,2,3),(0,1,4)])) (RL (6,[(0,1,3)]))) (RN (RL (26,[])) (RL (0,[(3,1,3),(1,5,4)])))) (RN (RN (RL (1,[(2,3,4)])) (RL (1,[(2,3,4),(0,1,4)]))) (RL (13,[(0,2,3),(0,3,4)])))) (RN (RN (RN (RL (1,[(2,1,4),(3,2,4)])) (RL (7,[(1,1,4)]))) (RL (1,[(1,2,3),(1,1,4)]))) (RN (RN (RL (10,[])) (RL (1,[(0,1,4),(2,5,2),(1,6,3)]))) (RL (1,[(1,0,3),(3,2,4),(3,6,1)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (0,[(1,0,2)])) (RL (1,[(3,2,4),(0,1,3)]))) (RN (RL (0,[(0,1,4),(1,5,2)])) (RL (1,[(0,1,4),(2,1,4),(3,6,3)])))) (RN (RN (RL (12,[])) (RL (0,[(2,1,3),(2,5,4)]))) (RL (1,[(1,2,3),(1,0,1),(0,6,3)])))) (RN (RN (RN (RL (0,[(1,0,2),(1,1,2),(0,6,4)])) (RL (0,[(0,1,4),(1,1,4)]))) (RN (RL (28,[])) (RL (1,[(1,0,1),(2,5,3)])))) (RN (RN (RL (1,[(0,1,4)])) (RL (1,[(1,0,3)]))) (RL (0,[(1,3,4),(0,5,1)]))))) (RN (RN (RN (RN (RL (14,[(1,1,2)])) (RL (7,[(1,0,2)]))) (RN (RL (25,[])) (RL (0,[(1,1,3),(2,5,4)])))) (RN (RN (RL (7,[(1,0,1)])) (RL (1,[(1,3,4),(2,5,1)]))) (RL (0,[(1,2,3)])))) (RN (RN (RN (RL (0,[(2,1,3),(1,0,2),(1,1,2)])) (RL (1,[(1,1,3),(2,5,4)]))) (RN (RL (6,[(3,1,3),(1,1,2),(0,6,3)])) (RL (0,[(3,2,3),(3,5,1)])))) (RN (RN (RL (12,[(3,0,4)])) (RL (0,[(0,1,3),(3,5,2)]))) (RL (1,[(0,1,4),(3,2,4),(1,6,3)])))))) (RN (RN (RN (RN (RN (RL (1,[(3,0,3),(1,2,3)])) (RL (1,[(3,2,4),(1,0,3)]))) (RN (RL (1,[(1,2,3),(1,1,3)])) (RL (14,[(2,1,2)])))) (RN (RN (RL (1,[(0,1,3)])) (RL (1,[(1,3,4),(0,5,1)]))) (RL (0,[(1,1,2),(0,5,4)])))) (RN (RN (RN (RL (0,[(2,3,4),(1,0,2)])) (RL (1,[(0,1,3),(0,1,4),(1,6,0)]))) (RN (RL (0,[(0,2,4)])) (RL (1,[(1,0,4),(0,5,3)])))) (RN (RN (RL (12,[(0,0,4)])) (RL (36,[]))) (RL (13,[(0,3,4)]))))) (RN (RN (RN (RN (RL (0,[(0,1,3),(1,0,2)])) (RL (7,[(1,1,2)]))) (RN (RL (1,[(3,1,3),(1,2,3),(0,1,4)])) (RL (0,[(3,1,3)])))) (RN (RN (RL (0,[(1,0,2),(1,3,4),(2,6,2)])) (RL (6,[(2,1,4)]))) (RL (20,[(3,1,3)])))) (RN (RN (RN (RL (1,[(3,2,4),(0,1,4)])) (RL (0,[(3,1,4),(0,1,3),(1,5,6),(1,6,2)]))) (RL (1,[(1,0,4),(1,2,3),(0,6,4)]))) (RN (RN (RL (13,[(0,2,3),(1,5,0)])) (RL (0,[(2,1,3),(0,1,3),(1,6,0)]))) (RL (7,[(3,3,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (5,[])) (RL (14,[(3,0,3)]))) (RN (RL (13,[(0,2,3)])) (RL (0,[(0,1,3),(1,5,2),(1,0,6)])))) (RN (RN (RL (6,[(0,1,3),(0,3,4)])) (RL (6,[(0,1,4)]))) (RL (6,[(3,1,3),(1,1,2)])))) (RN (RN (RN (RL (1,[(2,1,2)])) (RL (1,[(0,1,3),(0,1,4),(2,6,2)]))) (RN (RL (0,[(3,3,4)])) (RL (1,[(1,0,1),(0,5,4)])))) (RN (RN (RL (0,[(3,2,4),(2,1,3),(1,0,2)])) (RL (0,[(0,1,3),(1,2,4)]))) (RL (1,[(2,1,2),(1,0,3)]))))) (RN (RN (RN (RN (RL (13,[(2,1,3),(1,0,1)])) (RL (1,[(0,1,3),(0,1,4)]))) (RN (RL (1,[(3,1,3),(1,2,3)])) (RL (0,[(2,1,3),(1,5,2)])))) (RN (RN (RL (0,[(1,0,2),(1,3,4),(0,6,1)])) (RL (35,[]))) (RL (30,[])))) (RN (RN (RN (RL (6,[(3,2,4)])) (RL (1,[(3,1,3),(3,5,4)]))) (RL (1,[(2,1,4),(1,2,3),(0,6,4)]))) (RN (RN (RL (12,[(1,3,4),(0,5,1)])) (RL (0,[(0,1,3),(1,5,2)]))) (RL (20,[(0,1,3),(1,5,4)])))))) (RN (RN (RN (RN (RN (RL (10,[(1,0,1)])) (RL (13,[(1,1,3),(0,5,2)]))) (RN (RL (0,[(2,1,4),(0,1,4)])) (RL (1,[(0,1,4),(1,0,4)])))) (RN (RN (RL (6,[(3,1,3)])) (RL (1,[(1,3,4),(0,5,1),(1,6,0)]))) (RL (1,[(3,0,1),(1,2,3)])))) (RN (RN (RN (RL (0,[(2,1,3),(1,0,2)])) (RL (1,[(2,1,4),(0,1,3)]))) (RN (RL (13,[(2,3,4)])) (RL (1,[(3,0,4),(1,5,3)])))) (RN (RN (RL (0,[(0,1,3),(1,0,2),(1,5,6)])) (RL (1,[(1,0,3),(0,5,1)]))) (RL (1,[(2,1,2),(1,0,4)]))))) (RN (RN (RN (RN (RL (1,[(2,1,4),(1,2,3)])) (RL (0,[(3,2,4),(3,5,1)]))) (RN (RL (0,[(1,3,4)])) (RL (1,[(1,0,1)])))) (RN (RN (RL (1,[(3,3,4)])) (RL (0,[(2,3,4),(3,5,1)]))) (RL (1,[(2,1,3),(2,1,2)])))) (RN (RN (RN (RL (12,[(2,0,2)])) (RL (1,[(3,1,3),(0,1,4),(1,6,0)]))) (RL (0,[(1,1,3),(0,5,4)]))) (RN (RN (RL (0,[(3,1,4)])) (RL (0,[(2,1,3),(1,3,4),(0,6,1)]))) (RL (33,[]))))))))) (RN (RN (RN (RN (RN (RN (RN (RN (RL (1,[])) (RL (0,[(1,3,4),(3,5,1)]))) (RN (RL (14,[])) (RL (0,[(2,1,3),(0,1,3)])))) (RN (RN (RL (9,[(0,0,1)])) (RL (1,[(1,0,3),(3,5,1)]))) (RL (0,[(1,1,2)])))) (RN (RN (RN (RL (13,[(1,0,1),(1,1,3)])) (RL (1,[(0,1,3),(0,1,4),(3,5,0)]))) (RN (RL (0,[(2,3,4)])) (RL (1,[(1,0,1),(0,5,3),(1,2,6)])))) (RN (RN (RL (12,[(2,1,3)])) (RL (13,[(3,2,4)]))) (RL (1,[(2,1,2),(1,3,4)]))))) (RN (RN (RN (RN (RL (13,[(1,0,1)])) (RL (6,[(3,1,3),(3,2,4)]))) (RN (RL (0,[(0,3,4)])) (RL (1,[(1,1,4),(2,5,3)])))) (RN (RN (RL (0,[(3,3,4),(1,0,2)])) (RL (0,[(1,3,4),(0,5,1),(1,6,2)]))) (RL (1,[(1,2,3),(1,0,4)])))) (RN (RN (RN (RL (3,[(3,2,3)])) (RL (1,[(1,1,3),(0,5,4)]))) (RN (RL (6,[(1,1,2),(0,5,3)])) (RL (1,[(3,0,4),(3,5,1)])))) (RN (RN (RL (1,[(2,1,4),(1,5,2)])) (RL (0,[(3,2,4),(0,1,3)]))) (RL (1,[(0,1,4),(3,2,4),(1,6,3),(0,7,1)])))))) (RN (RN (RN (RN (RN (RL (7,[(1,2,3),(1,0,1)])) (RL (1,[(2,1,3),(3,2,4)]))) (RN (RL (0,[(3,1,4),(0,1,3)])) (RL (6,[(0,3,4),(3,5,0)])))) (RN (RN (RL (6,[(0,1,3),(0,3,4),(1,6,0)])) (RL (1,[(0,1,4),(1,3,4)]))) (RL (1,[(1,2,3),(1,0,1),(0,5,6)])))) (RN (RN (RN (RL (12,[(3,2,4)])) (RL (0,[(0,1,4),(0,1,3),(1,6,4)]))) (RN (RL (13,[(1,1,2)])) (RL (1,[(1,0,4)])))) (RN (RN (RL (0,[(3,1,4),(0,1,3),(1,0,2)])) (RL (0,[(0,1,3),(1,2,4),(2,6,1)]))) (RL (1,[(2,1,2),(0,1,4)]))))) (RN (RN (RN (RN (RL (1,[(1,2,3),(0,5,4)])) (RL (0,[(0,1,4),(3,5,2)]))) (RN (RL (15,[(3,0,3)])) (RL (1,[(3,1,4)])))) (RN (RN (RL (1,[(1,3,4),(2,5,0)])) (RL (1,[(2,3,4),(1,5,0)]))) (RL (3,[(1,0,1)])))) (RN (RN (RN (RL (13,[(0,3,4),(1,0,1)])) (RL (1,[(3,1,3),(0,1,4),(1,5,6),(1,6,0)]))) (RL (6,[(1,1,2),(0,5,4)]))) (RN (RN (RL (0,[(0,1,4),(1,5,0)])) (RL (6,[(0,3,4),(1,5,0)]))) (RL (0,[(2,1,3),(0,3,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (4,[])) (RL (20,[]))) (RN (RL (7,[(1,2,3)])) (RL (0,[(2,1,3),(0,1,3),(1,6,2)])))) (RN (RN (RL (6,[(0,1,3),(0,3,4),(2,6,2)])) (RL (1,[(0,3,4),(1,5,0)]))) (RL (0,[(1,1,2),(2,5,4)])))) (RN (RN (RN (RL (17,[])) (RL (1,[(0,1,3),(0,1,4),(2,6,2),(1,7,3)]))) (RN (RL (1,[(2,3,4),(1,2,3)])) (RL (0,[(1,1,2),(1,2,3)])))) (RN (RN (RL (1,[(2,1,4)])) (RL (1,[(0,1,4),(1,0,3)]))) (RL (1,[(2,1,2),(2,3,4)]))))) (RN (RN (RN (RN (RL (1,[(0,1,4),(1,2,3),(0,6,1)])) (RL (6,[(0,3,4),(0,1,3),(1,6,0)]))) (RN (RL (0,[(1,1,4),(2,5,3)])) (RL (1,[(2,1,4),(1,5,0)])))) (RN (RN (RL (6,[(0,3,4)])) (RL (0,[(1,3,4),(2,5,2)]))) (RL (1,[(2,1,2),(3,5,4)])))) (RN (RN (RN (RL (1,[(3,2,4),(3,5,1)])) (RL (0,[(3,1,4),(3,5,3)]))) (RL (1,[(1,2,3),(0,5,4),(3,6,1)]))) (RN (RN (RL (1,[(2,0,3),(0,1,3),(1,6,0)])) (RL (13,[(0,3,4),(1,5,1)]))) (RL (1,[(3,2,4),(3,5,1),(1,6,3)])))))) (RN (RN (RN (RN (RN (RL (9,[(1,1,2)])) (RL (6,[(3,2,4),(0,3,4)]))) (RN (RL (1,[(1,1,3),(1,2,3),(0,6,1)])) (RL (0,[(0,1,3),(1,5,0),(2,6,2)])))) (RN (RN (RL (6,[])) (RL (6,[(1,1,4),(0,5,3)]))) (RL (0,[(1,1,2),(2,5,3)])))) (RN (RN (RN (RL (1,[(3,2,4),(1,5,3)])) (RL (0,[(0,1,4),(0,1,3),(1,6,2)]))) (RN (RL (0,[(2,2,4),(0,1,4),(0,1,3)])) (RL (1,[(3,0,4)])))) (RN (RN (RL (0,[(0,1,3),(1,0,2),(1,5,2)])) (RL (0,[(1,2,4),(1,1,2)]))) (RL (31,[]))))) (RN (RN (RN (RN (RL (13,[(2,3,4),(1,0,1)])) (RL (1,[(3,0,3),(0,5,1)]))) (RN (RL (1,[(1,2,3),(1,3,4)])) (RL (1,[(3,1,4),(3,5,3)])))) (RN (RN (RL (0,[(1,0,2),(2,3,4),(1,6,2)])) (RL (1,[(3,3,4),(3,5,1)]))) (RL (7,[])))) (RN (RN (RN (RL (13,[(1,0,1),(1,1,3),(0,6,2)])) (RL (3,[(2,0,3)]))) (RL (0,[(1,1,3)]))) (RN (RN (RL (8,[])) (RL (1,[(0,1,4),(1,5,3)]))) (RL (1,[(0,1,4),(1,0,3),(3,2,4),(3,7,1)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (2,[])) (RL (13,[(1,2,3)]))) (RN (RL (13,[(0,2,3),(1,5,1)])) (RL (0,[(2,1,3),(0,1,3),(1,6,2),(1,0,7)])))) (RN (RN (RL (9,[])) (RL (1,[(0,3,4),(3,5,1)]))) (RL (6,[(0,1,3),(1,1,2)])))) (RN (RN (RN (RL (1,[(1,2,3)])) (RL (0,[(0,1,4),(0,1,3),(1,6,0)]))) (RN (RL (13,[(1,2,4),(2,5,3)])) (RL (6,[(3,1,3),(2,5,2)])))) (RN (RN (RL (0,[(3,2,4),(0,1,3),(1,0,2)])) (RL (1,[(3,0,3),(1,0,3)]))) (RL (13,[(1,2,4),(0,5,3)]))))) (RN (RN (RN (RN (RL (15,[(1,1,2)])) (RL (6,[(0,1,3),(1,5,0)]))) (RN (RL (13,[(1,2,3),(2,5,4)])) (RL (1,[(2,1,4),(1,5,3)])))) (RN (RN (RL (1,[(0,3,4)])) (RL (6,[(1,1,4)]))) (RL (13,[(1,1,4)])))) (RN (RN (RN (RL (6,[(0,3,4),(2,5,2)])) (RL (1,[(3,1,3)]))) (RL (13,[(2,1,3)]))) (RN (RN (RL (12,[(1,3,4)])) (RL (13,[(0,3,4),(1,5,0)]))) (RL (0,[(1,3,4),(0,1,3)])))))) (RN (RN (RN (RN (RN (RL (0,[(3,2,4),(1,0,2)])) (RL (1,[(3,2,4),(0,1,4),(1,0,3)]))) (RN (RL (0,[(1,1,4)])) (RL (0,[(0,1,3),(2,2,4),(1,6,1)])))) (RN (RN (RL (0,[(2,1,4),(1,0,2)])) (RL (0,[(1,3,4),(0,5,1),(1,0,6)]))) (RL (13,[(1,1,3),(2,5,4)])))) (RN (RN (RN (RL (6,[(3,2,4),(1,5,1)])) (RL (0,[(3,1,4),(0,1,3),(1,6,2)]))) (RN (RL (0,[(3,2,4)])) (RL (0,[(1,2,3),(0,5,4)])))) (RN (RN (RL (0,[(2,1,3),(0,1,3),(1,0,2)])) (RL (1,[(2,1,4),(1,0,3)]))) (RL (1,[(2,1,4),(2,1,2)]))))) (RN (RN (RN (RN (RL (2,[(0,1,2)])) (RL (34,[(0,1,2)]))) (RN (RL (14,[(0,0,3)])) (RL (1,[(3,1,4),(1,5,3)])))) (RN (RN (RL (1,[(1,3,4)])) (RL (0,[(3,3,4),(1,5,2)]))) (RL (30,[(1,1,2)])))) (RN (RN (RN (RL (20,[(1,0,2)])) (RL (0,[(0,1,3),(1,3,4),(0,6,1)]))) (RL (0,[(2,1,3)]))) (RN (RN (RL (11,[])) (RL (15,[(2,1,2)]))) (RL (0,[(2,1,3),(2,3,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (6,[(1,1,2)])) (RL (1,[(3,2,4),(3,1,3)]))) (RN (RL (8,[(0,2,3)])) (RL (1,[(0,1,4),(1,5,0),(1,3,6)])))) (RN (RN (RL (8,[(0,2,3),(1,0,1)])) (RL (0,[(0,3,4),(1,3,4),(3,5,6)]))) (RL (13,[(1,1,3),(2,5,2)])))) (RN (RN (RN (RL (13,[(3,1,2),(1,0,1)])) (RL (1,[(0,1,4),(1,3,4),(0,6,1)]))) (RN (RL (1,[(1,2,3),(1,0,3)])) (RL (1,[(1,0,1),(2,5,4)])))) (RN (RN (RL (9,[(2,0,3)])) (RL (1,[(0,1,4),(1,0,3),(2,5,2)]))) (RL (13,[(3,1,2)]))))) (RN (RN (RN (RN (RL (12,[(1,1,2),(0,5,4)])) (RL (1,[(0,1,3),(1,5,2)]))) (RN (RL (0,[(3,1,4),(1,5,3)])) (RL (6,[(2,3,4)])))) (RN (RN (RL (22,[])) (RL (1,[(2,3,4),(3,5,1)]))) (RL (1,[(2,1,2),(0,1,3)])))) (RN (RN (RN (RL (1,[(3,2,4)])) (RL (1,[(3,1,3),(0,1,4)]))) (RL (13,[(1,3,4)]))) (RN (RN (RL (1,[(2,0,3)])) (RL (1,[(2,1,4),(3,0,3)]))) (RL (0,[(0,1,3),(2,3,4),(3,6,1)])))))) (RN (RN (RN (RN (RN (RL (11,[(1,0,1)])) (RL (1,[(3,2,4),(1,0,1),(0,6,3)]))) (RN (RL (13,[(2,2,3)])) (RL (1,[(1,1,4)])))) (RN (RN (RL (1,[(2,1,3)])) (RL (20,[(1,2,3)]))) (RL (13,[(3,1,3)])))) (RN (RN (RN (RL (19,[])) (RL (1,[(1,1,3)]))) (RN (RL (1,[(2,1,4),(1,2,3),(0,6,1)])) (RL (1,[(3,0,4),(3,5,3)])))) (RN (RN (RL (3,[(1,0,3)])) (RL (0,[(1,2,4),(0,5,1)]))) (RL (1,[(3,2,4),(1,5,3),(0,6,1)]))))) (RN (RN (RN (RN (RL (0,[(1,0,2),(1,1,2)])) (RL (0,[(3,2,4),(0,5,1)]))) (RN (RL (27,[])) (RL (1,[(1,0,1),(0,5,3)])))) (RN (RN (RL (1,[(3,0,3),(1,5,2)])) (RL (6,[(3,1,4)]))) (RL (13,[(3,2,3)])))) (RN (RN (RN (RL (0,[(0,1,4),(1,0,2)])) (RL (6,[(2,1,3),(0,3,4)]))) (RL (1,[(2,1,4),(1,2,3),(3,5,6)]))) (RN (RN (RL (0,[(2,1,4)])) (RL (1,[(0,1,4),(3,5,3)]))) (RL (6,[(3,2,4),(3,5,3)]))))))))))
def stop_t : Tabs := (435,221,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RN (RN (RL (24,26)) (RL (5,31))) (RN (RL (1,37)) (RL (9,52)))) (RN (RN (RL (12,36)) (RL (56,26))) (RL (5,52)))) (RN (RN (RN (RL (19,27)) (RL (17,18))) (RN (RL (48,16)) (RL (35,38)))) (RN (RN (RL (13,28)) (RL (35,26))) (RL (21,36))))) (RN (RN (RN (RN (RL (5,37)) (RL (21,28))) (RN (RL (11,26)) (RL (24,20)))) (RN (RN (RL (34,38)) (RL (15,27))) (RL (32,16)))) (RN (RN (RN (RL (1,2)) (RL (32,27))) (RN (RL (40,26)) (RL (48,0)))) (RN (RN (RL (24,0)) (RL (56,27))) (RL (12,26)))))) (RN (RN (RN (RN (RN (RL (1,0)) (RL (14,0))) (RN (RL (14,26)) (RL (13,38)))) (RN (RN (RL (5,29)) (RL (9,36))) (RL (1,38)))) (RN (RN (RN (RL (5,36)) (RL (24,52))) (RN (RL (7,37)) (RL (45,39)))) (RN (RN (RL (40,58)) (RL (43,27))) (RL (44,29))))) (RN (RN (RN (RN (RL (56,58)) (RL (12,37))) (RN (RL (7,36)) (RL (32,28)))) (RN (RN (RL (1,27)) (RL (21,31))) (RL (9,0)))) (RN (RN (RN (RL (25,29)) (RL (35,58))) (RN (RL (5,0)) (RL (51,37)))) (RN (RN (RL (17,27)) (RL (5,20))) (RL (17,29))))))) (RN (RN (RN (RN (RN (RN (RL (5,4)) (RL (7,31))) (RN (RL (5,38)) (RL (11,31)))) (RN (RN (RL (33,37)) (RL (3,37))) (RL (32,26)))) (RN (RN (RN (RL (21,53)) (RL (19,59))) (RN (RL (7,38)) (RL (41,37)))) (RN (RN (RL (48,52)) (RL (40,27))) (RL (34,0))))) (RN (RN (RN (RN (RL (24,28)) (RL (43,59))) (RN (RL (14,30)) (RL (24,30)))) (RN (RN (RL (44,28)) (RL (19,29))) (RL (46,36)))) (RN (RN (RN (RL (34,36)) (RL (32,52))) (RN (RL (25,60)) (RL (49,53)))) (RN (RN (RL (42,26)) (RL (1,52))) (RL (14,8)))))) (RN (RN (RN (RN (RN (RL (32,36)) (RL (15,38))) (RN (RL (32,4)) (RL (23,53)))) (RN (RN (RL (1,8)) (RL (11,36))) (RL (5,39)))) (RN (RN (RN (RL (24,16)) (RL (25,52))) (RN (RL (32,8)) (RL (46,39)))) (RN (RN (RL (3,0)) (RL (46,38))) (RL (3,38))))) (RN (RN (RN (RN (RL (40,8)) (RL (14,38))) (RN (RL (25,28)) (RL (34,52)))) (RN (RN (RL (50,58)) (RL (33,36))) (RL (14,28)))) (RN (RN (RN (RL (7,39)) (RL (48,27))) (RL (50,26))) (RN (RN (RL (12,6)) (RL (7,28))) (RL (34,27)))))))) (RN (RN (RN (RN (RN (RN (RN (RL (12,28)) (RL (5,53))) (RN (RL (3,26)) (RL (11,29)))) (RN (RN (RL (3,27)) (RL (1,39))) (RL (19,26)))) (RN (RN (RN (RL (17,16)) (RL (17,52))) (RN (RL (3,36)) (RL (35,53)))) (RN (RN (RL (14,6)) (RL (40,0))) (RL (21,37))))) (RN (RN (RN (RN (RL (25,27)) (RL (43,58))) (RN (RL (13,29)) (RL (24,29)))) (RN (RN (RL (45,37)) (RL (17,28))) (RL (34,2)))) (RN (RN (RN (RL (12,30)) (RL (32,37))) (RN (RL (21,20)) (RL (49,37)))) (RN (RN (RL (34,26)) (RL (1,18))) (RL (13,37)))))) (RN (RN (RN (RN (RN (RL (32,0)) (RL (14,2))) (RN (RL (35,37)) (RL (23,39)))) (RN (RN (RL (14,4)) (RL (9,58))) (RL (5,28)))) (RN (RN (RN (RL (12,10)) (RL (24,60))) (RN (RL (9,29)) (RL (46,37)))) (RN (RN (RL (50,52)) (RL (44,39))) (RL (48,58))))) (RN (RN (RN (RN (RL (9,8)) (RL (12,38))) (RN (RL (24,58)) (RL (32,38)))) (RN (RN (RL (44,60)) (RL (25,36))) (RL (11,58)))) (RN (RN (RN (RL (3,2)) (RL (40,10))) (RL (12,20))) (RN (RN (RL (1,16)) (RL (5,30))) (RL (17,53))))))) (RN (RN (RN (RN (RN (RN (RL (12,4)) (RL (12,60))) (RN (RL (11,10)) (RL (12,16)))) (RN (RN (RL (12,0)) (RL (3,58))) (RL (56,28)))) (RN (RN (RN (RL (42,58)) (RL (21,27))) (RN (RL (23,27)) (RL (42,8)))) (RN (RN (RL (1,36)) (RL (42,27))) (RL (43,26))))) (RN (RN (RN (RN (RL (11,27)) (RL (50,54))) (RN (RL (12,2)) (RL (32,10)))) (RN (RN (RL (34,58)) (RL (19,53))) (RL (48,36)))) (RN (RN (RN (RL (9,27)) (RL (35,27))) (RN (RL (32,2)) (RL (50,38)))) (RN (RN (RL (14,10)) (RL (1,53))) (RL (17,0)))))) (RN (RN (RN (RN (RN (RL (12,8)) (RL (19,18))) (RN (RL (44,37)) (RL (23,55)))) (RN (RN (RL (13,36)) (RL (13,60))) (RL (24,27)))) (RN (RN (RN (RL (24,8)) (RL (25,58))) (RN (RL (32,58)) (RL (47,37)))) (RN (RN (RL (56,60)) (RL (51,53))) (RL (7,27))))) (RN (RN (RN (RN (RL (44,36)) (RL (15,36))) (RN (RL (42,10)) (RL (34,54)))) (RN (RN (RL (1,4)) (RL (34,4))) (RL (14,36)))) (RN (RN (RN (RL (21,29)) (RL (50,36))) (RL (50,27))) (RN (RN (RL (21,52)) (RL (9,38))) (RL (40,36))))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def stop_D2 : BTree StP := BL []
theorem stop_I2 : LevelNT true stop_T 2 stop_D2 := levelEmpty
noncomputable def stop_G3x0 : List StP := [([w29,w49,w54,w75],[5,36,66,2,25,55,11,76,133]),([0x0f0f0f0f0faa0aaa,w49,w77,w91],[5,36,2,25,55,170,62,76,133,111,26,66])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G3x0_ok : K true stop_T stop_t 2 stop_D2 stop_G3x0 = true := rfl
noncomputable def stop_D3 : BTree StP := (BL stop_G3x0)
theorem stop_I3 : LevelNT true stop_T 3 stop_D3 := (LL stop_B stop_W stop_I2 stop_G3x0_ok)
noncomputable def stop_G4x0 : List StP := [([w59,w66,w75,w100,w104],[22,12,5,57,68,167,40,121,48,52,4,231]),([w59,w61,w75,w96,w100],[1,45,11,2,21,5,4,52,48,40,104,153,6]),([w59,w63,w79,w91,w100],[1,21,61,28,2,40,5,48,93,109]),([w54,w62,w75,w96,w100],[45,2,21,5,4,1,36,40,79,52,48,174,6]),([w33,w59,w75,w79,w100],[52,11,21,5,2,28,4,40,3,45,39]),([w49,0xf000f000ffaafaaa,w59,w75,w96],[5,1,11,102,44,6,55,27,92,93,21,71])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G4x0_ok : K true stop_T stop_t 3 stop_D3 stop_G4x0 = true := rfl
noncomputable def stop_G4x1 : List StP := [([w1,w43,w59,w75,w100],[4,37,5,28,3,1,8,39,26]),([w19,w49,w59,w91,w106],[5,2,21,1,11,23,25,48,62,27,26,67,69]),([w49,w54,w57,w75,w108],[36,52,43,66,5,16,76,133,82,101,25,55,57,0]),([w49,w59,w88,w105,w108],[36,4,11,102,5,76,133,38,63,191,190,25,55,66,3,6]),([w49,w58,w77,w91,w109],[2,52,33,5,82,101,142,112,111,26,25,55,170,187,66,23,124,0]),([w29,w49,w59,w75,w79],[5,8,73,2,4,25,55,48,39,22,123,63,38,66,0]),([w29,w49,w59,w79,w91],[5,2,8,4,98,73,25,55,48,22,123])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G4x1_ok : K true stop_T stop_t 3 stop_D3 stop_G4x1 = true := rfl
noncomputable def stop_D4 : BTree StP := (BN (BL stop_G4x0) (BL stop_G4x1))
theorem stop_I4 : LevelNT true stop_T 4 stop_D4 := (LN (LL stop_B stop_W stop_I3 stop_G4x0_ok) (LL stop_B stop_W stop_I3 stop_G4x1_ok))
noncomputable def stop_G5x0 : List StP := [([w59,w66,w79,w91,w100,w104],[7,12,5,68,22,24,21,23,121,40,1,231,0]),([w59,w66,w91,w100,w107],[165,12,5,1,40,23,21,2,22,68,151,3,24,18,4,231,244]),([w59,w61,w79,w91,w96,w100],[11,7,28,1,61,2,21,5,4,152,104,159,109,113,6,0]),([w27,w40,w66,w91,w96],[5,22,36,2,65,35,80,12,125,68,126,23,18,24,1,400]),([w40,w59,w68,w75,w79,w96],[5,6,2,4,9,3,28,1,14,11,128,8,24,37,89,33,469]),([w30,w49,w59,w65,w75],[31,79,41,34,30,6,1,44,102,3,13,10,378,499,357])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x0_ok : K true stop_T stop_t 4 stop_D4 stop_G5x0 = true := rfl
noncomputable def stop_G5x1 : List StP := [([w59,w64,w75,w79,w96,w100],[28,4,2,21,5,108,11,1,8,185,62,45,179,40,39,6,0]),([w4,w49,w59,w75,w79,w100],[21,52,5,11,2,4,110,67,77,40,3,82,101,63,38,25,55,164,39]),([w40,w59,w61,w75,w96],[11,5,4,2,6,9,10,29,45,3,7,16,88,378,463,0]),([w40,w54,w62,w75,w96],[1,5,2,6,9,4,45,10,29,3,16,7,88,36,378,515,486,0]),([w40,w54,w59,w62,w75,w96],[5,2,6,45,9,3,4,72,11,33,7,99,486]),([w15,w40,w59,w62,w75,w96],[5,9,6,3,2,45,37,36,99,519,537]),([w40,w59,w61,w62,w75,w96],[5,2,6,45,9,3,4,72,11,7,1,33,99,519]),([w27,w40,0xfcfc0000fcff0000,w79,w91,w96],[5,8,54,15,126,36,125,18,14,28])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x1_ok : K true stop_T stop_t 4 stop_D4 stop_G5x1 = true := rfl
noncomputable def stop_G5x2 : List StP := [([w21,w59,w79,w91,w96,w100],[8,24,7,1,61,21,14,5,4,28,152,108,159,113,62,6,240]),([w58,w74,w79,w91,w100],[40,5,23,12,1,82,22,24,30,10,14,52,121,237,231,254]),([w59,w72,w79,w91,w100],[1,21,22,23,40,12,5,54,2,68,3,24,18,231,256]),([w59,w62,w75,w79,w96,w100],[28,4,2,21,3,5,11,1,8,91,185,45,179,40,39,6,0]),([w58,w73,w79,w91,w100],[40,5,23,12,1,82,22,24,30,10,14,52,121,237,231,256]),([w49,w58,w79,w91,w103],[33,5,1,2,52,143,12,30,23,119,10,14,8,24,237,338,339]),([w40,w59,w66,w75,w96,w104],[5,2,7,57,68,80,22,48,73,33,16,4,59,9,355,395,0]),([w40,w49,w59,w76,w79,w105],[5,2,1,11,43,4,3,7,16,25,39,49,27,89,38,26,69,9])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x2_ok : K true stop_T stop_t 4 stop_D4 stop_G5x2 = true := rfl
noncomputable def stop_G5x3 : List StP := [([w26,w40,w49,w54,w75,w96],[5,1,44,65,2,7,36,154,27,11,6,25,72,49,76,163,33,522])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x3_ok : K true stop_T stop_t 4 stop_D4 stop_G5x3 = true := rfl
noncomputable def stop_G5x4 : List StP := [([w59,w66,w75,w96,w100],[1,16,7,12,22,2,21,5,20,3,68,57,6,241,242,236,243,0]),([w59,w69,w79,w91,w100,w107],[8,5,54,21,40,64,96,14,1,28,145,24,4,62,237]),([w59,w64,w79,w91,w100,w107],[28,3,14,11,1,40,2,21,8,151,159,153,4,97,237,0]),([w6,w49,w59,w75,w79,w100],[21,52,5,2,4,110,3,67,77,8,40,82,101,63,38,25,55,196,164,39]),([w27,w40,w69,w79,w91,w96],[5,8,54,15,172,36,171,14,1,145,62,124,28]),([w40,w59,w63,w79,w91,w96],[5,1,2,6,11,61,16,28,48,104,8,71,78,105,0]),([w31,w40,w43,w59,w75,w96],[5,28,6,37,9,3,1,4,11,39,26,8,36,87,89]),([w40,w49,w54,w57,w75,w105],[5,36,1,7,58,6,43,16,25,72,175,177,76,27,115,65,34,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x4_ok : K true stop_T stop_t 4 stop_D4 stop_G5x4 = true := rfl
noncomputable def stop_G5x5 : List StP := [([w49,w54,w59,w75,w96,w108],[1,4,7,49,21,5,66,16,63,27,77,55,36,93,58,2,6,295]),([w19,w49,w59,w77,w91,w96],[2,21,1,11,5,4,23,25,48,98,62,6,27,38,26,77,69,52,113,0]),([w1,w49,w59,w75,w79,w108],[21,52,4,5,49,73,3,67,77,8,40,82,101,63,38,25,55,150,66,2,39]),([w3,w49,w54,w59,w75,w96],[66,1,5,6,49,4,7,44,55,48,21,63,27,92,36,33,295,0]),([w3,w49,w59,w75,w79,w102],[5,1,73,132,4,3,71,6,55,39,176,38,92,56,8,66,178]),([w33,w40,w59,w75,w79,w96],[5,1,11,6,7,28,16,3,2,4,9,39,45,89,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x5_ok : K true stop_T stop_t 4 stop_D4 stop_G5x5 = true := rfl
noncomputable def stop_G5x6 : List StP := [([w49,w59,w75,w77,w96,w100],[1,11,7,2,4,16,21,5,27,26,38,77,25,34,117,49,6]),([w49,w54,w75,w89,w96,w100],[1,4,2,7,120,21,5,63,206,77,25,36,40,79,34,174,93,6,292]),([0x00000000ffaafaaa,w49,w59,w77,w91,w96],[98,16,1,11,2,5,6,55,93,124,21,27,26,92,69,71,105]),([w40,w49,w58,w77,w91,w106],[5,2,1,11,33,6,25,79,141,62,27,112,26,115,149,69,65,58,17,217,0]),([w26,w40,w49,w77,w91,w106],[5,1,2,11,33,65,202,27,149,69,6,25,141,62,112,26,162,58,36,188,558]),([w49,w59,0xfafafafafaaaaaaa,w75,w79,w105],[8,5,1,4,79,21,43,59,22,25,38,67,175,39,6,58,12,40])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x6_ok : K true stop_T stop_t 4 stop_D4 stop_G5x6 = true := rfl
noncomputable def stop_G5x7 : List StP := [([w32,w54,w59,w75,w96,w100],[4,7,1,26,21,5,45,16,2,152,104,36,93,153,6,291,0]),([w1,w40,w43,w59,w75,w96],[5,1,28,4,26,3,6,8,9,39,87,7,65,89,0]),([w49,w57,w59,w75,w79,w108],[8,4,21,43,73,5,77,67,22,123,63,38,25,55,52,40,48,66,24,39,0]),([w49,w57,w59,w79,w91,w108],[4,43,98,73,5,21,8,77,67,22,123,25,55,52,40,48,124,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x7_ok : K true stop_T stop_t 4 stop_D4 stop_G5x7 = true := rfl
noncomputable def stop_G5x8 : List StP := [([w49,w59,w77,w91,w100,w106],[1,11,2,5,40,21,27,144,26,25,67,151,69,48,127,4,62,97,6,237,0]),([w49,w59,w77,w91,w100,w107],[165,2,5,40,21,167,192,197,144,111,26,25,55,77,67,8,193,93,12,4,62,97,109,237,289]),([w49,w59,w79,w91,w93,w100],[1,11,40,2,21,5,96,54,26,67,25,69,48,4,109,97,62,81,256]),([w40,w59,w69,w77,w96],[46,16,7,17,6,9,35,74,378,228]),([w49,w59,w77,w91,w106,w109],[1,11,2,33,21,5,27,112,26,67,55,149,69,93,58,98,97,124,6,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x8_ok : K true stop_T stop_t 4 stop_D4 stop_G5x8 = true := rfl
noncomputable def stop_G5x9 : List StP := [([w43,w59,w91,w100,w107],[11,28,5,1,40,23,21,26,8,14,3,29,18,4,274,272,244]),([w36,w58,w79,w91,w100],[40,5,52,23,1,146,18,8,10,28,14,2,26,237,274,283]),([w49,w59,w75,w76,w79,w100],[52,5,11,21,4,2,82,101,111,26,67,77,63,38,25,55,12,37,49,40,3,39]),([w1,w32,w59,w75,w79,w100],[5,21,91,52,1,26,28,4,3,8,40,2,104,45,39,0]),([w40,w43,w59,w68,w75,w96],[5,26,6,57,9,14,3,4,102,128,8,1,33,11,89]),([w40,w49,w59,w88,w105],[5,1,36,4,156,6,131,29,3,375,536,535,0]),([0x33f000f033f000f0,w40,w59,w75,w96],[5,4,36,45,6,10,9,29,88,3,37,271,484]),([w0,w49,w59,w75,w79,w108],[4,5,52,21,43,73,3,67,77,8,49,40,82,101,63,38,25,55,11,66,24,39])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x9_ok : K true stop_T stop_t 4 stop_D4 stop_G5x9 = true := rfl
noncomputable def stop_G5x10 : List StP := [([w43,w59,w75,w96,w100],[53,8,14,26,1,16,7,11,21,3,6,269,240,270,0]),([w1,w36,w59,w75,w79,w100],[5,1,21,52,91,26,4,28,3,97,8,40,2,62,45,39,0]),([w37,w40,w59,w75,w96],[5,4,36,45,6,10,9,29,88,3,37,271,484]),([w49,w54,w59,w75,w105,w108],[1,4,7,16,43,58,21,5,63,27,67,55,93,294,0]),([w15,w49,w59,w75,w105,w108],[1,36,11,4,21,3,38,7,40,5,76,43,99,67,55,66,6,539,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x10_ok : K true stop_T stop_t 4 stop_D4 stop_G5x10 = true := rfl
noncomputable def stop_G5x11 : List StP := [([w1,w43,w59,w79,w91,w100],[28,5,21,52,1,32,23,26,3,8,4,2,14,266,0]),([w49,w54,w59,w75,w100,w105],[1,5,4,7,117,21,127,16,63,27,25,67,294,293]),([w40,w43,w59,w75,w96,w102],[5,26,1,4,28,3,9,39,33,71,7,8,53,6,475]),([w26,w40,w49,w54,w75,w105],[5,1,58,36,43,65,7,154,27,11,6,25,72,177,76,162,33,2,522]),([w9,w49,w59,w79,w105,w108],[1,11,43,58,8,21,5,14,89,4,22,67,55,205,66,6,599,609]),([0xafafafafafaaaaaa,w49,w59,w75,w79,w105],[5,8,4,9,59,43,154,25,55,39,6,22,123,63,38,85,103,58,73,33])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x11_ok : K true stop_T stop_t 4 stop_D4 stop_G5x11 = true := rfl
noncomputable def stop_D5 : BTree StP := (BN (BN (BN (BN (BN (BL stop_G5x0) (BL stop_G5x1)) (BN (BL stop_G5x2) (BN (BL stop_G5x3) (BL stop_G5x4)))) (BL [])) (BL stop_G5x5)) (BN (BN (BL stop_G5x6) (BL stop_G5x7)) (BN (BL stop_G5x8) (BN (BL stop_G5x9) (BN (BL stop_G5x10) (BL stop_G5x11))))))
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I4 stop_G5x0_ok) (LL stop_B stop_W stop_I4 stop_G5x1_ok)) (LN (LL stop_B stop_W stop_I4 stop_G5x2_ok) (LN (LL stop_B stop_W stop_I4 stop_G5x3_ok) (LL stop_B stop_W stop_I4 stop_G5x4_ok)))) levelEmpty) (LL stop_B stop_W stop_I4 stop_G5x5_ok)) (LN (LN (LL stop_B stop_W stop_I4 stop_G5x6_ok) (LL stop_B stop_W stop_I4 stop_G5x7_ok)) (LN (LL stop_B stop_W stop_I4 stop_G5x8_ok) (LN (LL stop_B stop_W stop_I4 stop_G5x9_ok) (LN (LL stop_B stop_W stop_I4 stop_G5x10_ok) (LL stop_B stop_W stop_I4 stop_G5x11_ok))))))
noncomputable def stop_G6x0 : List StP := [([w59,w66,w79,w91,w96,w100],[3,7,13,20,22,24,23,1,21,51,68,18,64,6,227,241,245,246,0]),([w59,w74,w79,w91,w100,w107],[5,12,27,3,21,24,96,1,40,2,22,54,10,18,64,8,4,231,255,235,253,234,0]),([w49,w59,w79,w91,w100,w101],[40,3,21,7,13,2,12,1,41,135,30,83,23,6,228,286,287]),([w49,w59,w79,w91,w98,w100],[5,96,2,4,91,12,1,21,18,27,83,10,8,236,259,298]),([w1,w49,w59,w75,w79,w91,w100],[5,1,21,52,91,4,3,67,8,97,113,82,38,25,12,39,237,266,261,321,319,289,0]),([w40,w59,w66,w75,w79,w96],[5,35,20,6,13,80,68,2,9,73,24,57,226,366,243,346]),([w49,w59,w65,w75,w79,w96],[13,20,15,2,41,9,10,72,215,3,34,378,439,346]),([w49,w59,w79,w91,w101,w103],[2,3,33,13,17,7,12,41,30,18,21,100,6,227,310,228,0]),([w40,w49,w59,w75,w79,w101],[100,2,15,12,31,1,10,35,33,27,143,34,378,227]),([w40,w49,w59,w75,w78,w96],[2,13,56,34,4,42,6,9,10,35,27,58,378,249]),([w40,w59,w62,w75,w79,w96],[5,6,11,1,2,4,28,9,3,42,29,10,14,56,13,53,15,45,351,378,602,396,0]),([w4,w40,w49,w59,w75,w79,w96],[5,13,7,11,20,16,2,1,4,3,9,25,49,39,6,27,38,37,0]),([w40,w49,w57,w59,w75,w79,w105],[5,1,4,59,8,6,43,16,25,48,116,39,22,38,115,11,9,71,58,12,334,595,596,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x0_ok : K true stop_T stop_t 5 stop_D5 stop_G6x0 = true := rfl
noncomputable def stop_G6x1 : List StP := [([w6,w49,w59,w79,w91,w100],[16,5,21,110,13,4,52,2,14,1,11,82,228,259,304,311,312,0]),([w40,w59,w69,w79,w90,w91,w96],[5,6,19,1,24,4,3,8,32,145,62,148,7,28,17,33,362,368,351]),([w31,w40,w43,w59,w79,w91,w96],[5,28,6,23,32,9,3,1,26,15,11,14,8,203,61,24,114,470,472,473,0]),([w49,w59,w75,w79,w83,w96,w102],[1,4,5,49,7,9,73,13,3,27,38,55,56,71,8,66,2,138,39,33,6,378,514,0]),([w28,w40,w49,w59,w75,w79,w96],[5,1,9,2,4,20,105,8,11,25,48,49,39,22,38,85,33,345,370,456])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x1_ok : K true stop_T stop_t 5 stop_D5 stop_G6x1 = true := rfl
noncomputable def stop_G6x2 : List StP := [([w1,w49,w59,w75,w79,w100],[3,2,12,16,21,1,52,50,30,83,119,91,34,236,294,321,237,0]),([w1,w9,w49,w59,w79,w100],[37,3,12,2,1,83,119,10,34,4,57,237,286,324,325]),([w40,w54,w59,w74,w75,w96],[6,2,9,4,42,1,27,70,10,34,76,7,57,58,249,358,359]),([w10,w40,w59,w74,w79,w96],[5,20,3,207,34,19,15,1,4,2,24,12,22,210,10,57,8,226,369,350,371]),([w15,w40,w59,w74,w75,w96],[5,6,9,2,3,34,57,27,37,36,58,375,226,376,374,359]),([w18,w40,w59,w74,w91,w96],[3,44,18,4,54,6,19,1,23,76,57,34,184,10,2,17,36,226,385,386,350]),([w40,w59,w66,w79,w91,w96,w104],[5,2,7,23,68,80,24,22,48,62,16,1,59,378,355,394,0]),([w40,w59,w66,w75,w96],[5,22,4,2,6,35,10,20,9,80,16,3,68,73,57,243,366,227,374,378,0]),([w9,w40,w59,w66,w79,w96],[5,7,20,9,80,68,1,2,24,35,22,226,397,366,346,396]),([w40,w59,w66,w91,w96,w107],[5,22,2,1,87,16,35,23,20,68,18,24,80,4,346,398,381,366,399,401,0]),([w21,w40,w59,w79,w91,w96],[14,8,15,9,35,24,118,32,1,3,10,13,368,351,361,403,0]),([w40,w59,w70,w79,w91,w96],[3,6,32,24,23,19,14,8,70,1,10,15,160,228,366]),([w27,w40,w74,w79,w91,w96],[5,22,1,76,2,163,15,70,47,12,14,172,54,171,18,20,8,10,24,13,421,355,420,419,0]),([w34,w40,w54,w59,w75,w96],[2,45,7,15,216,1,10,38,9,35,128,99,358,346,286,370]),([w9,w49,w59,w65,w79,w96],[41,15,5,31,2,20,30,102,44,1,79,10,72,439,345]),([w49,w54,w59,w65,w75,w96],[2,41,44,31,6,1,72,10,35,182,79,4,249,378,500,0]),([w40,w54,w59,w67,w75,w96],[6,2,7,63,213,3,9,1,34,35,10,76,4,57,58,249,358]),([w9,w40,w49,w59,w79,w101],[2,3,9,12,7,15,13,57,10,34,14,30,41,33,35,31,120,227,345]),([w40,w49,w54,w59,w75,w101],[2,41,34,31,33,6,1,10,122,35,142,100,4,249,378]),([w30,w40,w49,w54,w59,w75],[1,31,34,6,30,2,41,4,35,3,33,58,10,63,36,378,292,357,511,0]),([w40,w49,w54,w59,w87,w96],[2,31,90,50,1,84,6,44,10,32,16,7,34,377,357,286]),([w9,0x0c0c0f0c0c0c0f0c,w40,w59,w79,w96],[14,15,11,2,1,28,9,37,29,44,4,10,8,378,228])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x2_ok : K true stop_T stop_t 5 stop_D5 stop_G6x2 = true := rfl
noncomputable def stop_G6x3 : List StP := [([w9,w49,w59,w75,w96,w100],[11,4,1,16,7,37,21,5,44,8,13,3,57,241,281,330,237,249,329]),([w40,w59,0xf333f000f333f000,w79,w91,w96],[11,19,47,32,6,29,1,10,2,28,94,228,378])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x3_ok : K true stop_T stop_t 5 stop_D5 stop_G6x3 = true := rfl
noncomputable def stop_G6x4 : List StP := [([w1,w59,w74,w79,w91,w100],[3,2,17,4,18,1,24,23,10,22,21,12,52,82,236,237,230,235,233]),([w59,w74,w75,w79,w96,w100],[27,5,20,2,4,22,13,16,3,8,21,24,1,34,6,241,226,248,249,236,250,0]),([w9,w59,w74,w79,w96,w100],[14,3,21,37,12,57,13,27,22,24,1,4,110,8,127,6,228,226,251,252]),([w1,w34,w59,w79,w91,w100],[3,2,21,12,52,61,38,1,18,64,91,4,10,236,258,262,261]),([w1,w50,w59,w79,w91,w100],[3,2,17,4,18,1,52,24,67,12,119,23,10,21,22,236,237,235,233]),([w49,w58,w79,w91,w100],[52,12,10,40,2,17,5,146,82,23,294,256,237,0]),([w49,w58,w59,w79,w91,w100],[40,3,2,12,1,21,30,83,135,10,23,237,304,256,341,340,287,0]),([w40,w59,w69,w79,w91,w96,w107],[5,8,54,1,24,14,15,16,47,48,28,4,406,351,345,0]),([w9,w40,w59,w70,w79,w96],[14,27,9,15,3,37,57,8,1,10,24,70,228,366,413,396]),([w40,w59,w64,w79,w91,w96,w107],[5,2,51,1,15,16,14,28,3,11,8,118,78,88,33,4,89,9,345,362,351,0]),([w30,w49,w59,w65,w79,w91],[3,9,7,13,17,12,15,30,2,41,10,137,31,47,20,439,345,0]),([w30,w40,w59,w67,w79,w91],[3,9,7,63,13,12,15,10,24,30,23,31,35,17,121,226,345])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x4_ok : K true stop_T stop_t 5 stop_D5 stop_G6x4 = true := rfl
noncomputable def stop_G6x5 : List StP := [([w49,w59,w79,w91,w99,w100],[4,3,146,64,8,17,1,14,2,75,10,237,241,315,304]),([w9,w40,w59,w69,w79,w96],[14,7,9,136,15,32,57,13,8,35,24,28,10,160,228,351,404,396]),([w40,w59,w64,w75,w79,w96],[11,14,15,2,9,1,28,4,3,29,42,108,53,10,8,13,45,381,351,464,345,0]),([w9,w40,w59,w64,w79,w96],[14,9,15,3,37,88,2,28,1,11,10,4,29,228,378,465]),([0x00000000faaafaaa,w49,w59,w79,w91,w96],[16,3,7,13,24,17,79,20,10,30,41,12,21,6,106,228,439,288]),([w40,w49,w59,w75,w88,w96],[30,31,6,29,1,3,37,50,42,56,131,484,534,375,286,357,0]),([w1,w49,w59,w75,w79,w83,w96],[1,16,5,73,49,6,3,4,7,8,9,27,38,55,92,56,65,66,2,116,39,593,594,0]),([w9,w49,w59,w79,w83,w96],[7,13,5,9,15,60,49,11,102,73,3,66,333,366,554,600]),([w40,w49,w57,w59,w79,w91,w105],[5,1,4,43,95,59,6,8,16,22,115,9,12,584,334,595,596,0]),([0x0303030303000300,w27,w40,w79,w91,w96],[5,36,12,65,15,1,22,14,47,54,24,126,10,70,2,125,18,8,641,421,355,419,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x5_ok : K true stop_T stop_t 5 stop_D5 stop_G6x5 = true := rfl
noncomputable def stop_G6x6 : List StP := [([w59,w69,w79,w91,w96,w100],[16,3,8,54,13,4,64,1,14,17,28,6,228,240,247,0]),([w59,w64,w79,w91,w96,w100],[53,17,5,21,4,13,14,8,51,11,2,1,40,6,266,228,267,0]),([w59,w65,w74,w79,w91,w96],[72,3,2,13,23,6,19,24,14,27,10,18,70,79,54,225,346,344,345]),([w40,w59,w74,w79,w91,w101],[33,2,3,13,6,14,23,19,10,24,27,70,122,12,7,225,345,346,352]),([w40,w59,w66,w90,w91,w96],[5,20,211,16,6,32,201,19,23,12,3,68,2,18,24,7,61,80,226,366,363,364,365]),([w40,w59,w74,w79,w92,w96],[5,20,3,221,23,6,9,22,1,37,24,10,2,12,8,4,87,226,350,373]),([w24,w40,w59,w66,w91,w96],[16,2,3,9,80,32,12,68,18,24,19,22,227,362]),([w2,w40,w59,w66,w91,w96],[20,51,16,35,10,18,6,9,3,12,87,2,378,226]),([w40,w58,w74,w79,w91,w96],[16,5,6,1,22,23,2,70,24,106,30,14,13,8,20,345,416,355,417,418,0]),([w34,w59,w65,w79,w91,w96],[9,7,12,3,79,20,15,61,1,214,2,18,19,137,118,438,344,439]),([w34,w40,w59,w79,w91,w101],[2,3,9,15,12,7,1,100,14,112,61,10,18,33,35,19,227,441,353]),([w40,w59,w61,w79,w91,w96],[11,14,2,15,19,1,118,28,29,3,10,61,7,13,4,53,378,362,461,0]),([0x0c000f000c000f00,w40,w59,w79,w91,w96],[53,15,14,9,23,28,1,10,8,61,11,29,4,32,266,378]),([w40,w59,w68,w79,w91,w96],[5,23,6,53,19,1,16,8,14,28,32,18,10,24,15,266,378,467,468,470,0]),([w59,w65,w67,w79,w91,w96],[182,3,2,13,23,6,7,24,19,10,41,30,18,35,51,31,225,346,345]),([w49,w59,w65,w79,w91,w101],[9,3,2,1,141,17,12,7,30,31,6,24,41,10,13,346,345,498,497]),([w40,w59,w67,w79,w91,w101],[142,2,3,13,7,6,17,19,12,18,35,10,51,23,24,225,353,346,345]),([w40,w49,w58,w79,w91,w101],[33,2,13,17,5,7,12,6,10,35,14,18,27,225,505,345,504,340,0]),([0x0ff00ff00ff00ff0,w40,w49,w59,w91,w96],[2,5,6,1,36,84,31,12,4,17,10,19,30,18,346,286,345]),([w49,w54,w59,w75,w83,w96],[1,41,30,4,31,49,6,157,42,3,35,36,2,378,358,295,514,500,0]),([w15,w49,w59,w75,w83,w96],[1,6,31,5,3,11,157,4,36,49,7,102,42,2,375,333,484,513,533]),([0x0f0ff0f00f0ff0f0,w40,w49,w59,w79,w96],[3,19,2,1,32,86,16,5,9,6,155,12,20,10,13,346,366,225,549]),([w40,w49,w59,w79,w91,w106],[11,10,15,122,19,74,95,5,3,59,384,310,559]),([w40,w49,w59,w75,w79,w96,w110],[5,1,11,4,9,2,3,7,25,49,39,27,26,38,85,8,37,59,12,33,6,583,582,456,483]),([w26,w40,w49,w59,w75,w79,w96],[5,1,9,2,4,20,8,11,6,25,48,49,39,22,38,85,65,37,33,617,614,328,456,345,351,0]),([w49,w58,0xfafafafafaaafaaa,w79,w91,w96],[16,5,6,1,79,209,23,2,20,10,13,14,17,8,345,638,497,496,637,340,0]),([w40,w58,w73,w79,w91,w96],[16,5,6,1,22,23,2,70,24,106,30,14,13,8,20,345,639,355,502,424,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x6_ok : K true stop_T stop_t 5 stop_D5 stop_G6x6 = true := rfl
noncomputable def stop_G6x7 : List StP := [([w49,w54,w59,w75,w96,w100],[2,44,13,4,7,3,21,50,41,16,83,30,6,249,294,290,0]),([w40,w59,0xfcfcfc00fcfcfc00,w79,w91,w96],[5,35,20,23,13,6,54,19,32,10,12,24,3,68,2,18,94,87,226,350,412]),([w40,w59,w72,w79,w91,w96],[3,2,6,1,22,23,42,54,24,80,81,68,18,13,20,8,346,423,351,399,424,0]),([w11,w40,w59,w74,w79,w96],[5,2,34,130,15,16,1,54,22,3,14,24,57,12,70,10,8,426,425,355,350,427]),([w40,w49,w55,w59,w77,w96],[32,19,44,90,6,13,10,2,69,74,169,111,11,249,378]),([w6,w40,w49,w59,w75,w79,w96],[5,13,7,11,20,16,2,1,4,3,9,25,49,39,6,27,38,37,0]),([0x00ff0fff00000000,w40,w49,w59,w77,w91],[11,4,19,17,6,1,10,29,85,33,2,27,75,378,228]),([w0,w40,w49,w59,w75,w79,w105],[5,1,16,11,4,3,59,6,43,8,9,25,116,39,27,38,115,7,65,58,12,595,596,0]),([w28,w40,w49,w59,w79,w91,w107],[5,1,59,15,8,33,9,95,81,2,18,212,11,25,48,14,22,103,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x7_ok : K true stop_T stop_t 5 stop_D5 stop_G6x7 = true := rfl
noncomputable def stop_G6x8 : List StP := [([w49,w59,w75,w79,w96,w108],[8,1,4,7,16,20,49,5,21,3,66,2,6,241,333,328,332,0]),([0x33330000f3f3f0f0,w40,w59,w79,w91,w96],[14,15,7,17,4,19,1,29,28,2,3,10,381,265,383]),([w3,w49,w59,w75,w79,w96],[13,20,50,5,49,6,3,7,25,21,22,66,33,598,333,601,0]),([w40,w49,w59,w75,w77,w89,w96],[5,6,1,11,2,4,9,3,49,72,26,37,43,33,358,357,537]),([w3,w49,w59,w79,w91,w96],[7,13,18,11,4,20,98,49,3,21,333,601,310,619])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x8_ok : K true stop_T stop_t 5 stop_D5 stop_G6x8 = true := rfl
noncomputable def stop_G6x9 : List StP := [([w49,w59,w77,w79,w91,w96,w100],[1,11,2,7,21,5,27,77,39,109,6,259,281,308,310,248,289,0]),([w49,w59,w79,w91,w94,w100,w107],[1,5,40,21,11,2,3,96,14,54,26,25,67,69,8,4,12,189,97,304,253,255,237,0]),([w25,w49,w59,w79,w91,w100,w107],[1,5,40,21,96,18,8,2,14,11,12,22,26,25,67,86,48,4,237,253,255]),([w49,w59,w75,w79,w89,w96,w100],[1,4,21,5,11,2,3,26,91,37,12,117,49,40,39,6,241,327,307,0]),([w40,w59,w74,w77,w91,w96],[16,54,19,6,1,70,10,17,2,11,23,384,228,0]),([w34,w40,w59,w77,w91,w96],[11,46,15,107,1,9,61,14,74,10,4,29,378,259]),([0x3300300033003000,w40,w59,w77,w91,w96],[11,46,107,1,9,61,6,10,29,74,4,78,378,259]),([w40,w49,w59,w77,w91,w106],[11,1,18,19,33,6,2,29,95,10,3,122,74,75,4,378,384,557,556,555,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x9_ok : K true stop_T stop_t 5 stop_D5 stop_G6x9 = true := rfl
noncomputable def stop_G6x10 : List StP := [([w49,w59,w75,w79,w94,w96,w100],[1,11,4,21,5,108,2,3,160,26,38,77,25,8,37,12,117,49,40,39,6,248,279,304,307,0]),([w9,w34,w40,w59,w60,w79,w96],[14,9,5,8,1,6,45,2,129,26,86,12,38,132,22,37,78,3,11,99,458,396])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x10_ok : K true stop_T stop_t 5 stop_D5 stop_G6x10 = true := rfl
noncomputable def stop_G6x11 : List StP := [([w43,w59,w79,w91,w96,w100],[8,14,7,28,21,3,1,23,32,13,26,4,2,113,6,269,271,266,275,0]),([w40,w59,0xfcfcfcfcfcfc0000,w79,w91,w96],[5,8,1,4,24,6,70,17,19,139,136,46,15,3,10,14,54,407,378,350,366]),([w2,w40,w43,w59,w91,w96],[14,7,16,10,29,53,3,28,23,32,6,9,15,26,269,472])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x11_ok : K true stop_T stop_t 5 stop_D5 stop_G6x11 = true := rfl
noncomputable def stop_G6x12 : List StP := [([w49,w59,w79,w91,w97,w100],[40,3,21,8,13,168,14,1,135,110,60,30,83,7,11,23,228,286,325]),([w40,w43,w59,w79,w91,w96,w102],[5,26,1,32,7,9,23,28,3,13,14,4,2,71,8,114,6,474,362,476,0]),([w36,w59,w65,w79,w91,w96],[79,72,19,23,7,1,10,6,2,378,228]),([w36,w40,w59,w79,w91,w101],[33,51,19,1,6,10,35,122,23,2,378,228]),([w37,w40,w59,w79,w91,w96],[51,5,6,8,18,17,19,1,28,26,3,32,10,29,47,2,271,484,380,373,0]),([w36,w40,w58,w79,w91,w96],[16,5,6,1,8,17,29,26,7,10,13,14,23,2,28,345,492,494,472,493,0]),([w32,w40,w54,w59,w75,w96],[10,45,9,42,35,26,6,5,4,13,88,2,3,36,378,516,291,359,0]),([w1,w32,w40,w59,w75,w79,w96],[5,56,6,7,1,28,16,3,26,4,8,9,104,2,78,39,65,45,89,456,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x12_ok : K true stop_T stop_t 5 stop_D5 stop_G6x12 = true := rfl
noncomputable def stop_G6x13 : List StP := [([w36,w59,w75,w79,w96,w100],[7,5,11,4,13,53,26,16,1,3,2,21,45,6,271,240,228,280,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x13_ok : K true stop_T stop_t 5 stop_D5 stop_G6x13 = true := rfl
noncomputable def stop_G6x14 : List StP := [([w36,w59,w79,w91,w100,w107],[5,7,11,18,21,40,1,64,28,26,96,10,3,2,4,274,255,278,253,237,0]),([w40,w43,w59,w75,w96],[29,37,9,4,15,10,53,14,8,16,7,3,270,351,269,0]),([w40,w49,w59,w75,w79,w105,w110],[5,1,4,11,9,3,59,43,25,116,39,27,38,103,7,71,8,58,2,33,6,378,613,595,227,538])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x14_ok : K true stop_T stop_t 5 stop_D5 stop_G6x14 = true := rfl
noncomputable def stop_G6x15 : List StP := [([w32,w59,w75,w79,w96,w100],[8,21,5,11,13,7,53,26,4,1,3,16,2,45,6,271,240,326,0]),([w9,w49,w59,w79,w97,w100],[14,11,13,44,60,30,57,7,168,21,1,110,40,83,228,286,325]),([w40,w43,w59,w68,w79,w91,w96],[5,26,6,23,14,8,15,32,9,3,1,4,2,466,470,471,0]),([w36,w40,w54,w59,w75,w96],[19,26,51,1,4,42,6,10,45,35,94,23,36,99,228,377]),([w1,w36,w40,w59,w75,w79,w96],[1,5,28,16,26,6,3,4,7,56,8,9,62,2,78,39,65,45,89,381,456,0]),([w20,w40,w49,w54,w59,w75],[31,2,6,34,50,42,41,1,10,35,58,36,249,377])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x15_ok : K true stop_T stop_t 5 stop_D5 stop_G6x15 = true := rfl
noncomputable def stop_G6x16 : List StP := [([w40,w49,w59,w75,w77,w96],[11,1,30,31,2,4,6,42,29,41,3,74,46,75,34,378,358,357,517,0]),([w40,w49,w54,w75,w89,w96],[1,30,41,4,31,2,6,120,35,29,3,16,46,36,34,378,358,292,518,484,357,0]),([w40,w49,w54,w59,w75,w89,w96],[5,6,1,2,9,4,3,72,49,26,11,37,33,34,43,358,519,484,357]),([w15,w40,w49,w59,w75,w89,w96],[5,9,1,6,3,2,11,4,37,49,26,34,43,375,519,537,359]),([w49,w59,w77,0xffaafaaaffaafaaa,w91,w96],[11,18,19,1,41,137,2,6,72,98,75,13,3,4,384,309,553,0]),([w9,w40,w49,w59,w79,w89,w96],[5,9,1,15,2,37,11,3,14,69,12,120,34,366,604,443]),([w40,w49,w56,w59,w75,w96],[31,6,37,44,3,25,38,76,11,249,484,608])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x16_ok : K true stop_T stop_t 5 stop_D5 stop_G6x16 = true := rfl
noncomputable def stop_G6x17 : List StP := [([w49,w59,w77,w91,w96,w100],[16,3,21,46,11,41,4,13,6,228,259,309,308,0]),([w40,w59,w69,w79,w94,w96],[46,16,5,6,19,17,108,74,24,218,136,14,28,15,228,351,382,362,368,378,0]),([w40,w59,0xfcfff0f0fcfff0f0,w79,w91,w96],[5,6,24,61,16,19,74,51,1,18,219,10,23,258,362,351]),([w16,w40,w49,w54,w75,w96],[31,11,44,41,1,6,35,10,29,34,120,57,63,33,249,377]),([w40,w49,w59,w77,w91,w96,w106],[5,2,1,11,16,7,25,48,72,62,27,107,26,161,78,44,33,4,43,132,9,556,309,362,449,345,555,377,0]),([w40,w49,w59,w77,w91,w96,w107],[5,2,1,11,16,87,7,25,48,72,62,39,109,27,107,26,204,12,4,43,9,345,362,449,299,377,0]),([w40,w49,w59,w79,w91,w93,w96],[5,2,6,1,11,16,47,25,48,39,54,26,92,51,69,8,4,178,557,424,288,223,402,562,0]),([w40,w49,w59,w60,w75,w79,w96],[5,6,1,2,4,8,9,3,25,49,14,22,26,38,85,11,86,128,12,34,43,33,443,469,456])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x17_ok : K true stop_T stop_t 5 stop_D5 stop_G6x17 = true := rfl
noncomputable def stop_G6x18 : List StP := [([w1,w36,w59,w79,w91,w100],[4,3,32,21,52,1,91,64,18,28,10,14,2,237,278,261,274,0]),([w49,w59,w79,w91,w100,w105],[11,4,96,18,64,1,117,7,8,180,3,10,6,241,286,331,234,322,334]),([w40,w59,w69,w79,w96,w111],[8,14,4,105,35,17,19,1,3,24,46,16,10,28,9,406,407,408,345]),([w40,w43,w59,w75,w79,w96],[14,8,15,26,9,29,28,1,3,10,2,4,37,89,378,271,0]),([w32,w40,w59,w75,w79,w96,w102],[5,56,9,7,1,26,4,13,3,28,104,2,39,71,8,45,53,33,6,581,378,472,0]),([w1,w40,w49,w59,w75,w79,w105],[5,1,16,6,59,150,3,4,46,8,43,9,25,116,39,27,38,115,7,65,58,12,351,595,0]),([w26,w40,w49,w59,w79,w91,w105],[5,1,4,95,43,59,9,8,6,22,103,130,584,614,596,595])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x18_ok : K true stop_T stop_t 5 stop_D5 stop_G6x18 = true := rfl
noncomputable def stop_G6x19 : List StP := [([w40,w49,w54,w59,w75,w105],[1,30,41,4,31,58,6,42,43,35,3,156,36,34,378,358,520,521,292,0]),([w15,w40,w49,w59,w75,w105],[5,1,6,31,3,29,4,42,36,58,156,43,7,34,375,484,538,523,540,541,0]),([w40,w49,w59,w75,w76,w79,w96],[5,6,1,11,7,4,3,2,16,25,49,39,27,26,38,92,12,37,9,592,456,0]),([w9,w40,w49,w59,w79,w105],[60,14,15,1,31,29,59,58,43,10,3,378,610,538,366,611,0]),([w49,w59,w75,w79,w96,w105,w108],[8,1,4,7,16,46,53,78,5,11,44,73,241,615,612,599,616]),([w49,w59,w79,w91,w105,w108],[11,4,95,64,18,8,1,43,59,7,3,14,6,241,310,612,599,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x19_ok : K true stop_T stop_t 5 stop_D5 stop_G6x19 = true := rfl
noncomputable def stop_G6x20 : List StP := [([w9,w36,w59,w79,w96,w100],[11,14,13,7,88,18,23,28,21,26,1,2,4,166,64,6,228,251,248,268,274,282]),([w40,w43,w59,w91,w96,w107],[10,29,28,5,8,23,16,15,32,26,14,3,18,4,9,476,477,478,351,401,0]),([w40,0xccccffffcc00ff00,w59,w79,w91,w96],[5,1,8,23,26,15,19,16,29,14,28,7,10,3,32,18,477,427,472,362]),([w15,w32,w40,w59,w75,w96],[5,6,36,29,9,13,88,3,10,45,4,42,7,129,2,26,271,484,374,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x20_ok : K true stop_T stop_t 5 stop_D5 stop_G6x20 = true := rfl
noncomputable def stop_G6x21 : List StP := [([w49,w59,w75,w79,w100,w105],[7,21,117,4,180,8,5,1,16,3,127,294,241,331,236,0]),([w9,w51,w59,w79,w96,w100],[11,14,13,3,44,21,57,8,7,28,1,2,26,63,166,83,6,228,268,279,251,274,335]),([w1,w40,w43,w59,w79,w91,w96],[5,28,1,23,32,26,6,3,7,15,8,9,14,4,65,105,266,0]),([w40,0xccc0fff0ccc0fff0,w59,w79,w91,w96],[51,5,6,8,3,4,53,32,9,1,28,10,29,26,18,2,23,33,19,271,470,479,371]),([w15,w36,w40,w59,w75,w96],[56,19,3,6,18,23,1,45,29,4,42,7,129,10,26,99,271,484,345,0]),([w36,w40,w59,w75,w79,w96,w102],[5,1,28,4,7,9,26,13,3,56,62,2,39,71,8,45,53,33,6,228,489,0]),([w40,w49,w54,w59,w75,w96,w105],[5,1,4,7,44,16,46,25,72,48,157,63,27,161,78,36,9,292,520,374,442,357,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x21_ok : K true stop_T stop_t 5 stop_D5 stop_G6x21 = true := rfl
noncomputable def stop_G6x22 : List StP := [([w27,w36,w40,w79,w91,w96],[8,5,36,65,1,26,29,47,15,18,125,126,14,7,28,10,13,53,362,472,495]),([w40,w49,w59,w75,w79,w102,w105],[5,1,7,4,9,20,3,43,25,138,27,38,161,78,103,100,8,44,227,579,378,538]),([w49,w59,w75,w79,w105,w108],[8,1,4,11,16,21,5,7,43,59,3,58,241,294,612,0]),([w26,w40,w49,w59,w75,w79,w105],[5,1,4,43,59,8,9,11,6,25,48,116,39,22,38,103,65,58,2,33,378,614,595,307,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x22_ok : K true stop_T stop_t 5 stop_D5 stop_G6x22 = true := rfl
noncomputable def stop_D6 : BTree StP := (BN (BN (BN (BN (BN (BN (BL stop_G6x0) (BL stop_G6x1)) (BN (BL stop_G6x2) (BL stop_G6x3))) (BN (BN (BL stop_G6x4) (BL stop_G6x5)) (BN (BL stop_G6x6) (BL stop_G6x7)))) (BL [])) (BL stop_G6x8)) (BN (BN (BN (BL stop_G6x9) (BL stop_G6x10)) (BN (BN (BL stop_G6x11) (BN (BL stop_G6x12) (BL stop_G6x13))) (BN (BL stop_G6x14) (BL stop_G6x15)))) (BN (BN (BL stop_G6x16) (BL stop_G6x17)) (BN (BN (BL stop_G6x18) (BN (BL stop_G6x19) (BL stop_G6x20))) (BN (BL stop_G6x21) (BL stop_G6x22))))))
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_G6x0_ok) (LL stop_B stop_W stop_I5 stop_G6x1_ok)) (LN (LL stop_B stop_W stop_I5 stop_G6x2_ok) (LL stop_B stop_W stop_I5 stop_G6x3_ok))) (LN (LN (LL stop_B stop_W stop_I5 stop_G6x4_ok) (LL stop_B stop_W stop_I5 stop_G6x5_ok)) (LN (LL stop_B stop_W stop_I5 stop_G6x6_ok) (LL stop_B stop_W stop_I5 stop_G6x7_ok)))) levelEmpty) (LL stop_B stop_W stop_I5 stop_G6x8_ok)) (LN (LN (LN (LL stop_B stop_W stop_I5 stop_G6x9_ok) (LL stop_B stop_W stop_I5 stop_G6x10_ok)) (LN (LN (LL stop_B stop_W stop_I5 stop_G6x11_ok) (LN (LL stop_B stop_W stop_I5 stop_G6x12_ok) (LL stop_B stop_W stop_I5 stop_G6x13_ok))) (LN (LL stop_B stop_W stop_I5 stop_G6x14_ok) (LL stop_B stop_W stop_I5 stop_G6x15_ok)))) (LN (LN (LL stop_B stop_W stop_I5 stop_G6x16_ok) (LL stop_B stop_W stop_I5 stop_G6x17_ok)) (LN (LN (LL stop_B stop_W stop_I5 stop_G6x18_ok) (LN (LL stop_B stop_W stop_I5 stop_G6x19_ok) (LL stop_B stop_W stop_I5 stop_G6x20_ok))) (LN (LL stop_B stop_W stop_I5 stop_G6x21_ok) (LL stop_B stop_W stop_I5 stop_G6x22_ok))))))
noncomputable def stop_G7x0 : List StP := [([w59,w74,w79,w91,w96,w100],[17,12,27,1,21,5,4,2,22,54,3,13,64,8,23,24,40,6,229,239,227,228,238,235,224,241,257,0]),([w34,w59,w79,w91,w96,w100],[7,5,20,2,21,61,11,1,38,13,3,18,4,144,64,6,258,241,259,227,239,263,262,260,0]),([w49,w54,w59,w79,w91,w96,w100],[2,3,21,13,20,47,7,23,1,27,4,6,228,286,285,288,289,239,287,296,0]),([w24,w49,w59,w79,w91,w96,w100],[21,5,2,16,20,7,13,32,18,1,8,17,27,4,36,64,6,227,259,297,300,239,301,0]),([w49,w59,w79,w91,w100,w107],[5,7,12,2,83,1,135,11,96,10,3,18,64,22,304,253,289,337,236,0]),([w40,w59,w74,w75,w79,w96],[5,6,70,22,12,42,4,9,13,2,20,15,3,8,24,34,366,250,227,370,409,0]),([w9,w40,w59,w74,w79,w91,w96],[54,19,14,15,3,22,23,1,12,8,228,366,252,396,378,0]),([w34,w40,w59,w75,w79,w96],[5,9,12,7,29,2,4,15,3,38,45,59,436,366,455,286,0]),([w9,w34,w40,w59,w79,w91,w96],[5,9,7,15,29,118,173,14,8,3,32,436,440,366,286,457,396,459,346]),([w40,w49,w54,w59,w75,w79,w96],[2,31,12,25,48,27,4,34,59,378,346,286,500,374,456,0]),([w40,w49,w54,w59,w75,w91,w96],[19,13,51,50,47,42,6,10,35,17,23,27,36,94,84,34,228,377,483,374,0]),([w9,w40,w49,w54,w59,w79,w96],[20,3,9,2,7,57,44,30,41,31,14,37,345,286,524,396,409,374,0]),([w17,w40,w49,w54,w59,w91,w96],[19,18,1,51,50,42,2,23,6,17,10,35,34,32,27,85,377,346,286,374]),([w15,w40,w49,w59,w75,w91,w96],[31,3,23,29,1,17,50,6,10,134,42,7,32,95,484,345,286,483,359,0]),([w24,w40,w49,w59,w75,w79,w96],[2,31,30,12,41,15,35,1,10,4,50,37,59,378,346,286,374,456]),([w9,w24,w40,w49,w59,w79,w96],[2,31,15,12,30,41,35,1,4,34,10,37,131,378,346,286,544,396]),([w1,w40,w49,w59,w75,w79,w96],[3,2,6,1,16,7,12,50,10,56,9,27,92,34,59,346,307,591,590,456,351,345,0]),([0x0f0f0f000f0f0f00,w40,w49,w59,w79,w91,w96],[9,3,2,4,1,17,12,7,10,15,35,27,85,346,286,483,624,623,402]),([w27,w40,w49,w59,w79,w91,w96],[5,9,47,2,4,19,1,18,20,8,346,459,640,419,402,300,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x0_ok : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := rfl
noncomputable def stop_G7x1 : List StP := [([w6,w40,w49,w59,w79,w91,w96],[29,74,5,16,17,41,10,20,9,30,14,6,228,310,563,259,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x1_ok : K true stop_T stop_t 6 stop_D6 stop_G7x1 = true := rfl
noncomputable def stop_G7x2 : List StP := [([w40,w59,w74,w79,w91,w96,w102],[3,4,2,13,23,9,18,24,27,176,22,33,114,6,227,389,228,390,391]),([w40,w59,w74,w79,w91,w95,w96],[5,70,20,6,19,3,23,32,24,8,94,4,226,350,410,346,405,409,0]),([w9,w40,w59,w74,w79,w96],[5,9,15,70,22,24,14,13,2,20,37,44,3,57,8,252,396,228,366,346,409,226,0]),([w40,w59,w74,w79,w91,w96,w107],[3,2,1,16,15,22,18,70,47,8,24,59,346,229,422,414,406,366,0]),([w34,w40,w59,w79,w91,w96,w102],[5,20,7,38,1,12,3,61,9,56,13,2,4,18,112,19,6,258,452,391,346,351,440]),([w9,w34,w40,w59,w79,w96],[5,9,7,12,15,2,1,8,3,14,38,37,88,129,436,457,286,396,440,346,366,0]),([w40,w49,w59,w79,w91,w96,w101],[16,7,13,2,3,17,12,30,41,20,9,228,286,498,352,288,0]),([w40,w49,w54,w59,w75,w96],[5,1,2,6,34,42,35,31,50,44,25,3,27,13,36,374,500,249,378,443,292,483,0]),([w40,w49,w59,w79,w87,w96],[90,7,19,29,32,1,15,2,12,5,286,366,527,526,0]),([w10,w40,w49,w59,w79,w96],[155,5,20,13,34,3,19,60,4,15,2,25,286,371,528,483,0]),([w15,w40,w49,w59,w75,w96],[3,13,56,44,9,134,6,30,2,38,7,37,66,286,359,533,357,374,484,0]),([w40,w49,w59,w79,w91,w96,w98],[10,12,14,32,7,4,56,18,15,27,150,8,9,259,310,542,346,300,402,0]),([w18,w40,w49,w59,w91,w96],[51,17,34,31,134,16,30,3,1,6,2,286,560,386,483,0]),([w40,w49,w59,w79,w91,w102,w107],[3,1,7,9,33,18,15,47,2,19,25,12,158,31,100,8,71,87,4,476,346,587,557,352]),([w1,w40,w49,w59,w75,w79,w91,w96],[5,1,16,6,7,56,3,4,8,9,25,39,27,38,92,65,12,345,266,351,483,584,456,318,453,591,0]),([w1,w9,w40,w49,w59,w79,w96],[3,20,37,2,6,7,44,30,41,106,12,9,4,345,286,597,396,409,0]),([w49,w59,w79,w83,w91,w96],[11,18,19,4,7,15,49,1,98,138,3,366,288,584,514,378,594,599,0]),([w40,w49,w59,0xf0fff0f0f0fff0f0,w79,w91,w96],[19,3,32,2,12,51,17,346,366,286,633,634]),([w27,w40,w49,w79,w91,w96],[13,20,7,30,47,14,65,29,36,2,18,60,15,126,300,640,419,443,362,346,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x2_ok : K true stop_T stop_t 6 stop_D6 stop_G7x2 = true := rfl
noncomputable def stop_G7x3 : List StP := [([w40,w59,w69,w79,w91,w96],[136,17,54,19,15,16,8,24,3,13,14,28,351,247,228,378,367,0]),([w40,w59,w64,w79,w91,w96],[5,4,2,6,17,19,53,10,29,15,51,13,16,14,186,267,381,351,266,345,0]),([w40,w49,w59,w79,0xffff0000ff000000,w96],[47,29,10,42,31,12,2,6,5,3,22,59,351,307,644,443,366]),([w40,w49,w59,0xf0f0f0f0fffff0f0,w79,w91,w96],[19,5,11,15,4,17,13,14,20,47,228,366,362,652,378,443])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x3_ok : K true stop_T stop_t 6 stop_D6 stop_G7x3 = true := rfl
noncomputable def stop_G7x4 : List StP := [([w1,w49,w59,w79,w91,w100],[1,17,4,12,5,2,83,119,3,91,64,10,233,236,289,237,319,304,0]),([w49,w59,w75,w79,w96,w100],[7,13,20,50,16,2,21,5,11,22,3,34,6,294,248,240,227,0]),([w9,w49,w59,w79,w96,w100],[7,20,5,13,2,60,34,21,1,14,3,4,37,127,57,6,286,268,228,336,325,323,0]),([w40,w49,w59,w79,w91,w96,w99],[8,17,10,18,20,35,14,81,266,310,366,574,345,0]),([w40,w49,w59,w75,w79,w91,w96,w102],[5,1,7,9,4,56,3,13,25,39,27,38,71,8,12,33,114,130,6,228,584,579,580,351,483,391,0]),([w9,w40,w49,w59,w79,w96,w102],[3,13,2,37,12,44,9,7,10,30,41,4,132,31,6,228,286,585,586]),([w49,w59,w75,w79,w83,w96],[11,4,5,9,7,15,1,42,49,138,3,66,2,366,514,378,594,598,328,599,320,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x4_ok : K true stop_T stop_t 6 stop_D6 stop_G7x4 = true := rfl
noncomputable def stop_G7x5 : List StP := [([w40,w54,w59,w74,w79,w91,w96],[3,2,9,1,23,18,6,47,24,27,22,4,7,148,346,345,342,225,348,229,354,0]),([w40,w59,w74,w79,w90,w91,w96],[5,6,24,4,19,32,18,22,1,8,148,27,17,33,226,362,360,366,361,346,350,0]),([w15,w40,w59,w74,w79,w91,w96],[3,9,15,12,5,23,17,2,24,27,4,8,76,226,345,372,354,366,348,0]),([w24,w40,w59,w74,w79,w91,w96],[15,5,19,24,12,4,32,1,18,22,17,27,10,7,76,227,362,349,378,0]),([w1,w40,w59,w74,w79,w91,w96],[3,2,6,17,1,4,18,23,24,106,9,27,7,346,229,345,232,392,393,0]),([w40,w59,w66,w79,w91,w96],[5,22,2,6,35,23,80,19,24,13,68,20,3,62,246,227,381,366,354,0]),([w2,w40,w59,w74,w79,w91,w96],[5,20,27,13,16,3,6,19,47,2,24,18,54,4,15,8,147,226,428,429,378,347,362,351,350,0]),([w40,w59,0xf3f0f3f0f3f0f3f0,w79,w91,w96],[5,20,4,6,61,56,19,8,3,2,18,1,33,258,434,366,362,346]),([w34,w40,w54,w59,w79,w91,w96],[2,9,3,1,7,20,118,18,23,38,51,19,346,436,437,286,356,358,440,0]),([w24,w34,w40,w59,w79,w91,w96],[9,3,2,1,7,20,38,173,18,61,4,51,19,346,436,444,286,445,351,440]),([w1,w34,w40,w59,w79,w91,w96],[5,20,7,6,61,38,2,1,3,18,9,56,4,78,81,258,346,454,453,440,351,0]),([w49,w59,w65,w79,w91,w96],[30,12,31,79,41,17,72,20,2,13,3,6,23,343,288,346,345,225,378,0]),([w49,w54,w59,w65,w79,w91,w96],[2,9,3,20,1,23,7,6,10,17,27,85,79,137,35,84,346,343,345,225,296,0]),([w40,w54,w59,w67,w79,w91,w96],[3,2,9,1,23,7,22,63,84,24,346,356,501,345,225,354,0]),([w24,w40,w49,w54,w59,w91,w96],[2,9,3,1,4,12,23,7,17,10,32,15,30,50,41,31,84,35,36,33,346,225,345,364]),([w40,w49,w59,w79,w91,w101],[30,12,143,31,41,17,2,100,3,6,13,352,498,346,345,225,378,506,0]),([w40,w49,w54,w59,w79,w91,w101],[3,2,9,12,1,23,7,13,47,25,27,100,33,84,346,498,352,345,225,503,0]),([0x00000000f000f000,w40,w49,w59,w79,w91,w96],[3,9,12,2,16,17,4,25,27,85,345,286,507,509,288,402,352]),([w30,w40,w49,w54,w59,w79,w91],[3,9,12,2,17,41,85,87,25,4,345,286,510,503,352,0]),([w40,w49,w54,w59,w90,w91,w96],[20,31,30,84,6,50,32,128,17,1,10,23,12,33,7,345,286,512,0]),([w40,w49,w59,w79,w92,w96],[108,5,13,20,131,9,3,2,15,25,23,22,4,286,373,530,483,0]),([w40,w49,w59,w79,0xff0f0000ff0f0000,w96],[18,7,81,29,1,4,17,2,12,9,3,33,286,366,532,531]),([w15,w24,w40,w49,w59,w91,w96],[3,9,2,1,4,12,23,36,32,17,10,50,6,30,134,31,7,125,346,286,345,0]),([0x0300030003000300,w24,w40,w59,w79,w91,w96],[15,2,19,1,10,12,7,35,4,24,22,61,32,36,378,227,436,0]),([0x000000000f000f00,w40,w49,w59,w79,w91,w96],[12,30,13,6,47,19,4,1,7,14,17,15,18,27,56,362,286,543,351,483,459]),([w1,w40,w49,w59,w79,w91,w102],[3,2,6,17,4,12,1,30,31,41,13,71,65,346,578,345,577,299]),([w40,w49,w59,w75,w79,w96,w102],[3,2,13,4,9,7,12,56,25,42,27,50,71,8,34,20,6,227,579,580,228,351,443,0]),([w40,w49,w59,w78,w79,w91,w96],[7,13,2,3,6,12,19,25,17,27,4,87,228,286,588,589,288,352,0]),([w1,w40,w50,w59,w79,w91,w96],[3,2,6,17,1,16,7,18,24,4,106,103,346,229,317,345,393,0]),([w40,w49,w59,0xff00ff000f000f00,w79,w91,w96],[9,5,2,7,4,1,32,12,56,18,6,19,10,27,85,17,259,346,508,402]),([w9,w40,w49,w59,w75,w96],[29,31,42,10,15,60,37,50,44,7,14,3,13,351,330,228,483,366,0]),([w9,w40,w49,w59,w75,w79,w96],[60,14,1,15,31,29,3,378,286,330,366,607,346,396,0]),([w40,w49,0xf0f0f000f0f0f000,w59,w79,w91,w96],[90,2,19,32,30,12,13,15,7,47,27,94,286,347,412,483,622,402]),([w40,w49,0xf000f0f0f000f0f0,w59,w79,w91,w96],[31,3,2,4,12,17,25,54,33,19,286,351,347,635,402]),([w40,w49,w58,w79,w91,w96],[13,20,30,7,17,16,29,2,62,6,22,506,637,424,443,345,0]),([w40,w49,w58,w59,w79,w91,w96],[16,3,6,17,2,1,12,25,92,71,345,506,424,637,443,288,402,352,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x5_ok : K true stop_T stop_t 6 stop_D6 stop_G7x5 = true := rfl
noncomputable def stop_G7x6 : List StP := [([w49,w59,w75,w79,w91,w96,w100],[11,18,13,7,4,16,3,64,17,6,241,286,248,228,288,289,239,266,227,328,322,320,0]),([w9,w49,w59,w79,w91,w96,w100],[11,14,21,32,13,60,30,7,47,4,113,6,228,286,268,325,336,239,323,0]),([w11,w40,w49,w59,w79,w96],[13,7,29,130,30,14,16,20,34,2,15,3,22,629,645,427,483,443,0]),([w28,w40,w49,w59,w79,w91,w96],[30,31,20,17,16,1,81,14,74,11,10,8,22,345,362,573,222,402,459,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x6_ok : K true stop_T stop_t 6 stop_D6 stop_G7x6 = true := rfl
noncomputable def stop_G7x7 : List StP := [([w40,w49,w55,w59,w79,w94,w96],[90,32,6,13,20,19,14,2,12,108,10,74,169,4,24,111,225,366,346,483,0]),([w8,w25,w40,w49,w59,w79,w96],[31,3,17,24,16,1,81,75,12,195,10,155,74,11,346,351,225,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x7_ok : K true stop_T stop_t 6 stop_D6 stop_G7x7 = true := rfl
noncomputable def stop_G7x8 : List StP := [([w8,w49,w59,w79,w91,w96,w100],[3,17,16,13,20,11,24,64,140,83,1,30,18,8,4,2,86,6,227,303,281,239,288,289,314]),([w25,w49,w59,w79,w91,w96,w100],[16,3,64,8,4,7,1,2,14,11,12,75,13,86,6,228,241,264,239,299,316,0]),([w40,w49,w59,w79,w91,w94,w96,w107],[5,1,2,11,15,16,14,51,25,3,54,107,26,158,69,8,33,4,12,9,557,362,443,415,422,446,345,351,0]),([w8,w40,w49,w59,w75,w79,w96],[50,31,15,3,20,1,11,10,12,208,2,94,24,34,227,351,570,456,483]),([w16,w40,w49,w59,w75,w79,w96],[4,6,3,9,20,11,24,2,73,42,34,227,366,605,359,483,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x8_ok : K true stop_T stop_t 6 stop_D6 stop_G7x8 = true := rfl
noncomputable def stop_G7x9 : List StP := [([w49,w59,w79,w91,w94,w96,w100],[16,5,21,46,11,4,13,140,14,1,2,69,8,12,6,228,259,286,306,239,289,288,313,0]),([w40,w49,w59,w77,w91,w96],[30,17,41,31,16,29,75,1,6,13,46,448,483,552,362,345,555,378,0]),([w40,w49,w59,w79,w89,w91,w96],[30,6,11,75,19,32,16,14,74,29,84,17,15,12,266,366,448,603,378,348,0]),([w40,w49,w56,w59,w79,w91,w96],[3,32,6,13,20,8,47,31,10,22,2,225,483,546,346,626,402,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x9_ok : K true stop_T stop_t 6 stop_D6 stop_G7x9 = true := rfl
noncomputable def stop_G7x10 : List StP := [([w8,w40,w59,w74,w79,w91,w96],[3,9,17,1,24,16,12,6,18,54,19,10,23,22,2,184,11,194,346,225,350,387,367,388]),([w8,w34,w40,w59,w79,w91,w96],[3,19,15,38,61,9,8,2,14,11,4,24,86,227,440,450,451,436]),([0x0f00ff000f00ff00,w40,w49,w59,w79,w91,w96],[51,19,18,15,8,1,32,12,48,24,227,366,545,546]),([w40,w49,0xf000ff00f000ff00,w59,w79,w91,w96],[51,19,14,15,3,8,23,2,1,75,228,366,571,572,409]),([w16,w40,w49,w59,w79,w91,w96],[16,3,19,15,12,17,11,24,2,225,366,346,605,606]),([w9,w40,w49,w59,w60,w79,w96],[14,9,37,15,30,8,13,44,2,6,26,86,12,4,3,22,11,228,470,625,378,346,396,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x10_ok : K true stop_T stop_t 6 stop_D6 stop_G7x10 = true := rfl
noncomputable def stop_G7x11 : List StP := [([w15,w36,w40,w59,w79,w91,w96],[3,9,8,11,17,7,4,18,23,2,19,36,87,271,345,485,365,483,351,0]),([w24,w36,w40,w59,w79,w91,w96],[53,1,15,14,19,32,18,8,17,51,4,2,36,378,259,487,402,0]),([w1,w36,w40,w59,w79,w91,w96],[53,16,1,32,6,5,10,7,14,8,28,9,51,2,78,65,15,259,345,453,490,0]),([w2,w36,w40,w59,w79,w91,w96],[7,5,13,53,16,9,29,6,3,4,28,15,10,2,47,26,147,381,271,429,0]),([w32,w40,w59,w75,w79,w96],[11,9,42,7,15,5,10,28,13,3,4,53,2,26,45,351,326,472,378,273,396,0]),([w40,w49,w59,0xff00ff00ff000000,w79,w91,w96],[13,29,7,20,4,30,9,46,3,62,6,22,50,17,33,378,286,650,596,288,384,402,362,347,483]),([w40,w49,w59,0xff00ff000000ff00,w79,w91,w96],[29,18,19,15,23,1,7,14,20,8,32,13,46,3,366,629,655,656,347,362])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x11_ok : K true stop_T stop_t 6 stop_D6 stop_G7x11 = true := rfl
noncomputable def stop_G7x12 : List StP := [([w36,w59,w79,w91,w96,w100],[8,4,1,28,21,5,7,26,16,64,11,13,32,3,53,2,6,228,239,271,276,259,240,224,278,284,277,0]),([w36,w40,w59,w75,w79,w96],[11,18,19,15,1,42,28,7,4,3,53,2,13,26,45,351,280,472,378,491,409,0]),([w20,w40,w49,w59,w75,w79],[7,30,31,2,12,15,1,3,50,59,22,34,351,286,618,366,0]),([w9,w40,w51,w59,w79,w96],[5,11,9,15,37,28,7,26,3,13,44,14,2,63,53,335,396,228,483,472,378,409,456,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x12_ok : K true stop_T stop_t 6 stop_D6 stop_G7x12 = true := rfl
noncomputable def stop_G7x13 : List StP := [([w40,w59,w74,w79,w91,w94,w96],[16,5,6,19,1,17,14,54,10,11,23,15,12,228,362,366,379,380,381,384,355,0]),([w34,w40,w59,w79,w91,w94,w96],[14,9,15,46,61,11,18,51,4,12,259,366,447,436,362,440,378,0]),([w9,w40,w49,w55,w59,w79,w96],[90,9,15,60,12,35,13,24,32,14,10,19,44,2,11,227,351,483,550,396,409]),([w40,w49,w59,w77,w79,w91,w96],[11,1,2,14,15,31,41,3,25,75,13,378,552,483,462,345,299,288,384,402,448,362,310,555,0]),([w25,w40,w49,w59,w79,w91,w96,w107],[5,1,16,15,47,8,2,18,14,11,12,25,48,22,26,158,86,7,33,4,43,9,351,345,415,422,310,299,575,362,0]),([w40,w49,w59,w75,w79,w89,w96],[30,50,31,15,1,11,3,2,42,56,46,49,75,37,351,603,366,346,378,307,359,0]),([w9,w40,w49,w56,w59,w79,w96],[3,9,15,13,8,24,12,57,37,10,30,34,60,2,31,227,483,626,396,409,0]),([w40,w49,w59,w60,w79,w91,w96],[6,16,5,2,14,19,1,8,17,10,74,22,11,86,12,15,228,459,470,402,371,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x13_ok : K true stop_T stop_t 6 stop_D6 stop_G7x13 = true := rfl
noncomputable def stop_G7x14 : List StP := [([w49,w55,w59,w79,w91,w96,w100],[32,90,64,13,60,7,1,50,24,12,11,2,69,40,6,227,240,302,239,288,289,305]),([w40,w49,w59,w75,w79,w94,w96],[30,50,31,15,11,1,3,2,220,42,46,49,14,75,12,351,483,551,366,345,443,378,307,0]),([w40,w49,w59,0xff000f00ff000f00,w79,w91,w96],[3,6,11,41,13,20,4,15,25,21,50,227,483,566,565,402,370]),([w9,w25,w40,w49,w59,w79,w96],[81,60,35,47,14,30,75,31,1,15,37,12,74,11,10,228,351,409,396,366])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x14_ok : K true stop_T stop_t 6 stop_D6 stop_G7x14 = true := rfl
noncomputable def stop_G7x15 : List StP := [([w36,w40,w59,w79,w91,w96,w102],[28,13,3,51,32,9,18,7,4,2,14,56,71,8,6,228,476,488,0]),([w36,w40,w59,w79,w91,w96,w107],[29,5,28,1,42,15,7,47,14,18,26,2,78,3,9,476,276,472,351,345,415,459,483,0]),([w40,w49,w59,w75,w79,w105],[30,29,50,31,1,15,181,42,60,7,43,3,58,12,351,334,538,378,366,307,0]),([w40,w49,w59,w75,w79,w96,w111],[30,29,50,42,1,7,198,20,105,60,3,139,14,46,12,351,483,307,366,620,345,346,538,0]),([w5,w9,w40,w49,w59,w79,w96],[13,8,44,14,32,9,15,3,46,139,29,7,12,114,10,564,366,630])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x15_ok : K true stop_T stop_t 6 stop_D6 stop_G7x15 = true := rfl
noncomputable def stop_G7x16 : List StP := [([w40,w49,w59,w79,w91,w96,0xfffffffff0f00000],[90,51,4,19,8,13,46,16,17,12,227,366,547]),([w40,w49,w59,w79,w91,w96,0xffffffff0000f0f0],[3,46,4,13,11,17,41,12,9,10,30,31,33,227,483,567,569]),([w40,w49,w59,w79,w91,w96,w105],[29,4,18,1,47,8,20,46,3,310,366,286,334,596,288,347,362,0]),([w40,w49,w59,w79,w91,w96,w97],[16,8,14,13,20,30,15,29,17,22,7,9,228,286,628,627,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x16_ok : K true stop_T stop_t 6 stop_D6 stop_G7x16 = true := rfl
noncomputable def stop_G7x17 : List StP := [([w40,w59,w74,w79,w91,w96,w111],[14,22,4,1,70,17,81,20,19,3,8,23,16,9,406,229,431,345,433,0]),([w40,0xccff0000ccff0000,w59,w79,w91,w96],[51,18,19,61,3,15,1,4,2,28,24,258,351,435,0]),([w34,w40,w59,w79,w91,w96,w111],[7,5,19,38,20,1,60,3,4,46,78,61,81,107,9,258,440,460,433,346,459]),([w40,w43,w59,w79,w91,w96],[5,8,26,6,7,10,15,19,53,32,14,3,23,13,62,275,269,351,409,378,472,0]),([w9,w40,w49,w59,w79,w96,w97],[14,11,13,44,37,15,60,30,20,46,16,48,80,7,9,228,286,627,628,0]),([w40,w49,w59,w79,w91,w107,w111],[8,14,1,3,81,16,59,19,15,29,43,95,10,181,80,4,33,114,12,406,538,642,643,596,0]),([w40,w49,0xf0f0f0f0f0f00000,w59,w79,w91,w96],[90,19,46,4,12,1,17,30,8,6,32,22,199,346,548,649,648,483,402]),([w40,w49,0xf0f0f0f00000f0f0,w59,w79,w91,w96],[3,9,46,4,17,12,11,346,366,653,568,654])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x17_ok : K true stop_T stop_t 6 stop_D6 stop_G7x17 = true := rfl
noncomputable def stop_G7x18 : List StP := [([w36,w40,w54,w59,w79,w91,w96],[51,19,47,26,10,28,17,23,2,48,6,8,4,84,378,228,480,356,276,0]),([w36,w40,w59,w79,w90,w91,w96],[5,56,9,18,8,4,32,19,6,1,28,3,84,7,17,33,271,482,362,351,345,481,349,483,0]),([w9,w36,w40,w59,w79,w96],[5,11,9,15,10,32,28,7,26,13,3,88,2,14,4,53,282,396,228,483,472,378,370,409,0]),([w40,w49,w59,w75,w79,w96,w105],[30,7,13,50,60,139,42,46,3,44,351,286,334,366,346,0]),([w40,w49,w59,w79,w91,w105],[29,18,19,4,15,95,1,59,8,14,43,7,3,366,334,378,538,596,310,307,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x18_ok : K true stop_T stop_t 6 stop_D6 stop_G7x18 = true := rfl
noncomputable def stop_D7 : BTree StP := (BN (BN (BN (BN (BN (BN (BL stop_G7x0) (BL stop_G7x1)) (BN (BL stop_G7x2) (BL stop_G7x3))) (BN (BL stop_G7x4) (BN (BL stop_G7x5) (BL stop_G7x6)))) (BL [])) (BL stop_G7x7)) (BN (BN (BN (BN (BL stop_G7x8) (BL stop_G7x9)) (BL stop_G7x10)) (BN (BL stop_G7x11) (BL stop_G7x12))) (BN (BN (BL stop_G7x13) (BL stop_G7x14)) (BN (BN (BL stop_G7x15) (BL stop_G7x16)) (BN (BL stop_G7x17) (BL stop_G7x18))))))
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_G7x0_ok) (LL stop_B stop_W stop_I6 stop_G7x1_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x2_ok) (LL stop_B stop_W stop_I6 stop_G7x3_ok))) (LN (LL stop_B stop_W stop_I6 stop_G7x4_ok) (LN (LL stop_B stop_W stop_I6 stop_G7x5_ok) (LL stop_B stop_W stop_I6 stop_G7x6_ok)))) levelEmpty) (LL stop_B stop_W stop_I6 stop_G7x7_ok)) (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_G7x8_ok) (LL stop_B stop_W stop_I6 stop_G7x9_ok)) (LL stop_B stop_W stop_I6 stop_G7x10_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x11_ok) (LL stop_B stop_W stop_I6 stop_G7x12_ok))) (LN (LN (LL stop_B stop_W stop_I6 stop_G7x13_ok) (LL stop_B stop_W stop_I6 stop_G7x14_ok)) (LN (LN (LL stop_B stop_W stop_I6 stop_G7x15_ok) (LL stop_B stop_W stop_I6 stop_G7x16_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x17_ok) (LL stop_B stop_W stop_I6 stop_G7x18_ok))))))
noncomputable def stop_G8x0 : List StP := [([w49,w59,w79,w91,w96,w100],[8,1,4,2,20,17,7,83,30,11,3,18,22,40,64,6,224,299,286,288,289,223,0]),([w40,w49,w59,w75,w79,w96],[5,1,8,6,12,42,7,29,50,31,20,2,15,25,3,22,13,34,370,320,286,351,409,0]),([w9,w40,w49,w59,w79,w91,w96],[14,8,15,31,17,10,7,3,32,47,4,22,13,34,483,409,323,228,443,378,629,402,370,0]),([w17,w40,w49,w59,w79,w91,w96],[51,18,19,1,4,3,2,12,15,17,34,286,366,631,632,402,370,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x0_ok : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
noncomputable def stop_G8x1 : List StP := [([w40,w49,w59,w79,w91,w96,w102],[5,1,4,2,17,12,35,31,56,3,13,19,25,27,33,6,390,576,299,228,286,362,351,483,0]),([w40,w49,w59,w75,w79,w91,w96],[29,10,19,42,7,15,18,50,13,3,22,17,94,351,320,443,307,378,370,366,402,409,299,0]),([w40,w49,w59,w79,w91,w95,w96],[7,5,6,10,17,31,3,12,2,22,32,94,4,15,286,483,411,621,402,409,0]),([w9,w40,w49,w59,w79,w96],[5,1,11,9,15,12,34,7,60,2,20,3,13,37,44,14,4,25,409,323,286,483,370,0]),([w40,w49,w59,w79,w91,w96,w107],[5,7,20,183,10,29,80,47,2,18,3,22,9,443,299,415,636,346,402,351,483,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x1_ok : K true stop_T stop_t 7 stop_D7 stop_G8x1 = true := rfl
noncomputable def stop_G8x2 : List StP := [([w40,w59,w74,w79,w91,w96],[5,4,2,6,19,23,70,10,20,22,15,14,18,54,16,3,8,24,13,257,402,366,229,222,0]),([w34,w40,w59,w79,w91,w96],[5,60,12,9,15,10,61,107,29,7,2,19,20,4,13,3,18,260,402,286,366,222,0]),([w40,w49,w54,w59,w79,w91,w96],[5,1,2,6,20,17,35,31,47,51,25,3,62,27,13,4,84,354,296,345,443,506,378,351,483,225,402,349,299,0]),([w40,w49,w59,w79,w90,w91,w96],[5,31,20,50,60,29,6,10,32,2,18,3,84,7,17,33,19,286,361,525,346,362,402,349,351,483,0]),([w15,w40,w49,w59,w79,w91,w96],[3,31,20,17,60,15,29,10,18,2,7,4,36,286,348,529,345,402,354,483,351,0]),([w24,w40,w49,w59,w79,w91,w96],[5,1,2,9,15,20,32,35,16,13,14,17,12,25,3,27,50,36,301,349,381,346,300,443,351,362,483,402,354,378,0]),([w1,w40,w49,w59,w79,w91,w96],[5,1,17,12,4,2,35,106,56,3,9,25,27,87,105,318,393,299,346,345,443,351,483,402,0]),([w2,w40,w49,w59,w79,w91,w96],[7,5,13,20,183,29,9,47,18,2,4,15,25,3,6,22,147,19,286,430,646,227,351,483,381,378,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x2_ok : K true stop_T stop_t 7 stop_D7 stop_G8x2 = true := rfl
noncomputable def stop_G8x3 : List StP := [([w36,w40,w59,w79,w91,w96],[5,8,4,9,10,28,17,15,29,19,7,26,16,53,32,2,13,3,14,277,402,483,351,276,222,0]),([w40,w49,w55,w59,w79,w91,w96],[90,17,19,1,35,60,15,32,20,13,16,25,24,11,2,69,351,305,227,366,388,402,443,299,0]),([w40,w49,w59,w79,w91,w94,w96],[5,6,4,140,29,10,75,17,31,15,16,14,13,69,8,12,46,483,380,313,362,345,561,402,383,443,381,0]),([w8,w40,w49,w59,w79,w91,w96],[3,4,9,140,29,17,15,20,10,13,16,8,2,86,483,388,314,227,402,367,443,299,0]),([w25,w40,w49,w59,w79,w91,w96],[17,18,81,1,60,35,2,16,31,15,11,12,14,75,86,46,351,316,362,366,345,573,380,402,443,378,0]),([w40,w49,w59,w79,w91,w96,w111],[5,8,4,200,17,10,20,7,3,81,22,46,16,9,483,432,647,299,286,381,402,0]),([w5,w40,w49,w59,w79,w91,w96],[17,18,11,13,16,20,9,10,7,3,46,15,19,22,351,299,651,286,366,378,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x3_ok : K true stop_T stop_t 7 stop_D7 stop_G8x3 = true := rfl
noncomputable def stop_D8 : BTree StP := (BN (BN (BN (BN (BN (BL stop_G8x0) (BL stop_G8x1)) (BL stop_G8x2)) (BL [])) (BL [])) (BL stop_G8x3))
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I7 stop_G8x0_ok) (LL stop_B stop_W stop_I7 stop_G8x1_ok)) (LL stop_B stop_W stop_I7 stop_G8x2_ok)) levelEmpty) levelEmpty) (LL stop_B stop_W stop_I7 stop_G8x3_ok))
noncomputable def stop_G9x0 : List StP := [([w40,w49,w59,w79,w91,w96],[5,1,8,4,2,6,17,19,20,7,29,15,18,13,16,25,3,14,22,222,223,299,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G9x0_ok : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
noncomputable def stop_D9 : BTree StP := (BL stop_G9x0)
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LL stop_B stop_W stop_I8 stop_G9x0_ok)
theorem stop_L : LowN true stop_R stop_T 10 := lowSearchT stop_B stop_I9 24 rfl

def target (x : Fin 6 → Bool) : Bool :=
  (18226068726993978709 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)

def inputWords : List Sig := rootsW [0,1,2,3,4,5]
def raw : Sig := W 0xfcf000f0fc550555
def sample (r : Row) (i : Fin 6) : Bool := bit r (inputWords.getD i.val zero)

theorem sampled (r : Row) : List.ofFn (sample r) = inputWords.map (bit r) := by
  have h : List.ofFn (fun i : Fin 6 => inputWords.getD i.val zero) = inputWords := rfl
  rw [← h, List.map_ofFn]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem sampleOK : ∀ r : Row, bit r raw = target (sample r) := by
  unfold target
  decide +kernel

theorem executeGoal (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    (execute C.gates inputWords).getD C.output zero = raw := by
  apply bit_ext
  intro r
  have h : bit r ((execute C.gates inputWords).getD C.output zero) =
      (C.wires (List.ofFn (sample r))).getD C.output false := by
    rw [← b_read, execute_bits _ _ _ (fun g hg => (legal g hg).1), sampled]
    rfl
  exact h.trans ((correct (sample r)).trans (sampleOK r).symm)

theorem gatePartition (gs : List Gate) :
    gs.countP isNot + gs.countP (fun g => !isNot g) = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    cases isNot g <;> simp <;> omega

set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target t) : 12 ≤ t := by
  obtain ⟨C, legal, length, correct⟩ := h
  change C.gates.length ≤ t at length
  have goal := executeGoal C legal correct
  have nots : 2 ≤ C.gates.countP isNot := by
    let r0 : Row := ⟨0, by decide⟩
    let r1 : Row := ⟨1, by decide⟩
    let r2 : Row := ⟨37, by decide⟩
    let r3 : Row := ⟨45, by decide⟩
    have h0 : wiresLe r0 r1 inputWords := wiresLe_of_all (by decide +kernel)
    have h1 : wiresLe r1 r2 inputWords := wiresLe_of_all (by decide +kernel)
    have h2 : wiresLe r2 r3 inputWords := wiresLe_of_all (by decide +kernel)
    have b0 : bit r0 raw = true := by decide +kernel
    have b1 : bit r1 raw = false := by decide +kernel
    have b2 : bit r2 raw = true := by decide +kernel
    have b3 : bit r3 raw = false := by decide +kernel
    exact two_drops_implies_two_nots (fun g hg => (legal g hg).1) h0 h1 h2 b0 b1 b2 b3 goal
  have bp := baseOK_ok stop_B
  have normalized : nrm true raw = W stop_T := by decide +kernel
  have represented := get_rep (u := true) (execute C.gates inputWords) C.output
  rw [goal] at represented
  unfold Repr at represented
  rw [normalized] at represented
  obtain ⟨b, S, hb, live, subset⟩ := extract (u := true) C.gates inputWords legal (by simp) bp.prop
    (represented.resolve_right (fun hc => hc bp.prop))
  have plain : inputWords.all plainWord = true := bp.plainR
  rw [nrm_map plain] at subset
  have eq : S = inputWords.toFinset := by
    ext a
    constructor
    · exact fun ha => List.mem_toFinset.mpr (subset a ha)
    · intro ha
      obtain ⟨r, s, diff, only⟩ := bp.ess a (List.mem_toFinset.mp ha)
      exact raw_required live inputWords a subset r s diff only
  have steps := list_run (eq ▸ live) inputWords bp.nodup rfl
  obtain ⟨p, bank, run, hit, cost⟩ := contraction (observe_proper bp.prop) steps
    (inputWords.map observe) Reach.start (fun _ hw => Or.inl hw)
  have bound := stop_L p bank run hit
  have part := gatePartition C.gates
  omega

def witness : Circuit := ⟨[⟨.and, [2,5]⟩,⟨.and, [3,4]⟩,⟨.or, [1,2]⟩,⟨.and, [8,7]⟩,⟨.or, [2,4]⟩,⟨.and, [3,10]⟩,⟨.or, [0,5]⟩,⟨.not, [12]⟩,⟨.or, [6,13]⟩,⟨.not, [11]⟩,⟨.and, [14,15]⟩,⟨.or, [9,16]⟩], 17⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 12 := by
  refine ⟨witness, by simp [PEqualNP.MetaComplexity.FanInTwo, witness], by decide, ?_⟩
  decide +kernel

end LB
end PEqualNP.Outside.V_meta_130053__k12

theorem PEqualNP.Outside.V_meta_130053__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18226068726993978709 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18226068726993978709 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130053__k12.LB.upper, PEqualNP.Outside.V_meta_130053__k12.LB.lower⟩
