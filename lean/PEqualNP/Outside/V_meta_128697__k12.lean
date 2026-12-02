import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128697__k12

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

def w0 : Nat := 0x0000000033223322
def w1 : Nat := 0x00000000cccccccc
def w2 : Nat := 0x00000000eeeeeeee
def w3 : Nat := 0x00000000fcfcfcfc
def w4 : Nat := 0x00000000ffaaffaa
def w5 : Nat := 0x00000000fffff0f0
def w6 : Nat := 0x0000cccc0000cccc
def w7 : Nat := 0x0000eeee0000eeee
def w8 : Nat := 0x0000ffaa0000ffaa
def w9 : Nat := 0x0000ffff00000000
def w10 : Nat := 0x0000ffff0000cccc
def w11 : Nat := 0x00aa00aa00aa00aa
def w12 : Nat := 0x00ff000000ff0000
def w13 : Nat := 0x0c0c0c0c0c0c0c0c
def w14 : Nat := 0x0e0e00003f3f0000
def w15 : Nat := 0x0e0e0e0e0e0e0e0e
def w16 : Nat := 0x0f0a0f0a0f0a0f0a
def w17 : Nat := 0x0f0f00000f0f0000
def w18 : Nat := 0x0f0f0f0f0c0c0c0c
def w19 : Nat := 0x1f1f1f1f0c0c0c0c
def w20 : Nat := 0x3030303030303030
def w21 : Nat := 0x3322332233223322
def w22 : Nat := 0x3330333033303330
def w23 : Nat := 0x3333000033330000
def w24 : Nat := 0x3333333300000000
def w25 : Nat := 0x3333333333330000
def w26 : Nat := 0x4444444444444444
def w27 : Nat := 0x5555000055550000
def w28 : Nat := 0x5555111100000000
def w29 : Nat := 0x5555505055555050
def w30 : Nat := 0x5555555500000000
def w31 : Nat := 0x5555555500004444
def w32 : Nat := 0x5555555504040404
def w33 : Nat := 0x5555555544444444
def w34 : Nat := 0x5555555550505050
def w35 : Nat := 0x5555555555550000
def w36 : Nat := 0x5555555555554444
def w37 : Nat := 0x5555dddd0000cccc
def w38 : Nat := 0x5d5d5d5d0c0c0c0c
def w39 : Nat := 0xaaaaa0a0fffff0f0
def w40 : Nat := 0xaaaaaaaaaaaaaaaa
def w41 : Nat := 0xaaaaaaaacccccccc
def w42 : Nat := 0xaaaaaaaaeeeeeeee
def w43 : Nat := 0xaaaaaaaafefefefe
def w44 : Nat := 0xaaaaaaaafffffafa
def w45 : Nat := 0xaaaaeeeeaaaaeeee
def w46 : Nat := 0xaaaaffffaaaaeeee
def w47 : Nat := 0xaeaeaeaeaeaeaeae
def w48 : Nat := 0xbbbbbbbbbbbbaaaa
def w49 : Nat := 0xc0c0c0c0c0c0c0c0
def w50 : Nat := 0xcc88cc88cc88cc88
def w51 : Nat := 0xcccccccccccccccc
def w52 : Nat := 0xccccccccffeeffee
def w53 : Nat := 0xccccffeeccccffee
def w54 : Nat := 0xccccffffcccccccc
def w55 : Nat := 0xddddddddcccccccc
def w56 : Nat := 0xe0e0e0e0e0e0e0e0
def w57 : Nat := 0xeeeeeeeeeeeeeeee
def w58 : Nat := 0xf0a0f0a0f0a0f0a0
def w59 : Nat := 0xf0f0f0f0c0c0c0c0
def w60 : Nat := 0xf0f0f0f0f0f0f0f0
def w61 : Nat := 0xf1f1f1f1c0c0c0c0
def w62 : Nat := 0xf5f5f0f0f5f5f0f0
def w63 : Nat := 0xfafafafafafafafa
def w64 : Nat := 0xfbfbfbfbeaeaeaea
def w65 : Nat := 0xfcfcfcfcfcfcfcfc
def w66 : Nat := 0xff00ff00ff00ff00
def w67 : Nat := 0xff00ffccff00ffcc
def w68 : Nat := 0xff00ffeeff00ffee
def w69 : Nat := 0xff00ffffff00ff00
def w70 : Nat := 0xff00ffffff00ffcc
def w71 : Nat := 0xff300000ff300000
def w72 : Nat := 0xff30ff30ff30ff30
def w73 : Nat := 0xff33ff33ff00ff00
def w74 : Nat := 0xffaa0000ffaa0000
def w75 : Nat := 0xffaa0000ffaa3322
def w76 : Nat := 0xffaa3322ffaa3322
def w77 : Nat := 0xffaaffaacc88cc88
def w78 : Nat := 0xffaaffaaffaaffaa
def w79 : Nat := 0xffaaffeeffaaffee
def w80 : Nat := 0xfff00000fff00000
def w81 : Nat := 0xfff0fff0fff0fff0
def w82 : Nat := 0xfffaf0f0ffeac0c0
def w83 : Nat := 0xffff0000ffff0000
def w84 : Nat := 0xffff3333ffff0000
def w85 : Nat := 0xffff5555ffff0000
def w86 : Nat := 0xffffaaaaffffaaaa
def w87 : Nat := 0xffffccccffffcccc
def w88 : Nat := 0xffffeeeeffffeeee
def w89 : Nat := 0xfffff0f0fffff0f0
def w90 : Nat := 0xfffff1f1ffffc0c0
def w91 : Nat := 0xffffffff00000000
def w92 : Nat := 0xffffffff0000cccc
def w93 : Nat := 0xffffffff0000ffaa
def w94 : Nat := 0xffffffff0c0c0c0c
def w95 : Nat := 0xffffffff0f0a0f0a
def w96 : Nat := 0xffffffff44444444
def w97 : Nat := 0xffffffffaaaaaaaa
def w98 : Nat := 0xffffffffcc88cc88
def w99 : Nat := 0xffffffffcccccccc
def w100 : Nat := 0xffffffffeeeeeeee
def w101 : Nat := 0xfffffffff0f0f0f0
def w102 : Nat := 0xffffffffffff0000
def w103 : Nat := 0xffffffffffffcccc
def s0_T : Nat := 0x2e2e2e2e2e2e2e2e
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := rfl
def s0_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_Y : ∀ q ∈ s0_Z, SliceN true s0_R s0_T q := by
  intro q h; cases h
def s0_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s0_t : Tabs := (0,6,s0_C.map (mkCut true s0_Z),(RN (RN (RN (RL (1,0)) (RL (2,6))) (RL (1,7))) (RN (RN (RL (1,4)) (RL (5,6))) (RL (2,0)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_W : TabsP true s0_R s0_T s0_t := ⟨cutsGoodT s0_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s0_D1 : BTree StP := BL []
theorem s0_I1 : LevelNT true s0_T 1 s0_D1 := levelEmpty
noncomputable def s0_G2x0 : List StP := [([w40,w51,w60],[1,4,5,6,2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_G2x0_ok : K true s0_T s0_t 1 s0_D1 s0_G2x0 = true := rfl
noncomputable def s0_D2 : BTree StP := (BL s0_G2x0)
theorem s0_I2 : LevelNT true s0_T 2 s0_D2 := (LL s0_B s0_W s0_I1 s0_G2x0_ok)
theorem s0_L : LowN true s0_R s0_T 3 := lowSearchT s0_B s0_I2 0 rfl
def s1_T : Nat := 0x024e024e024e024e
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := [(0x0000000000000f0f,3,[0,1,3]),(0x00000000000000ff,3,[1,0,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s1_Y : ∀ q ∈ s1_Z, SliceN true s1_R s1_T q := by
  unfold s1_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s1_B s0_B s0_L rfl,mkSlice (w := 0) s1_B s0_B s0_L rfl,by simp⟩
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def s1_t : Tabs := (2,12,s1_C.map (mkCut true s1_Z),(RN (RN (RN (RN (RL (1,0)) (RL (6,4))) (RL (3,7))) (RN (RN (RL (1,5)) (RL (9,8))) (RL (6,7)))) (RN (RN (RN (RL (2,0)) (RL (6,14))) (RL (3,11))) (RN (RN (RL (2,10)) (RL (9,13))) (RL (9,11))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s1_D2 : BTree StP := BL []
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := levelEmpty
noncomputable def s1_G3x0 : List StP := [([0x0a0a0a0a0a0a0a0a,w40,w51,w66],[2,8,4,6,1]),([0x00cc00cc00cc00cc,w40,w51,w60],[1,7,3,5,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s1_G3x0_ok : K true s1_T s1_t 2 s1_D2 s1_G3x0 = true := rfl
noncomputable def s1_D3 : BTree StP := (BL s1_G3x0)
theorem s1_I3 : LevelNT true s1_T 3 s1_D3 := (LL s1_B s1_W s1_I2 s1_G3x0_ok)
noncomputable def s1_G4x0 : List StP := [([w40,w51,w60,w66],[1,2,3,4,8,7,6,5,10,11,9,12,13,14,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s1_G4x0_ok : K true s1_T s1_t 3 s1_D3 s1_G4x0 = true := rfl
noncomputable def s1_D4 : BTree StP := (BL s1_G4x0)
theorem s1_I4 : LevelNT true s1_T 4 s1_D4 := (LL s1_B s1_W s1_I3 s1_G4x0_ok)
theorem s1_L : LowN true s1_R s1_T 5 := lowSearchT s1_B s1_I4 0 rfl
def s2_T : Nat := 0x2efe2efe2efe2efe
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := [(0x0000000000005555,3,[1,2,3]),(0x000000000000ff00,3,[0,1,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s2_Y : ∀ q ∈ s2_Z, SliceN true s2_R s2_T q := by
  unfold s2_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s2_B s0_B s0_L rfl,mkSlice (w := 8) s2_B s0_B s0_L rfl,by simp⟩
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def s2_t : Tabs := (2,11,s2_C.map (mkCut true s2_Z),(RN (RN (RN (RN (RL (2,0)) (RL (7,15))) (RL (13,12))) (RN (RN (RL (4,0)) (RL (11,15))) (RL (2,14)))) (RN (RN (RN (RL (1,0)) (RL (10,14))) (RL (13,15))) (RN (RL (4,12)) (RL (6,14))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s2_D2 : BTree StP := BL []
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := levelEmpty
noncomputable def s2_G3x0 : List StP := [([w51,w57,w60,w66],[3,10,4,8,1]),([w40,w51,0xf000f000f000f000,w60],[2,1,6,5,7])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s2_G3x0_ok : K true s2_T s2_t 2 s2_D2 s2_G3x0 = true := rfl
noncomputable def s2_D3 : BTree StP := (BL s2_G3x0)
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := (LL s2_B s2_W s2_I2 s2_G3x0_ok)
noncomputable def s2_G4x0 : List StP := [([w40,w51,w60,w66],[2,1,6,3,11,4,5,9,12,13,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s2_G4x0_ok : K true s2_T s2_t 3 s2_D3 s2_G4x0 = true := rfl
noncomputable def s2_D4 : BTree StP := (BL s2_G4x0)
theorem s2_I4 : LevelNT true s2_T 4 s2_D4 := (LL s2_B s2_W s2_I3 s2_G4x0_ok)
theorem s2_L : LowN true s2_R s2_T 5 := lowSearchT s2_B s2_I4 0 rfl
def s3_T : Nat := 0xa8eca8eca8eca8ec
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s3_Y : ∀ q ∈ s3_Z, SliceN true s3_R s3_T q := by
  intro q h; cases h
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s3_t : Tabs := (0,8,s3_C.map (mkCut true s3_Z),(RN (RN (RN (RL (2,0)) (RL (5,4))) (RN (RL (2,10)) (RL (11,1)))) (RN (RN (RL (2,4)) (RL (5,9))) (RN (RL (5,1)) (RL (11,10))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s3_D2 : BTree StP := BL []
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := levelEmpty
noncomputable def s3_G3x0 : List StP := [([w40,w51,w60,w66],[1,8,5,4,3,2,7,6])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s3_G3x0_ok : K true s3_T s3_t 2 s3_D2 s3_G3x0 = true := rfl
noncomputable def s3_D3 : BTree StP := (BL s3_G3x0)
theorem s3_I3 : LevelNT true s3_T 3 s3_D3 := (LL s3_B s3_W s3_I2 s3_G3x0_ok)
theorem s3_L : LowN true s3_R s3_T 4 := lowSearchT s3_B s3_I3 0 rfl
def s4_T : Nat := 0x03aa03aa03aa03aa
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s4_slice : SliceN true s4_R s4_T (0x0000000000000f0f,3,[0,3,1]) := mkSlice (w := 0) s4_B s0_B s0_L rfl
theorem s4_L : LowN true s4_R s4_T 4 := lowProjected (k := 3) s4_B s4_slice (by decide)
def s5_T : Nat := 0x003faeae003faeae
def s5_R : List Nat := [0,1,2,3,4]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,16,24),(4,0,16)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := [(0x0000000055555555,5,[1,4,2,3]),(0x0000000000ff00ff,5,[0,4,1,2]),(0x00000000cccccccc,4,[4,2,3,0]),(0x0000000003030303,3,[0,4,3]),(0x00000000f0f0f0f0,4,[0,1,3,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s5_Y : ∀ q ∈ s5_Z, SliceN true s5_R s5_T q := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s5_B s1_B s1_L rfl,mkSlice (w := 0) s5_B s2_B s2_L rfl,phaseSlice (w := 2) (flip := true) s3_B s3_L rfl,mkSlice (w := 0) s5_B s0_B s0_L rfl,mkSlice (w := 4) s5_B s4_B s4_L rfl,by simp⟩
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (0,[])) (RL (4,[]))) (RL (1,[(2,2,3)]))) (RN (RN (RL (1,[(2,0,1)])) (RL (1,[]))) (RL (3,[])))) (RN (RN (RN (RL (1,[(1,0,1)])) (RL (0,[(2,0,2)]))) (RL (2,[]))) (RN (RN (RL (0,[(0,0,2)])) (RL (0,[(2,1,3)]))) (RL (1,[(0,2,3)])))))
def s5_t : Tabs := (12,48,s5_C.map (mkCut true s5_Z),(RN (RN (RN (RN (RN (RN (RL (2,0)) (RL (3,24))) (RL (9,24))) (RN (RN (RL (7,22)) (RL (10,6))) (RL (5,6)))) (RN (RN (RN (RL (16,24)) (RL (5,29))) (RL (20,28))) (RN (RN (RL (19,23)) (RL (16,29))) (RL (1,6))))) (RN (RN (RN (RN (RL (1,0)) (RL (5,24))) (RL (16,26))) (RN (RN (RL (10,26)) (RL (13,6))) (RL (16,28)))) (RN (RN (RN (RL (18,26)) (RL (9,4))) (RL (1,8))) (RN (RN (RL (9,0)) (RL (18,23))) (RL (2,14)))))) (RN (RN (RN (RN (RN (RL (2,6)) (RL (5,22))) (RL (16,25))) (RN (RN (RL (7,23)) (RL (10,8))) (RL (10,14)))) (RN (RN (RN (RL (7,6)) (RL (7,0))) (RL (1,4))) (RN (RN (RL (1,25)) (RL (17,23))) (RL (2,8))))) (RN (RN (RN (RN (RL (16,22)) (RL (5,25))) (RL (17,25))) (RN (RN (RL (18,22)) (RL (16,27))) (RL (21,23)))) (RN (RN (RN (RL (2,26)) (RL (10,0))) (RL (1,24))) (RN (RN (RL (9,8)) (RL (20,22))) (RL (3,22))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s5_D3 : BTree StP := BL []
theorem s5_I3 : LevelNT true s5_T 3 s5_D3 := levelEmpty
noncomputable def s5_G4x0 : List StP := [([w49,w51,w66,w83,w86],[2,1,9,3,17,6,4,41,31,30,40,23,15,11]),([w13,w51,w66,w83,w86],[7,2,4,12,9,5,17,3,1,38,15,11]),([w12,w51,w60,w83,w86],[1,2,5,24,3,19,27,9,4,33,25,35,22,8,51]),([0x00ff00aa00ff00aa,w51,w60,w83,w86],[1,2,5,9,15,19,27,24,3,4,34,43,32,39,8]),([w12,w40,w49,w51,w83],[3,5,8,6,14,12,2,18,19,1,10,4]),([w12,w13,w40,w51,w83],[3,2,4,12,5,8,14,18,7,10,47,1,29]),([w12,0xaaffaaaaaaffaaaa,w51,w60,w83],[1,2,3,8,18,14,5,44,45,9,25,22,4,36])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s5_G4x0_ok : K true s5_T s5_t 3 s5_D3 s5_G4x0 = true := rfl
noncomputable def s5_D4 : BTree StP := (BL s5_G4x0)
theorem s5_I4 : LevelNT true s5_T 4 s5_D4 := (LL s5_B s5_W s5_I3 s5_G4x0_ok)
noncomputable def s5_G5x0 : List StP := [([w51,w60,w66,w83,w86],[1,2,5,48,17,9,3,6,12,7,21,16,11,50,49,0]),([w40,w49,w51,w66,w83],[6,10,7,11,2,1,20,13,16,26,4,42,55,52,54,56,0]),([w13,w40,w51,w66,w83],[7,11,6,10,2,13,4,20,16,1,26,46,55,53,58,54,0]),([w12,w40,w51,w60,w83],[3,1,28,2,13,5,8,37,6,20,7,21,10,60,59,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s5_G5x0_ok : K true s5_T s5_t 4 s5_D4 s5_G5x0 = true := rfl
noncomputable def s5_D5 : BTree StP := (BL s5_G5x0)
theorem s5_I5 : LevelNT true s5_T 5 s5_D5 := (LL s5_B s5_W s5_I4 s5_G5x0_ok)
noncomputable def s5_G6x0 : List StP := [([w40,w51,w60,w66,w83],[3,1,2,5,11,28,13,10,6,7,21,23,59,49,55,54,57,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s5_G6x0_ok : K true s5_T s5_t 5 s5_D5 s5_G6x0 = true := rfl
noncomputable def s5_D6 : BTree StP := (BL s5_G6x0)
theorem s5_I6 : LevelNT true s5_T 6 s5_D6 := (LL s5_B s5_W s5_I5 s5_G6x0_ok)
theorem s5_L : LowN true s5_R s5_T 7 := lowSearchT s5_B s5_I6 0 rfl
def s6_T : Nat := 0x6666666666666666
def s6_R : List Nat := [0,1]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_Y : ∀ q ∈ s6_Z, SliceN true s6_R s6_T q := by
  intro q h; cases h
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s6_t : Tabs := (0,4,s6_C.map (mkCut true s6_Z),(RN (RN (RL (1,0)) (RL (2,0))) (RN (RL (1,3)) (RL (2,3)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s6_D1 : BTree StP := BL []
theorem s6_I1 : LevelNT true s6_T 1 s6_D1 := levelEmpty
noncomputable def s6_G2x0 : List StP := [([w40,w51],[1,4,3,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_G2x0_ok : K true s6_T s6_t 1 s6_D1 s6_G2x0 = true := rfl
noncomputable def s6_D2 : BTree StP := (BL s6_G2x0)
theorem s6_I2 : LevelNT true s6_T 2 s6_D2 := (LL s6_B s6_W s6_I1 s6_G2x0_ok)
theorem s6_L : LowN true s6_R s6_T 3 := lowSearchT s6_B s6_I2 0 rfl
def s7_T : Nat := 0x6e6e6e6e6e6e6e6e
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_slice : SliceN true s7_R s7_T (0x00000000000000f0,3,[0,1]) := mkSlice (w := 4) s7_B s6_B s6_L rfl
theorem s7_L : LowN true s7_R s7_T 4 := lowProjected (k := 3) s7_B s7_slice (by decide)
def s8_T : Nat := 0x3efe3efe3efe3efe
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s8_slice : SliceN true s8_R s8_T (0x0000000000005555,4,[1,2,3]) := mkSlice (w := 0) s8_B s7_B s7_L rfl
theorem s8_L : LowN true s8_R s8_T 5 := lowProjected (k := 4) s8_B s8_slice (by decide)
def s9_T : Nat := 0x003fccee003fccee
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,18,22),(3,1,9),(4,0,16)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_slice : SliceN true s9_R s9_T (0x0000000000ff00ff,5,[0,1,4,2]) := mkSlice (w := 0) s9_B s8_B s8_L rfl
theorem s9_L : LowN true s9_R s9_T 6 := lowProjected (k := 5) s9_B s9_slice (by decide)
def s10_T : Nat := 0x3e3e3e3e3e3e3e3e
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_slice : SliceN true s10_R s10_T (0x0000000000000055,3,[1,2]) := mkSlice (w := 0) s10_B s6_B s6_L rfl
theorem s10_L : LowN true s10_R s10_T 4 := lowProjected (k := 3) s10_B s10_slice (by decide)
def s11_T : Nat := 0x03ce03ce03ce03ce
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_slice : SliceN true s11_R s11_T (0x0000000000000f0f,4,[0,1,3]) := mkSlice (w := 0) s11_B s10_B s10_L rfl
theorem s11_L : LowN true s11_R s11_T 5 := lowProjected (k := 4) s11_B s11_slice (by decide)
def s12_T : Nat := 0x0606060606060606
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_slice : SliceN true s12_R s12_T (0x000000000000000f,3,[0,1]) := mkSlice (w := 0) s12_B s6_B s6_L rfl
theorem s12_L : LowN true s12_R s12_T 4 := lowProjected (k := 3) s12_B s12_slice (by decide)
def s13_T : Nat := 0x06fe06fe06fe06fe
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,3,11)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := [(0x0000000000003333,3,[0,2,3]),(0x0000000000005555,3,[1,2,3]),(0x0000000000000f0f,4,[0,1,3]),(0x000000000000ff00,4,[0,1,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_Y : ∀ q ∈ s13_Z, SliceN true s13_R s13_T q := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s13_B s0_B s0_L rfl,mkSlice (w := 0) s13_B s0_B s0_L rfl,mkSlice (w := 0) s13_B s7_B s7_L rfl,mkSlice (w := 8) s13_B s12_B s12_L rfl,by simp⟩
def s13_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RN (RL (1,[])) (RL (3,[]))))
def s13_t : Tabs := (4,9,s13_C.map (mkCut true s13_Z),(RN (RN (RN (RN (RL (1,0)) (RL (10,14))) (RL (4,12))) (RN (RL (3,11)) (RL (9,13)))) (RN (RN (RL (2,0)) (RL (9,11))) (RN (RL (4,0)) (RL (10,11))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGoodT s13_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s13_D3 : BTree StP := BL []
theorem s13_I3 : LevelNT true s13_T 3 s13_D3 := levelEmpty
noncomputable def s13_G4x0 : List StP := [([w40,w51,w57,w60,w66],[7,5,3,4,6,8,1,2,9,10])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_G4x0_ok : K true s13_T s13_t 3 s13_D3 s13_G4x0 = true := rfl
noncomputable def s13_D4 : BTree StP := (BL s13_G4x0)
theorem s13_I4 : LevelNT true s13_T 4 s13_D4 := (LL s13_B s13_W s13_I3 s13_G4x0_ok)
noncomputable def s13_G5x0 : List StP := [([w40,w51,w60,w66],[1,2,4,6,8,7,5,3,9,13,12,10,11,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_G5x0_ok : K true s13_T s13_t 4 s13_D4 s13_G5x0 = true := rfl
noncomputable def s13_D5 : BTree StP := (BL s13_G5x0)
theorem s13_I5 : LevelNT true s13_T 5 s13_D5 := (LL s13_B s13_W s13_I4 s13_G5x0_ok)
theorem s13_L : LowN true s13_R s13_T 6 := lowSearchT s13_B s13_I5 0 rfl
def s14_T : Nat := 0xeac8eac8eac8eac8
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_Y : ∀ q ∈ s14_Z, SliceN true s14_R s14_T q := by
  intro q h; cases h
def s14_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s14_t : Tabs := (0,9,s14_C.map (mkCut true s14_Z),(RN (RN (RN (RN (RL (3,1)) (RL (9,12))) (RL (6,10))) (RN (RL (6,2)) (RL (9,0)))) (RN (RN (RL (3,2)) (RL (6,12))) (RN (RL (6,4)) (RL (9,1))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_W : TabsP true s14_R s14_T s14_t := ⟨cutsGoodT s14_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s14_D2 : BTree StP := BL []
theorem s14_I2 : LevelNT true s14_T 2 s14_D2 := levelEmpty
noncomputable def s14_G3x0 : List StP := [([w40,w51,w60,w66],[4,2,3,8,1,9,7,6,5])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G3x0_ok : K true s14_T s14_t 2 s14_D2 s14_G3x0 = true := rfl
noncomputable def s14_D3 : BTree StP := (BL s14_G3x0)
theorem s14_I3 : LevelNT true s14_T 3 s14_D3 := (LL s14_B s14_W s14_I2 s14_G3x0_ok)
theorem s14_L : LowN true s14_R s14_T 4 := lowSearchT s14_B s14_I3 0 rfl
def s15_T : Nat := 0x07aa07aa07aa07aa
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,8,12),(3,0,8)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_slice : SliceN true s15_R s15_T (0x0000000000000f0f,4,[0,3,1]) := mkSlice (w := 0) s15_B s7_B s7_L rfl
theorem s15_L : LowN true s15_R s15_T 5 := lowProjected (k := 4) s15_B s15_slice (by decide)
def s16_T : Nat := 0x0efe0efe0efe0efe
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_slice : SliceN true s16_R s16_T (0x0000000000003333,3,[0,2,3]) := mkSlice (w := 0) s16_B s0_B s0_L rfl
theorem s16_L : LowN true s16_R s16_T 4 := lowProjected (k := 3) s16_B s16_slice (by decide)
def s17_T : Nat := 0x1a1a1a1a1a1a1a1a
def s17_R : List Nat := [0,1,2]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_slice : SliceN true s17_R s17_T (0x0000000000000033,3,[0,2]) := mkSlice (w := 0) s17_B s6_B s6_L rfl
theorem s17_L : LowN true s17_R s17_T 4 := lowProjected (k := 3) s17_B s17_slice (by decide)
def s18_T : Nat := 0x001a001a001a001a
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_slice : SliceN true s18_R s18_T (0x00000000000000ff,4,[0,1,2]) := mkSlice (w := 0) s18_B s17_B s17_L rfl
theorem s18_L : LowN true s18_R s18_T 5 := lowProjected (k := 4) s18_B s18_slice (by decide)
def s19_T : Nat := 0x002e002e002e002e
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_slice : SliceN true s19_R s19_T (0x00000000000000ff,3,[0,1,2]) := mkSlice (w := 0) s19_B s0_B s0_L rfl
theorem s19_L : LowN true s19_R s19_T 4 := lowProjected (k := 3) s19_B s19_slice (by decide)
def s20_T : Nat := 0x001a3f3a001a3f3a
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,0,8),(4,5,21)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
def s20_Z : List SliceD := [(0x0000000033333333,6,[0,2,3,4]),(0x0000000055555555,5,[2,3,1,4]),(0x00000000aaaaaaaa,4,[2,4,3,1]),(0x0000000000ff00ff,5,[0,4,1,2]),(0x000000000000ffff,4,[0,3,2,1]),(0x00000000ffff0000,5,[0,1,2,3]),(0x0000000003030303,3,[0,3,4]),(0x0000000000ff0000,4,[0,1,2]),(0x00000000000000ff,3,[0,2,1]),(0x0000000000005555,3,[3,2,1]),(0x00000000cccccccc,4,[0,3,4,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_Y : ∀ q ∈ s20_Z, SliceN true s20_R s20_T q := by
  unfold s20_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s20_B s13_B s13_L rfl,mkSlice (w := 0) s20_B s1_B s1_L rfl,phaseSlice (w := 1) (flip := true) s14_B s14_L rfl,mkSlice (w := 0) s20_B s15_B s15_L rfl,mkSlice (w := 0) s20_B s16_B s16_L rfl,mkSlice (w := 16) s20_B s18_B s18_L rfl,mkSlice (w := 0) s20_B s0_B s0_L rfl,mkSlice (w := 16) s20_B s17_B s17_L rfl,mkSlice (w := 0) s20_B s0_B s0_L rfl,mkSlice (w := 0) s20_B s0_B s0_L rfl,mkSlice (w := 2) s20_B s19_B s19_L rfl,by simp⟩
def s20_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (0,[(3,1,2)]))) (RL (5,[(1,0,3),(1,2,3)]))) (RN (RL (4,[])) (RL (8,[])))) (RN (RN (RN (RL (0,[(2,0,1)])) (RL (0,[(2,1,2)]))) (RL (0,[(1,0,2),(1,1,2),(0,5,3)]))) (RN (RL (0,[(1,1,2),(1,0,2)])) (RL (10,[]))))) (RN (RN (RN (RN (RL (0,[(1,0,1)])) (RL (0,[(1,1,2),(0,4,3)]))) (RL (1,[(0,1,3)]))) (RN (RL (6,[])) (RL (9,[])))) (RN (RN (RN (RL (3,[])) (RL (0,[(3,1,3)]))) (RL (1,[(2,1,3)]))) (RN (RL (0,[(3,1,2),(1,0,2)])) (RL (0,[(3,0,3)])))))) (RN (RN (RN (RN (RN (RL (1,[])) (RL (0,[(1,1,3)]))) (RL (0,[(1,0,2),(1,1,2),(0,4,3)]))) (RN (RL (5,[])) (RL (5,[(3,1,2)])))) (RN (RN (RN (RL (1,[(2,0,2)])) (RL (5,[(2,2,3)]))) (RL (3,[(0,1,3)]))) (RN (RL (3,[(3,2,3)])) (RL (3,[(0,0,1)]))))) (RN (RN (RN (RN (RL (2,[])) (RL (0,[(1,1,2),(2,4,3)]))) (RL (7,[]))) (RN (RL (0,[(1,0,2)])) (RL (0,[(3,1,2),(1,4,0)])))) (RN (RN (RL (0,[(2,0,2)])) (RL (0,[(1,0,2),(0,4,3)]))) (RN (RL (7,[(3,1,2)])) (RL (0,[(1,1,2)])))))))
def s20_t : Tabs := (39,70,s20_C.map (mkCut true s20_Z),(RN (RN (RN (RN (RN (RN (RN (RL (1,0)) (RL (11,6))) (RL (17,16))) (RN (RL (17,24)) (RL (17,27)))) (RN (RN (RL (1,7)) (RL (17,23))) (RN (RL (8,7)) (RL (3,0))))) (RN (RN (RN (RN (RL (20,21)) (RL (12,0))) (RL (5,14))) (RN (RL (20,22)) (RL (1,6)))) (RN (RN (RL (17,25)) (RL (4,22))) (RN (RL (10,26)) (RL (5,15)))))) (RN (RN (RN (RN (RN (RL (4,6)) (RL (11,25))) (RL (5,0))) (RN (RL (4,21)) (RL (20,6)))) (RN (RN (RL (5,7)) (RL (1,23))) (RN (RL (3,2)) (RL (4,16))))) (RN (RN (RN (RL (4,0)) (RL (10,6))) (RN (RL (1,2)) (RL (1,25)))) (RN (RN (RL (10,14)) (RL (10,2))) (RN (RL (12,7)) (RL (9,7))))))) (RN (RN (RN (RN (RN (RN (RL (5,21)) (RL (11,7))) (RL (3,6))) (RN (RL (4,7)) (RL (19,26)))) (RN (RN (RL (3,7)) (RL (17,26))) (RN (RL (1,14)) (RL (3,26))))) (RN (RN (RN (RN (RL (8,0)) (RL (12,28))) (RL (10,0))) (RN (RL (4,14)) (RL (1,16)))) (RN (RN (RL (10,24)) (RL (8,2))) (RN (RL (12,6)) (RL (8,6)))))) (RN (RN (RN (RN (RN (RL (8,24)) (RL (11,27))) (RL (5,6))) (RN (RL (17,21)) (RL (20,16)))) (RN (RN (RL (12,14)) (RL (9,25))) (RN (RL (8,21)) (RL (4,24))))) (RN (RN (RN (RL (20,28)) (RL (11,15))) (RN (RL (1,24)) (RL (1,26)))) (RN (RN (RL (8,14)) (RL (17,0))) (RN (RL (5,24)) (RL (10,7)))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_W : TabsP true s20_R s20_T s20_t := ⟨cutsGoodT s20_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s20_D2 : BTree StP := BL []
theorem s20_I2 : LevelNT true s20_T 2 s20_D2 := levelEmpty
noncomputable def s20_G3x0 : List StP := [([w20,w60,w71,w78],[24,1,5,2,7]),([w20,w60,w78,w80],[1,5,24,2,7]),([w16,w20,w66,w74],[19,4,1,7,20,26,6,22,69]),([w22,w60,w78,w80],[9,3,1,5,2,7,24,43]),([w16,w51,w74,w81],[1,19,7,3,23,28,34,14,42,24])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_G3x0_ok : K true s20_T s20_t 2 s20_D2 s20_G3x0 = true := rfl
noncomputable def s20_D3 : BTree StP := (BL s20_G3x0)
theorem s20_I3 : LevelNT true s20_T 3 s20_D3 := (LL s20_B s20_W s20_I2 s20_G3x0_ok)
noncomputable def s20_G4x0 : List StP := [([w20,w60,w72,w78,w83],[1,5,2,4,9,3,25,26,24,83,0]),([w20,w60,w78,w81,w83],[1,5,4,2,9,24,83,85,0]),([w20,w58,w66,w78,w83],[11,4,2,7,9,37,31,25,26,5,6,1,48]),([w16,w20,w66,w78,w83],[2,4,7,9,20,26,25,1,37,31,18,35,8,19,0]),([w22,w60,w78,w81,w83],[1,5,2,3,25,17,14,9,32,28,56,83,0]),([w51,w58,w78,w81,w83],[3,7,11,1,32,28,42,14,45,5,10,34,54,60,59,24]),([w16,w51,w78,w81,w83],[3,7,17,2,25,1,28,32,36,18,42,14,19,83,0]),([0xcfcecfcecfcecfce,w60,w66,w78,w83],[7,3,4,2,9,23,31,37,1,25,26,46,19]),([w16,w20,w40,w66,w83],[2,4,8,13,16,9,7,20,18,35])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_G4x0_ok : K true s20_T s20_t 3 s20_D3 s20_G4x0 = true := rfl
noncomputable def s20_G4x1 : List StP := [([w51,w60,w74,w78,w81],[3,2,1,17,25,14,23,42,32,28,39,10,19,6,88,89,0]),([w51,w60,w78,w80,w81],[3,1,5,32,28,25,23,14,45,10,24,91,0]),([w16,w51,w60,w66,w74],[17,4,3,19,1,7,23,34,6,30,14,0]),([w20,w40,w60,w66,w74],[1,6,2,4,3,16,9,18,7,22,17]),([w20,w40,w62,w66,w83],[1,6,44,2,3,16,9,18,7,22,13,19])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_G4x1_ok : K true s20_T s20_t 3 s20_D3 s20_G4x1 = true := rfl
noncomputable def s20_G4x2 : List StP := [([w20,w60,w66,w74,w78],[3,9,2,4,1,7,37,31,18,25,26,6,19,0]),([w51,w60,w78,w80],[7,3,1,24,10,5,27,58,2,11,21,91,92,87,89,93,0]),([w40,w51,w60,w74,w81],[1,2,3,39,6,4,23,65,17,14,38,10,55,88]),([w20,w40,w60,w66,w71],[1,6,2,4,3,16,9,18,7,22,0]),([w20,w40,w60,w66,w80],[1,6,4,2,3,16,9,18,7,22,0]),([w22,w40,w60,w66,w80],[1,3,9,38,2,4,15,18,7,22,14,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_G4x2_ok : K true s20_T s20_t 3 s20_D3 s20_G4x2 = true := rfl
noncomputable def s20_D4 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s20_G4x0) (BL [])) (BL [])) (BN (BL s20_G4x1) (BL s20_G4x2))) (BL [])) (BL [])) (BL []))
theorem s20_I4 : LevelNT true s20_T 4 s20_D4 := (LN (LN (LN (LN (LN (LN (LL s20_B s20_W s20_I3 s20_G4x0_ok) levelEmpty) levelEmpty) (LN (LL s20_B s20_W s20_I3 s20_G4x1_ok) (LL s20_B s20_W s20_I3 s20_G4x2_ok))) levelEmpty) levelEmpty) levelEmpty)
noncomputable def s20_G5x0 : List StP := [([w20,w40,w60,w63,w66,w83],[6,4,2,5,13,3,9,36,20,22,53,1,16,63,75]),([0x3232323232323232,w40,w60,w66,w83],[57,3,10,6,4,2,5,13,20,16,11,12,21,8,71,74,76]),([0x00fa00fa00fa00fa,w40,w51,w60,w66,w83],[5,12,15,20,4,2,3,6,14,74,78]),([w40,w51,w60,w66,0xff50ff50ff50ff50,w83],[1,10,4,3,2,15,11,8,5,20,30,14,6,74,78]),([w20,w60,w66,w78,w83],[1,5,4,2,17,12,16,3,7,6,86,82,76,0]),([w51,w60,w78,w81,w83],[3,1,2,5,64,17,29,11,50,83,90,72,0]),([w51,w58,w60,w66,w78,w83],[3,4,17,2,11,7,1,31,14,10,5,34,6,48,72,85,0]),([w16,w51,w60,w66,w78,w83],[3,2,17,4,7,5,10,1,31,36,14,35,8,85,72,0]),([w20,w40,w60,w66,w78,w83],[4,2,3,16,11,9,12,7,17,13,1,6,76,81,96,0]),([w40,w51,w60,w78,w81,w83],[3,4,15,13,11,2,8,66,1,49,14,39,10,97,83,0]),([w16,w40,w51,w60,w66,w83],[5,3,8,2,4,13,7,1,10,36,35,30,14,98,99,0]),([w11,w20,w60,w66,w83],[4,2,1,5,6,8,3,16,41,11,12,21,17,7,78,76,82]),([w20,w27,w40,w60,w66,w83],[6,8,3,9,21,1,2,18,7,33,4,16,13,19,43,81,0]),([w20,w40,0xbabababababababa,w60,w66,w83],[6,2,4,16,9,13,11,18,5,3,20,61,1]),([w20,w40,w60,w66,w72,w83],[1,2,4,5,8,16,9,12,22,3,6,102,96,0]),([w20,w40,w60,w66,w81,w83],[1,4,5,2,8,3,30,16,62,9,6,102,103,96,0]),([w22,w40,w60,w66,w83],[1,3,9,38,29,2,5,8,15,49,11,12,21,41,102,84]),([w22,w40,w60,w66,w81,w83],[1,2,5,3,8,15,4,30,38,86,102,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_G5x0_ok : K true s20_T s20_t 4 s20_D4 s20_G5x0 = true := rfl
noncomputable def s20_G5x1 : List StP := [([w51,w60,w66,w74,w78],[7,3,15,2,29,12,17,1,27,50,6,19,95,74,94,0]),([w40,w51,w60,w66,w74],[1,3,7,6,4,2,10,13,15,11,12,20,14,94,89,74,79,100,0]),([w40,w51,w60,w62,w66,w83],[1,13,3,2,5,8,44,23,52,46,67,10,71,99,0]),([w40,w51,w60,w66,w80],[11,10,4,8,47,1,2,7,12,29,15,27,5,97,92,105,0]),([w40,w51,w60,w66,w80,w81],[1,3,2,5,8,15,4,23,30,14,39,10,6,105,106,0]),([w40,0xcfcfcccccfcfcccc,w60,w66,w83],[1,6,7,13,3,11,10,14,2,27,5,8,86,109])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_G5x1_ok : K true s20_T s20_t 4 s20_D4 s20_G5x1 = true := rfl
noncomputable def s20_G5x2 : List StP := [([w20,w40,0xcfcf0000cfcf0000,w60,w66,w83],[1,6,16,41,13,33,3,18,21,7,22,2,51,4]),([w17,w20,w40,w60,w66,w83],[1,6,13,33,3,16,9,2,41,4,18,7,22,51,43,104])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_G5x2_ok : K true s20_T s20_t 4 s20_D4 s20_G5x2 = true := rfl
noncomputable def s20_D5 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s20_G5x0) (BL [])) (BL [])) (BL s20_G5x1)) (BL [])) (BL [])) (BL s20_G5x2))
theorem s20_I5 : LevelNT true s20_T 5 s20_D5 := (LN (LN (LN (LN (LN (LN (LL s20_B s20_W s20_I4 s20_G5x0_ok) levelEmpty) levelEmpty) (LL s20_B s20_W s20_I4 s20_G5x1_ok)) levelEmpty) levelEmpty) (LL s20_B s20_W s20_I4 s20_G5x2_ok))
noncomputable def s20_G6x0 : List StP := [([w40,w51,w60,w63,w66,w83],[3,6,4,2,10,5,20,8,12,21,40,1,74,73,72,77,79,80,0]),([0x5050505050505050,w40,w51,w60,w66,w83],[8,70,11,2,27,10,12,13,6,33,20,21,5,40,81,72,74,77,80,79,0]),([w51,w60,w66,w78,w83],[12,15,1,2,7,29,3,5,17,6,90,82,74,72,0]),([w40,w51,w60,w66,w78,w83],[12,15,7,4,13,2,3,90,74,82,72,81,0]),([w11,w51,w60,w66,w83],[12,15,1,4,2,10,23,5,17,6,8,90,78,72,0]),([w27,w40,w51,w60,w66,w83],[12,15,8,52,47,1,21,4,2,68,90,74,101,81,72,0]),([w20,w40,w60,w66,w83],[1,6,4,2,5,8,12,16,13,11,9,7,86,81,76,71,0]),([w40,w51,w60,w66,w81,w83],[12,1,15,5,4,2,11,40,8,6,90,102,72,74,81,0]),([0x00f000f000f000f0,w40,w51,w60,w66,w83],[5,2,12,29,11,15,6,13,1,8,40,21,81,77,108,72,74,107,79])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_G6x0_ok : K true s20_T s20_t 5 s20_D5 s20_G6x0 = true := rfl
noncomputable def s20_G6x1 : List StP := [([w40,w51,0xf0f00000f0f00000,w60,w66,w83],[12,8,5,27,7,10,6,13,21,11,4,44,2,81,90,72,74]),([w17,w40,w51,w60,w66,w83],[12,1,6,15,13,33,10,11,5,4,8,90,109,79,72,74,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_G6x1_ok : K true s20_T s20_t 5 s20_D5 s20_G6x1 = true := rfl
noncomputable def s20_D6 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s20_G6x0) (BL [])) (BL [])) (BL [])) (BL [])) (BL [])) (BL s20_G6x1))
theorem s20_I6 : LevelNT true s20_T 6 s20_D6 := (LN (LN (LN (LN (LN (LN (LL s20_B s20_W s20_I5 s20_G6x0_ok) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty) (LL s20_B s20_W s20_I5 s20_G6x1_ok))
noncomputable def s20_G7x0 : List StP := [([w40,w51,w60,w66,w83],[1,3,7,6,4,2,13,10,8,11,5,12,15,14,71,90,72,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_G7x0_ok : K true s20_T s20_t 6 s20_D6 s20_G7x0 = true := rfl
noncomputable def s20_D7 : BTree StP := (BL s20_G7x0)
theorem s20_I7 : LevelNT true s20_T 7 s20_D7 := (LL s20_B s20_W s20_I6 s20_G7x0_ok)
theorem s20_L : LowN true s20_R s20_T 8 := lowSearchT s20_B s20_I7 0 rfl
def s21_T : Nat := 0x0afe0afe0afe0afe
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s21_slice : SliceN true s21_R s21_T (0x0000000000003333,3,[0,2,3]) := mkSlice (w := 0) s21_B s0_B s0_L rfl
theorem s21_L : LowN true s21_R s21_T 4 := lowProjected (k := 3) s21_B s21_slice (by decide)
def s22_T : Nat := 0x02fe02fe02fe02fe
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_slice : SliceN true s22_R s22_T (0x0000000000000f0f,3,[0,1,3]) := mkSlice (w := 0) s22_B s0_B s0_L rfl
theorem s22_L : LowN true s22_R s22_T 4 := lowProjected (k := 3) s22_B s22_slice (by decide)
def s23_T : Nat := 0x002efffe002efffe
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8),(4,4,20)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := rfl
def s23_Z : List SliceD := [(0x0000000033333333,4,[0,2,3,4]),(0x0000000000ff00ff,5,[0,1,2,4]),(0x0000000055555555,4,[1,2,3,4]),(0x000000000f0f0f0f,4,[0,1,3,4]),(0x0000000003030303,3,[0,3,4]),(0x0000000005050505,3,[1,3,4]),(0x00000000ffff0000,4,[0,1,2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s23_Y : ∀ q ∈ s23_Z, SliceN true s23_R s23_T q := by
  unfold s23_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s23_B s21_B s21_L rfl,mkSlice (w := 0) s23_B s2_B s2_L rfl,mkSlice (w := 0) s23_B s22_B s22_L rfl,mkSlice (w := 0) s23_B s16_B s16_L rfl,mkSlice (w := 0) s23_B s0_B s0_L rfl,mkSlice (w := 0) s23_B s0_B s0_L rfl,mkSlice (w := 16) s23_B s19_B s19_L rfl,by simp⟩
def s23_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (0,[])) (RL (6,[]))) (RL (1,[(1,0,1)]))) (RN (RL (2,[])) (RL (5,[])))) (RN (RN (RN (RL (1,[(2,0,1)])) (RL (3,[]))) (RL (4,[]))) (RN (RL (3,[(1,0,1)])) (RL (1,[])))))
def s23_t : Tabs := (10,33,s23_C.map (mkCut true s23_Z),(RN (RN (RN (RN (RN (RN (RL (1,0)) (RL (19,22))) (RL (2,22))) (RN (RL (17,16)) (RL (4,22)))) (RN (RN (RL (4,20)) (RL (17,20))) (RN (RL (21,23)) (RL (17,22))))) (RN (RN (RN (RL (8,0)) (RL (7,23))) (RN (RL (18,16)) (RL (7,22)))) (RN (RN (RL (17,25)) (RL (1,22))) (RN (RL (21,29)) (RL (18,23)))))) (RN (RN (RN (RN (RL (4,0)) (RL (6,23))) (RN (RL (6,22)) (RL (5,22)))) (RN (RN (RL (18,26)) (RL (19,23))) (RN (RL (21,25)) (RL (17,23))))) (RN (RN (RN (RL (2,0)) (RL (8,24))) (RN (RL (21,20)) (RL (9,25)))) (RN (RN (RL (18,22)) (RL (4,16))) (RN (RL (21,22)) (RL (18,24))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s23_W : TabsP true s23_R s23_T s23_t := ⟨cutsGoodT s23_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s23_D3 : BTree StP := BL []
theorem s23_I3 : LevelNT true s23_T 3 s23_D3 := levelEmpty
noncomputable def s23_G4x0 : List StP := [([w23,w57,w60,w66,w83],[1,2,3,7,9,29,5,21,14,26,23,37]),([w40,w51,0xf3f3f0f0f3f3f0f0,w66,w83],[1,4,3,30,7,9,2,6,24,17])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s23_G4x0_ok : K true s23_T s23_t 3 s23_D3 s23_G4x0 = true := rfl
noncomputable def s23_D4 : BTree StP := (BL s23_G4x0)
theorem s23_I4 : LevelNT true s23_T 4 s23_D4 := (LL s23_B s23_W s23_I3 s23_G4x0_ok)
noncomputable def s23_G5x0 : List StP := [([w51,w57,w60,w66,w83],[2,3,5,8,6,10,16,1,12,20,15,4,38,34,36,37,0]),([w40,w51,w57,w60,w66,w83],[2,3,5,7,8,10,13,16,1,33,31,27,18,4,6,14,36]),([0x2222222222222222,w51,w60,w66,w83],[10,12,6,2,28,15,4,1,3,8,16,11,39,35,36]),([w27,w40,w51,w60,w66,w83],[4,2,3,8,6,11,1,9,5,13,22,7,19,18,14]),([w23,w40,w51,w60,w66,w83],[1,2,3,7,9,4,8,11,5,21,6,10,25,14,43,0]),([w17,w40,w51,w60,w66,w83],[1,4,3,7,13,9,2,11,8,20,12,32,15,5,17])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s23_G5x0_ok : K true s23_T s23_t 4 s23_D4 s23_G5x0 = true := rfl
noncomputable def s23_D5 : BTree StP := (BL s23_G5x0)
theorem s23_I5 : LevelNT true s23_T 5 s23_D5 := (LL s23_B s23_W s23_I4 s23_G5x0_ok)
noncomputable def s23_G6x0 : List StP := [([w40,w51,w60,w66,w83],[1,4,2,3,5,13,22,15,12,19,6,41,40,39,42,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s23_G6x0_ok : K true s23_T s23_t 5 s23_D5 s23_G6x0 = true := rfl
noncomputable def s23_D6 : BTree StP := (BL s23_G6x0)
theorem s23_I6 : LevelNT true s23_T 6 s23_D6 := (LL s23_B s23_W s23_I5 s23_G6x0_ok)
theorem s23_L : LowN true s23_R s23_T 7 := lowSearchT s23_B s23_I6 0 rfl
def s24_T : Nat := 0xacacacacacacacac
def s24_R : List Nat := [0,1,2]
def s24_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := rfl
def s24_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_Y : ∀ q ∈ s24_Z, SliceN true s24_R s24_T q := by
  intro q h; cases h
def s24_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s24_t : Tabs := (0,5,s24_C.map (mkCut true s24_Z),(RN (RN (RN (RL (2,0)) (RL (5,1))) (RL (2,6))) (RN (RL (2,1)) (RL (3,0)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_W : TabsP true s24_R s24_T s24_t := ⟨cutsGoodT s24_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s24_D1 : BTree StP := BL []
theorem s24_I1 : LevelNT true s24_T 1 s24_D1 := levelEmpty
noncomputable def s24_G2x0 : List StP := [([w40,w51,w60],[1,3,5,2,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_G2x0_ok : K true s24_T s24_t 1 s24_D1 s24_G2x0 = true := rfl
noncomputable def s24_D2 : BTree StP := (BL s24_G2x0)
theorem s24_I2 : LevelNT true s24_T 2 s24_D2 := (LL s24_B s24_W s24_I1 s24_G2x0_ok)
theorem s24_L : LowN true s24_R s24_T 3 := lowSearchT s24_B s24_I2 0 rfl
def s25_T : Nat := 0xeefaeefaeefaeefa
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_slice : SliceN true s25_R s25_T (0x0000000000005555,3,[1,2,3]) := mkSlice (w := 0) s25_B s24_B s24_L rfl
theorem s25_L : LowN true s25_R s25_T 4 := lowProjected (k := 3) s25_B s25_slice (by decide)
def s26_T : Nat := 0xa8cca8cca8cca8cc
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s26_slice : SliceN true s26_R s26_T (0x000000000000f0f0,3,[0,1,3]) := mkSlice (w := 4) s26_B s24_B s24_L rfl
theorem s26_L : LowN true s26_R s26_T 4 := lowProjected (k := 3) s26_B s26_slice (by decide)
def s27_T : Nat := 0xeee0eaeaeee0eaea
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,17,25),(4,1,17)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := rfl
def s27_Z : List SliceD := [(0x00000000cccccccc,4,[2,3,0,4]),(0x000000000f0f0f0f,4,[3,0,1,4]),(0x0000000000ff00ff,4,[2,0,1,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_Y : ∀ q ∈ s27_Z, SliceN true s27_R s27_T q := by
  unfold s27_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 2) s27_B s25_B s25_L rfl,mkSlice (w := 0) s27_B s26_B s26_L rfl,mkSlice (w := 0) s27_B s3_B s3_L rfl,by simp⟩
def s27_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s27_t : Tabs := (3,25,s27_C.map (mkCut true s27_Z),(RN (RN (RN (RN (RN (RL (1,0)) (RL (14,4))) (RN (RL (3,2)) (RL (26,24)))) (RN (RN (RL (21,17)) (RL (25,17))) (RL (9,0)))) (RN (RN (RN (RL (6,2)) (RL (21,4))) (RL (6,12))) (RN (RN (RL (21,20)) (RL (26,10))) (RL (9,17))))) (RN (RN (RN (RN (RL (1,17)) (RL (14,10))) (RL (6,10))) (RN (RN (RL (1,2)) (RL (26,2))) (RL (9,8)))) (RN (RN (RN (RL (6,4)) (RL (22,20))) (RL (6,20))) (RN (RN (RL (1,8)) (RL (26,18))) (RL (14,2)))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_W : TabsP true s27_R s27_T s27_t := ⟨cutsGoodT s27_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s27_D3 : BTree StP := BL []
theorem s27_I3 : LevelNT true s27_T 3 s27_D3 := levelEmpty
noncomputable def s27_G4x0 : List StP := [([w26,w40,w60,w66,w83],[5,2,3,4,1,6,11,17,12,8,13,19,10,16,15,22]),([w12,w40,w51,w60,w83],[1,4,7,3,5,20,2,6])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G4x0_ok : K true s27_T s27_t 3 s27_D3 s27_G4x0 = true := rfl
noncomputable def s27_D4 : BTree StP := (BL s27_G4x0)
theorem s27_I4 : LevelNT true s27_T 4 s27_D4 := (LL s27_B s27_W s27_I3 s27_G4x0_ok)
noncomputable def s27_G5x0 : List StP := [([w40,w51,w60,w66,w83],[1,4,3,24,23,5,2,25,21,7,9,18,14,27,26,28,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G5x0_ok : K true s27_T s27_t 4 s27_D4 s27_G5x0 = true := rfl
noncomputable def s27_D5 : BTree StP := (BL s27_G5x0)
theorem s27_I5 : LevelNT true s27_T 5 s27_D5 := (LL s27_B s27_W s27_I4 s27_G5x0_ok)
theorem s27_L : LowN true s27_R s27_T 6 := lowSearchT s27_B s27_I5 0 rfl
def s28_T : Nat := 0x003efffe003efffe
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8),(4,6,22)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s28_slice : SliceN true s28_R s28_T (0x0000000055555555,6,[1,2,3,4]) := mkSlice (w := 0) s28_B s13_B s13_L rfl
theorem s28_L : LowN true s28_R s28_T 7 := lowProjected (k := 6) s28_B s28_slice (by decide)
def s29_T : Nat := 0x000254fe000254fe
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9),(4,2,18)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s29_slice : SliceN true s29_R s29_T (0x000000000f0f0f0f,5,[0,1,3,4]) := mkSlice (w := 0) s29_B s1_B s1_L rfl
theorem s29_L : LowN true s29_R s29_T 6 := lowProjected (k := 5) s29_B s29_slice (by decide)
def s30_T : Nat := 0x003e003e003e003e
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem s30_B : baseOK s30_T s30_R s30_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s30_slice : SliceN true s30_R s30_T (0x00000000000000ff,4,[0,1,2]) := mkSlice (w := 0) s30_B s10_B s10_L rfl
theorem s30_L : LowN true s30_R s30_T 5 := lowProjected (k := 4) s30_B s30_slice (by decide)
def s31_T : Nat := 0x000003ce000003ce
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8),(4,1,17)]
theorem s31_B : baseOK s31_T s31_R s31_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s31_slice : SliceN true s31_R s31_T (0x000000000000ffff,5,[0,1,2,3]) := mkSlice (w := 0) s31_B s11_B s11_L rfl
theorem s31_L : LowN true s31_R s31_T 6 := lowProjected (k := 5) s31_B s31_slice (by decide)
def s32_T : Nat := 0xeee0eae0eee0eae0
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,10,26)]
theorem s32_B : baseOK s32_T s32_R s32_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s32_slice : SliceN true s32_R s32_T (0x000000000000ffff,4,[0,2,1,3]) := mkSlice (w := 0) s32_B s14_B s14_L rfl
theorem s32_L : LowN true s32_R s32_T 5 := lowProjected (k := 4) s32_B s32_slice (by decide)
def s33_T : Nat := 0x000003aa000003aa
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8),(4,1,17)]
theorem s33_B : baseOK s33_T s33_R s33_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s33_slice : SliceN true s33_R s33_T (0x000000000000ffff,4,[0,1,2,3]) := mkSlice (w := 0) s33_B s4_B s4_L rfl
theorem s33_L : LowN true s33_R s33_T 5 := lowProjected (k := 4) s33_B s33_slice (by decide)
def stop_T : Nat := 0x11151f1f00043f2e
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8),(4,1,17),(5,0,32)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0x5555555555555555,7,[5,3,4,2,1]),(0x3333333333333333,6,[3,5,2,4,0]),(0x3030303030303030,5,[3,5,4,0]),(0x00ff00ff00ff00ff,8,[5,4,0,1,2]),(0x0f0f0f0f0f0f0f0f,7,[5,1,3,0,4]),(0x0000333300003333,5,[3,0,5,2]),(0xff00ff00ff00ff00,6,[4,2,1,0,5]),(0x3300330033003300,4,[0,4,2,5]),(0x5555000055550000,4,[5,2,3,1]),(0x0000005500000055,3,[5,1,2]),(0x0000ffff0000ffff,7,[3,0,5,1,2]),(0x0000000055555555,5,[1,3,2,4]),(0x00000000ffffffff,6,[1,0,3,2,4]),(0x000000000000ffff,4,[0,3,1,2]),(0x0000f0f00000f0f0,5,[3,0,5,1]),(0xf0f0f0f0f0f0f0f0,6,[3,5,4,0,1]),(0xffffffff00000000,5,[0,1,2,4,3]),(0x0f0f00000f0f0000,4,[5,1,3,0]),(0xf000f000f000f000,4,[1,0,4,5]),(0xffff0000ffff0000,5,[5,2,3,1,0]),(0x0505050505050505,5,[5,1,3,4]),(0x0000555500005555,4,[3,5,1,2]),(0x0303030303030303,4,[5,3,0,4]),(0x0033003300330033,5,[5,2,4,0]),(0x0000000000ff00ff,5,[0,1,4,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_Y : ∀ q ∈ stop_Z, SliceN true stop_R stop_T q := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) stop_B s5_B s5_L rfl,mkSlice (w := 0) stop_B s9_B s9_L rfl,mkSlice (w := 4) stop_B s11_B s11_L rfl,mkSlice (w := 0) stop_B s20_B s20_L rfl,mkSlice (w := 0) stop_B s23_B s23_L rfl,mkSlice (w := 0) stop_B s8_B s8_L rfl,phaseSlice (w := 8) (flip := true) s27_B s27_L rfl,phaseSlice (w := 8) (flip := true) s26_B s26_L rfl,mkSlice (w := 16) stop_B s4_B s4_L rfl,mkSlice (w := 0) stop_B s0_B s0_L rfl,mkSlice (w := 0) stop_B s28_B s28_L rfl,mkSlice (w := 0) stop_B s1_B s1_L rfl,mkSlice (w := 0) stop_B s29_B s29_L rfl,mkSlice (w := 0) stop_B s16_B s16_L rfl,mkSlice (w := 4) stop_B s30_B s30_L rfl,mkSlice (w := 4) stop_B s31_B s31_L rfl,phaseSlice (w := 32) (flip := true) s32_B s32_L rfl,mkSlice (w := 16) stop_B s19_B s19_L rfl,phaseSlice (w := 12) (flip := true) s25_B s25_L rfl,mkSlice (w := 16) stop_B s33_B s33_L rfl,mkSlice (w := 0) stop_B s2_B s2_L rfl,mkSlice (w := 0) stop_B s16_B s16_L rfl,mkSlice (w := 0) stop_B s21_B s21_L rfl,mkSlice (w := 0) stop_B s15_B s15_L rfl,mkSlice (w := 0) stop_B s1_B s1_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (4,[(2,1,4)]))) (RL (3,[(3,1,3),(1,5,2)]))) (RN (RL (3,[(3,1,3),(1,2,3)])) (RL (10,[(1,0,1),(2,2,3)])))) (RN (RN (RN (RL (10,[(1,1,3),(1,5,0),(1,2,3)])) (RL (3,[(1,0,1),(2,5,2)]))) (RL (3,[(1,3,4)]))) (RN (RL (1,[(0,2,4)])) (RL (3,[(2,0,3),(1,1,2)]))))) (RN (RN (RN (RN (RL (10,[(1,1,3),(1,0,1)])) (RL (3,[(1,0,3),(1,0,1),(2,6,3)]))) (RL (3,[(3,2,3),(1,0,3),(2,6,4)]))) (RN (RL (0,[(1,2,4)])) (RL (3,[(2,1,3),(3,5,2)])))) (RN (RN (RL (12,[(1,1,2),(2,5,4)])) (RL (3,[(1,0,3),(2,5,2)]))) (RN (RL (4,[(1,0,1)])) (RL (10,[(2,3,4),(1,5,1)])))))) (RN (RN (RN (RN (RN (RL (5,[(1,0,1)])) (RL (10,[(2,2,3),(1,2,3)]))) (RL (10,[(3,2,3),(1,5,1)]))) (RN (RL (3,[(2,2,3),(0,1,2)])) (RL (0,[(1,0,3)])))) (RN (RN (RL (3,[(1,2,3),(1,0,3),(2,6,4)])) (RL (0,[(0,1,4),(1,5,0)]))) (RN (RL (1,[(0,1,2)])) (RL (10,[(3,1,2)]))))) (RN (RN (RN (RN (RL (10,[(1,0,1),(1,2,3),(1,1,3),(0,7,4)])) (RL (24,[]))) (RL (10,[(3,1,2),(1,0,1)]))) (RN (RL (4,[(1,1,3),(1,0,1)])) (RL (4,[(1,3,4)])))) (RN (RN (RL (0,[(0,0,4)])) (RL (3,[(1,0,3),(0,5,2)]))) (RN (RL (3,[(2,0,3),(1,2,3),(2,6,4)])) (RL (4,[(2,1,4),(1,5,2)]))))))) (RN (RN (RN (RN (RN (RN (RL (4,[(1,1,3),(1,2,3)])) (RL (4,[(1,0,1),(1,5,3)]))) (RL (3,[(3,0,3),(1,5,2)]))) (RN (RL (0,[(2,0,4)])) (RL (3,[(1,1,4),(2,5,2)])))) (RN (RN (RN (RL (11,[])) (RL (14,[(1,0,2)]))) (RL (3,[(2,3,4),(1,5,0)]))) (RN (RL (10,[(1,1,3),(2,5,4),(1,2,3),(3,6,7)])) (RL (10,[(1,1,2)]))))) (RN (RN (RN (RN (RL (4,[(1,1,3),(1,2,3),(1,0,1)])) (RL (3,[(1,0,3),(1,0,1)]))) (RL (4,[(1,2,3),(2,0,3),(1,6,1)]))) (RN (RL (14,[(1,1,3),(1,2,3)])) (RL (3,[(2,0,3),(3,5,2)])))) (RN (RN (RL (4,[(2,0,1),(1,1,3),(1,2,3)])) (RL (3,[(1,0,3),(0,5,4)]))) (RN (RL (3,[(1,0,3),(1,5,2)])) (RL (3,[(1,0,3),(1,5,1)])))))) (RN (RN (RN (RN (RN (RL (7,[])) (RL (2,[(1,0,1)]))) (RL (3,[(3,2,3),(1,5,0)]))) (RN (RL (3,[(0,0,2),(1,5,3)])) (RL (10,[(1,0,2),(1,5,1)])))) (RN (RN (RL (12,[(1,1,2),(0,5,4)])) (RL (0,[(3,2,4),(3,5,1)]))) (RN (RL (1,[(2,1,2)])) (RL (3,[(2,0,2),(1,0,1)]))))) (RN (RN (RN (RN (RL (0,[(3,3,4),(1,0,4)])) (RL (3,[(3,0,1),(1,1,4)]))) (RL (4,[(2,0,3),(1,2,3),(2,6,4)]))) (RN (RL (3,[(1,2,3),(1,0,3),(2,6,2)])) (RL (15,[(1,1,4)])))) (RN (RN (RL (3,[(3,1,2),(1,2,3),(0,6,4)])) (RL (3,[(0,0,2),(1,0,3)]))) (RN (RL (14,[])) (RL (14,[(1,2,3)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (2,[])) (RL (4,[(1,1,3),(1,5,0)]))) (RL (10,[]))) (RN (RL (10,[(1,1,3),(1,5,0)])) (RL (0,[(2,1,2),(2,1,3)])))) (RN (RN (RN (RL (0,[(1,0,4)])) (RL (4,[(2,0,4),(1,5,1)]))) (RL (14,[(1,0,1)]))) (RN (RL (1,[(3,2,4),(3,5,1)])) (RL (3,[(1,1,2),(2,5,0)]))))) (RN (RN (RN (RN (RL (3,[(1,2,3),(1,1,3)])) (RL (5,[(1,0,2)]))) (RL (20,[]))) (RN (RL (10,[(1,1,3),(0,5,4)])) (RL (3,[(1,0,2),(2,5,1)])))) (RN (RN (RL (3,[(1,0,3),(0,0,2),(1,6,3)])) (RL (3,[(1,0,3),(2,5,2),(0,5,4)]))) (RN (RL (3,[(1,0,3),(0,5,4),(1,5,2)])) (RL (3,[(2,3,4),(3,5,0)])))))) (RN (RN (RN (RN (RN (RL (6,[(1,2,3)])) (RL (3,[(2,0,3),(1,0,3),(2,6,4)]))) (RL (3,[(3,2,3)]))) (RN (RL (3,[(3,1,2)])) (RL (3,[(3,0,4)])))) (RN (RN (RL (12,[(2,0,3),(1,1,2)])) (RL (15,[(1,0,3),(2,5,2)]))) (RN (RL (4,[(1,1,3),(3,5,0)])) (RL (22,[]))))) (RN (RN (RN (RN (RL (11,[(0,0,2)])) (RL (3,[(2,0,3),(1,0,1)]))) (RL (3,[(0,1,2),(1,0,3)]))) (RN (RL (3,[(3,2,3),(1,2,3),(1,0,3)])) (RL (21,[])))) (RN (RN (RL (3,[(1,2,3),(2,5,4)])) (RL (4,[(1,2,3),(0,5,4)]))) (RN (RL (17,[])) (RL (10,[(1,0,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (1,[(1,0,4)])) (RL (4,[(1,0,1),(2,5,3)]))) (RL (3,[(0,0,3)]))) (RN (RL (0,[(3,0,4)])) (RL (0,[(1,2,3)])))) (RN (RN (RN (RL (4,[(1,1,3),(1,2,3),(3,5,0)])) (RL (3,[(2,0,1)]))) (RL (4,[(1,2,3),(1,0,1)]))) (RN (RL (12,[])) (RL (10,[(2,2,4),(1,5,1)]))))) (RN (RN (RN (RN (RL (0,[(0,3,4),(1,0,4),(3,5,6)])) (RL (3,[(2,0,1),(1,5,3)]))) (RL (3,[(2,0,2)]))) (RN (RL (3,[(1,2,3),(3,1,3),(1,6,0)])) (RL (0,[(1,0,2)])))) (RN (RN (RL (4,[(1,1,3),(1,2,3),(0,6,4)])) (RL (11,[(0,1,3)]))) (RN (RL (3,[(2,0,3),(1,2,3)])) (RL (0,[(3,2,4),(1,5,1)])))))) (RN (RN (RN (RN (RN (RL (9,[])) (RL (5,[(0,2,3)]))) (RL (3,[(3,2,3),(3,5,0)]))) (RN (RL (4,[(1,1,3)])) (RL (3,[(3,1,2),(2,0,2)])))) (RN (RN (RL (1,[(1,0,4),(2,5,3)])) (RL (3,[(3,1,3),(1,5,0)]))) (RN (RL (12,[(2,0,3)])) (RL (3,[(1,3,4),(2,5,0)]))))) (RN (RN (RN (RN (RL (11,[(2,0,2)])) (RL (10,[(3,2,4)]))) (RL (4,[(1,2,3)]))) (RN (RL (3,[(1,2,3),(1,0,3),(2,6,2),(0,6,4)])) (RL (10,[(2,2,3)])))) (RN (RN (RL (3,[(3,1,2),(1,2,3),(2,6,4)])) (RL (3,[(2,0,3),(0,1,2)]))) (RN (RL (19,[])) (RL (10,[(3,1,3),(1,5,2)]))))))))) (RN (RN (RN (RN (RN (RN (RN (RN (RL (1,[])) (RL (3,[(3,0,3)]))) (RL (6,[]))) (RN (RL (0,[(3,2,4)])) (RL (3,[(3,0,4),(3,5,2)])))) (RN (RN (RN (RL (3,[(1,2,3),(0,1,2),(1,0,3)])) (RL (3,[(1,0,1),(2,5,3)]))) (RL (10,[(1,0,1)]))) (RN (RL (10,[(1,1,3),(1,2,3),(0,5,4)])) (RL (3,[(1,0,1),(1,5,2)]))))) (RN (RN (RN (RN (RL (0,[(0,2,4)])) (RL (2,[(1,1,2)]))) (RL (3,[(1,2,4)]))) (RN (RL (5,[])) (RL (3,[(1,2,3),(2,5,1)])))) (RN (RN (RL (2,[(1,0,3),(2,4,2)])) (RL (4,[(1,2,3),(1,0,1),(2,6,3)]))) (RN (RL (4,[(2,0,1),(1,1,3)])) (RL (3,[(2,3,4)])))))) (RN (RN (RN (RN (RN (RL (6,[(1,2,3),(1,2,4)])) (RL (4,[(2,0,1),(1,0,1)]))) (RL (4,[(1,0,4)]))) (RN (RL (0,[(0,1,2)])) (RL (3,[(1,0,4),(2,5,2)])))) (RN (RN (RL (0,[(1,0,4),(2,5,3)])) (RL (6,[(1,2,4)]))) (RN (RL (10,[(1,1,3),(1,2,3),(0,6,4)])) (RL (4,[(2,0,3)]))))) (RN (RN (RN (RN (RL (0,[(0,3,4),(1,0,4)])) (RL (3,[(2,0,3),(1,5,1)]))) (RL (3,[(2,0,2),(1,0,3),(0,6,4)]))) (RN (RL (10,[(1,1,3),(1,2,3)])) (RL (3,[(1,1,2)])))) (RN (RN (RL (0,[(0,3,4)])) (RL (3,[(2,0,2),(1,5,3)]))) (RN (RL (4,[])) (RL (23,[]))))))) (RN (RN (RN (RN (RN (RN (RL (2,[(1,0,3)])) (RL (3,[(1,0,3),(3,1,2),(3,6,3)]))) (RL (3,[(0,0,2)]))) (RN (RL (3,[(3,0,3),(1,2,3)])) (RL (10,[(3,1,4),(1,0,1)])))) (RN (RN (RN (RL (0,[(1,0,4),(0,5,3)])) (RL (10,[(1,0,2)]))) (RL (0,[(3,3,4),(1,5,0)]))) (RN (RL (10,[(1,1,3),(1,2,3),(2,5,4)])) (RL (10,[(0,2,3),(1,5,1)]))))) (RN (RN (RN (RN (RL (3,[(1,2,3),(1,0,3),(2,5,4)])) (RL (3,[(2,0,1),(1,0,3)]))) (RL (4,[(2,0,3),(1,2,3)]))) (RN (RL (0,[(3,2,4),(1,5,0)])) (RL (3,[(1,0,2)])))) (RN (RN (RL (3,[(1,2,3),(1,0,3),(0,6,4)])) (RL (4,[(2,0,1),(1,2,3)]))) (RN (RL (16,[])) (RL (4,[(2,1,4),(1,5,3)])))))) (RN (RN (RN (RN (RN (RL (8,[])) (RL (10,[(1,2,3),(0,5,4)]))) (RL (3,[(1,0,3)]))) (RN (RL (10,[(1,1,3)])) (RL (0,[(2,1,2),(1,5,0)])))) (RN (RN (RL (3,[(3,1,2),(1,2,3),(1,0,3)])) (RL (3,[(3,1,3),(3,5,2)]))) (RN (RL (10,[(1,1,3),(1,2,3),(2,6,4)])) (RL (3,[(1,3,4),(2,5,2)]))))) (RN (RN (RN (RN (RL (0,[(3,3,4),(1,0,4),(3,5,6)])) (RL (3,[(1,1,4),(2,5,0)]))) (RL (3,[(0,1,2)]))) (RN (RL (4,[(1,1,3),(1,0,1),(2,6,3)])) (RL (3,[(1,1,2),(1,0,3)])))) (RN (RN (RL (0,[(3,3,4)])) (RL (3,[(0,1,3),(1,5,0)]))) (RN (RL (18,[])) (RL (4,[(2,1,4),(1,5,0)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (3,[(2,2,3)])) (RL (4,[(1,0,3),(2,5,1)]))) (RL (3,[(3,0,2)]))) (RN (RL (3,[(1,2,3),(0,1,2)])) (RL (3,[(1,1,4)])))) (RN (RN (RN (RL (12,[(1,1,2)])) (RL (4,[(2,0,4),(1,5,2)]))) (RL (15,[(1,0,3)]))) (RN (RL (3,[(1,2,3),(2,5,4),(1,0,3),(3,6,7)])) (RL (4,[(1,0,3)]))))) (RN (RN (RN (RN (RL (10,[(1,1,3),(1,0,1),(1,2,3)])) (RL (3,[(1,0,3),(2,5,1)]))) (RL (3,[(0,2,3)]))) (RN (RL (10,[(1,1,3),(2,5,4)])) (RL (3,[(2,2,3),(0,5,0)])))) (RN (RN (RL (13,[(1,0,1)])) (RL (3,[(2,0,3)]))) (RN (RL (3,[])) (RL (4,[(1,1,4)])))))) (RN (RN (RN (RN (RN (RL (3,[(1,2,3)])) (RL (3,[(2,0,3),(1,0,3),(0,6,4)]))) (RL (4,[(2,1,3),(1,5,0)]))) (RN (RL (3,[(3,1,2),(1,2,3)])) (RL (10,[(1,0,3),(1,5,1)])))) (RN (RN (RL (0,[(0,1,2),(1,0,4)])) (RL (3,[(1,1,3)]))) (RN (RL (12,[(0,0,3)])) (RL (3,[(2,0,2),(1,0,3)]))))) (RN (RN (RN (RN (RL (3,[(3,1,2),(1,0,3),(1,2,3),(0,7,4)])) (RL (10,[(3,1,4)]))) (RL (4,[(2,0,3),(1,2,3),(0,6,4)]))) (RN (RL (15,[(1,3,4),(1,1,4)])) (RL (10,[(1,2,3)])))) (RN (RN (RL (3,[(1,2,3),(0,5,4)])) (RL (4,[(1,2,3),(2,5,4)]))) (RN (RL (15,[])) (RL (3,[(3,1,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (0,[(3,1,4)])) (RL (3,[(2,0,3),(1,0,3)]))) (RL (3,[(1,2,3),(2,5,0)]))) (RN (RL (3,[(1,2,3),(0,5,0)])) (RL (3,[(1,0,4)])))) (RN (RN (RN (RL (12,[(0,0,3),(1,1,2)])) (RL (4,[(2,0,4)]))) (RL (3,[(1,0,3),(2,5,4)]))) (RN (RL (3,[(3,2,3),(1,0,3),(0,6,4)])) (RL (4,[(2,0,3),(1,5,1)]))))) (RN (RN (RN (RN (RL (3,[(1,0,3),(1,2,3),(0,6,4)])) (RL (4,[(2,0,1),(1,5,2)]))) (RL (6,[(3,3,4)]))) (RN (RL (3,[(3,2,3),(1,0,3)])) (RL (3,[(1,0,1)])))) (RN (RN (RL (4,[(1,1,3),(1,2,3),(2,6,4)])) (RL (11,[(2,1,3)]))) (RN (RL (4,[(2,0,1)])) (RL (14,[(1,0,3)])))))) (RN (RN (RN (RN (RN (RL (10,[(1,0,1),(1,1,3),(0,6,4)])) (RL (10,[(1,2,3),(2,5,4)]))) (RL (4,[(2,1,3)]))) (RN (RL (14,[(1,1,3)])) (RL (0,[(2,1,2)])))) (RN (RN (RL (0,[(2,1,2),(1,0,4)])) (RL (10,[(1,0,1),(1,2,3)]))) (RN (RL (13,[])) (RL (3,[(2,3,4),(1,5,2)]))))) (RN (RN (RN (RN (RL (3,[(1,2,3),(1,0,3)])) (RL (3,[(2,0,4)]))) (RL (0,[(1,3,4)]))) (RN (RL (4,[(2,1,3),(1,0,1)])) (RL (15,[(2,1,4)])))) (RN (RN (RL (0,[(2,2,4)])) (RL (3,[(3,1,2),(2,0,3)]))) (RN (RL (3,[(1,1,3),(1,5,2)])) (RL (3,[(3,1,3),(3,5,0)]))))))))))
def stop_t : Tabs := (296,215,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RN (RN (RL (2,6)) (RL (56,53))) (RN (RL (10,19)) (RL (18,0)))) (RN (RN (RL (3,6)) (RL (5,45))) (RL (18,24)))) (RN (RN (RN (RL (3,7)) (RL (8,25))) (RN (RL (50,49)) (RL (40,45)))) (RN (RN (RL (5,4)) (RL (56,0))) (RL (56,17))))) (RN (RN (RN (RN (RL (33,37)) (RL (36,22))) (RN (RL (44,7)) (RL (36,17)))) (RN (RN (RL (56,26)) (RL (32,37))) (RL (48,49)))) (RN (RN (RN (RL (56,49)) (RL (40,0))) (RL (2,7))) (RN (RN (RL (52,22)) (RL (9,17))) (RL (2,58)))))) (RN (RN (RN (RN (RN (RL (32,0)) (RL (9,45))) (RN (RL (52,16)) (RL (33,16)))) (RN (RN (RL (2,19)) (RL (11,26))) (RL (3,26)))) (RN (RN (RN (RL (33,49)) (RL (12,7))) (RN (RL (1,49)) (RL (44,28)))) (RN (RN (RL (2,38)) (RL (3,16))) (RL (44,38))))) (RN (RN (RN (RN (RL (18,22)) (RL (5,16))) (RN (RL (5,0)) (RL (40,7)))) (RN (RN (RL (13,45)) (RL (36,24))) (RL (13,15)))) (RN (RN (RN (RL (3,17)) (RL (2,24))) (RL (34,6))) (RN (RN (RL (18,58)) (RL (10,51))) (RL (32,49))))))) (RN (RN (RN (RN (RN (RN (RL (1,17)) (RL (5,24))) (RN (RL (33,7)) (RL (32,19)))) (RN (RN (RL (44,45)) (RL (8,16))) (RL (50,54)))) (RN (RN (RN (RL (48,16)) (RL (9,15))) (RN (RL (40,37)) (RL (44,15)))) (RN (RN (RL (13,37)) (RL (2,14))) (RL (8,21))))) (RN (RN (RN (RN (RL (2,0)) (RL (1,21))) (RN (RL (2,17)) (RL (36,46)))) (RN (RN (RL (18,17)) (RL (33,57))) (RL (3,39)))) (RN (RN (RN (RL (12,4)) (RL (1,25))) (RL (44,14))) (RN (RN (RL (56,19)) (RL (10,0))) (RL (8,14)))))) (RN (RN (RN (RN (RN (RL (18,19)) (RL (34,51))) (RN (RL (32,38)) (RL (34,26)))) (RN (RN (RL (5,6)) (RL (18,54))) (RL (12,0)))) (RN (RN (RN (RL (18,16)) (RL (32,14))) (RN (RL (2,16)) (RL (48,38)))) (RN (RN (RL (10,6)) (RL (8,29))) (RL (48,54))))) (RN (RN (RN (RN (RL (36,38)) (RL (5,39))) (RN (RL (48,24)) (RL (40,17)))) (RN (RN (RL (56,58)) (RL (44,46))) (RL (44,6)))) (RN (RN (RN (RL (1,37)) (RL (3,51))) (RL (48,17))) (RN (RN (RL (33,0)) (RL (12,37))) (RL (35,58)))))))) (RN (RN (RN (RN (RN (RN (RN (RL (8,0)) (RL (2,22))) (RN (RL (50,26)) (RL (32,17)))) (RN (RN (RL (1,7)) (RL (8,15))) (RL (34,58)))) (RN (RN (RN (RL (36,6)) (RL (8,45))) (RN (RL (18,51)) (RL (41,26)))) (RN (RN (RL (8,17)) (RL (56,51))) (RL (56,57))))) (RN (RN (RN (RN (RL (18,26)) (RL (48,0))) (RN (RL (1,4)) (RL (36,20)))) (RN (RN (RL (2,26)) (RL (32,53))) (RL (2,4)))) (RN (RN (RN (RL (36,37)) (RL (40,6))) (RL (12,28))) (RN (RN (RL (12,14)) (RL (9,25))) (RL (8,7)))))) (RN (RN (RN (RN (RN (RL (5,37)) (RL (10,58))) (RN (RL (12,6)) (RL (34,19)))) (RN (RN (RL (10,26)) (RL (13,6))) (RL (9,37)))) (RN (RN (RN (RL (5,17)) (RL (32,4))) (RN (RL (52,20)) (RL (48,26)))) (RN (RN (RL (36,0)) (RL (5,46))) (RL (48,19))))) (RN (RN (RN (RN (RL (8,24)) (RL (5,22))) (RN (RL (40,49)) (RL (40,14)))) (RN (RN (RL (32,16)) (RL (41,45))) (RL (42,26)))) (RN (RN (RN (RL (3,37)) (RL (2,51))) (RL (36,14))) (RN (RN (RL (42,58)) (RL (12,21))) (RL (35,51))))))) (RN (RN (RN (RN (RN (RN (RL (1,0)) (RL (9,7))) (RN (RL (1,19)) (RL (32,51)))) (RN (RN (RL (18,6)) (RL (9,26))) (RL (3,0)))) (RN (RN (RN (RL (50,58)) (RL (11,37))) (RN (RL (50,51)) (RL (44,17)))) (RN (RN (RL (52,54)) (RL (3,14))) (RL (32,26))))) (RN (RN (RN (RN (RL (3,19)) (RL (2,49))) (RN (RL (3,49)) (RL (36,53)))) (RN (RN (RL (1,24)) (RL (36,7))) (RL (13,7)))) (RN (RN (RN (RL (8,4)) (RL (1,53))) (RL (1,6))) (RN (RN (RL (56,24)) (RL (10,7))) (RL (32,24)))))) (RN (RN (RN (RN (RN (RL (5,7)) (RL (35,19))) (RN (RL (33,19)) (RL (35,17)))) (RN (RN (RL (34,38)) (RL (32,23))) (RL (36,4)))) (RN (RN (RN (RL (5,21)) (RL (32,58))) (RL (18,49))) (RN (RN (RL (32,6)) (RL (9,6))) (RL (1,16))))) (RN (RN (RN (RN (RL (44,37)) (RL (8,6))) (RN (RL (50,19)) (RL (40,24)))) (RN (RN (RL (10,14)) (RL (52,6))) (RL (48,22)))) (RN (RN (RN (RL (33,17)) (RL (5,25))) (RL (3,58))) (RN (RN (RL (12,45)) (RL (12,46))) (RL (52,53))))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def stop_D2 : BTree StP := BL []
theorem stop_I2 : LevelNT true stop_T 2 stop_D2 := levelEmpty
noncomputable def stop_G3x0 : List StP := [([w57,w61,0xfffbfffbffeaffea,w83],[11,3,92,43,2,144,50,1,124]),([w14,w57,w61,w78],[2,11,43,34,44,50,36,122,1]),([w57,w61,w74,w78],[11,34,3,1,122,50,154,4,208,75]),([w8,w57,w61,w78],[11,34,1,3,44,2,122,75,168])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G3x0_ok : K true stop_T stop_t 2 stop_D2 stop_G3x0 = true := rfl
noncomputable def stop_G3x1 : List StP := [([0x0e0a0e0a3f2a3f2a,w57,w61,w83],[11,3,43,2,1,92,5,50,36]),([w57,w61,w78,w90],[11,43,56,2,36,124,34]),([w57,w78,w82,w99],[2,5,18,3,1,111,44,11,173]),([w57,w64,w66,w90],[11,36,2,92,14,4,97,124]),([w33,w51,w78,w82],[5,18,4,1,3,11,201,111])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G3x1_ok : K true stop_T stop_t 2 stop_D2 stop_G3x1 = true := rfl
noncomputable def stop_D3 : BTree StP := (BN (BN (BN (BN (BL stop_G3x0) (BL stop_G3x1)) (BL [])) (BL [])) (BL []))
theorem stop_I3 : LevelNT true stop_T 3 stop_D3 := (LN (LN (LN (LN (LL stop_B stop_W stop_I2 stop_G3x0_ok) (LL stop_B stop_W stop_I2 stop_G3x1_ok)) levelEmpty) levelEmpty) levelEmpty)
noncomputable def stop_G4x0 : List StP := [([w21,w56,w57,w74,w91],[2,3,6,5,39,1,75,71,22,44,50,32]),([w15,w21,w57,w74,w91],[3,2,6,1,5,9,39,11,22,75,131,115,32]),([w19,w57,w78,w83,w99],[59,3,2,7,12,56,1,5,44,34,238]),([w57,w61,w78,w83,w99],[56,7,3,2,1,59,50,11,33,36,34,29,68,245]),([w8,w57,w60,w77,w99],[2,1,12,59,18,17,5,11,54,8]),([w33,w57,w61,w66,w83],[4,43,1,2,3,10,11,92,164,162,14,132,36]),([w14,w40,w57,w61,w66],[2,14,3,1,34,11,36,4,43,123,97,132,0]),([w8,w33,w51,w60,w77],[4,1,5,18,17,12,6,42,101,11,30])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G4x0_ok : K true stop_T stop_t 3 stop_D3 stop_G4x0 = true := rfl
noncomputable def stop_G4x1 : List StP := [([w0,w57,w60,w74,w99],[1,3,59,37,2,5,28,39,56,44,11,22,54,249]),([w4,w57,w60,w74,w99],[2,1,3,5,25,140,33,39,56,44,11,22,34,249]),([w57,w61,w64,w66,w83],[11,2,3,56,14,92,97,1,184,43,0]),([w33,w51,w59,w74,w78],[5,18,1,31,3,4,11,65,26,29,111,42,0]),([w8,w33,w51,w59,w78],[31,1,5,18,16,3,68,4,11,42,116])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G4x1_ok : K true stop_T stop_t 3 stop_D3 stop_G4x1 = true := rfl
noncomputable def stop_G4x2 : List StP := [([w56,w57,w74,w78,w99],[5,3,2,1,59,56,22,33,34,44,4,11,37,29,39]),([w8,w56,w57,w78,w99],[5,8,3,37,1,17,50,44,2,56,195,243]),([w15,w57,w74,w78,w99],[5,1,2,3,8,59,22,89,131,115,154,77,37,29,0]),([w8,w15,w57,w78,w99],[5,8,1,17,56,3,131,2,59,37,168,0]),([w57,w59,w74,w78,w99],[59,1,5,60,3,2,56,44,4,11,33,34,37,0]),([w8,w57,w59,w78,w99],[59,3,17,5,1,18,44,2,68,11,34,75,177]),([w40,w57,w61,0xfff1fff1ffc0ffc0,w83],[14,3,55,2,132,11,4,43,144,97,34,124,0]),([w40,w52,w60,w74,w99],[2,1,70,3,8,5,4,33,89,44,37,103,116,22,157,249])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G4x2_ok : K true stop_T stop_t 3 stop_D3 stop_G4x2 = true := rfl
noncomputable def stop_G4x3 : List StP := [([w56,w57,w78,w83,w98],[3,39,8,5,17,11,71,92,22,4,50,75,29]),([w57,w61,w78,w83],[11,5,2,14,34,43,205,3,13,23,0]),([w18,w57,w74,w78,w99],[59,1,54,12,2,3,34,56,89,5,44,4,37]),([w8,w18,w57,w78,w99],[59,3,17,34,54,1,18,44,2,5]),([w40,w57,w61,w66,w90],[2,36,14,3,43,11,4,56,97,124,34,0]),([w52,w55,w60,w78,w83],[6,8,1,63,3,5,31,4,32,29,33,22,37]),([w40,w51,w78,w82,w99],[1,3,18,5,2,73,4,212,111,11,173,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G4x3_ok : K true stop_T stop_t 3 stop_D3 stop_G4x3 = true := rfl
noncomputable def stop_G4x4 : List StP := [([w56,w57,w78,w83,w92],[3,2,8,1,43,13,23,56,33,44,11,88,29])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G4x4_ok : K true stop_T stop_t 3 stop_D3 stop_G4x4 = true := rfl
noncomputable def stop_G4x5 : List StP := [([w56,w57,w76,w83,w91],[2,3,6,5,39,71,1,22,44,50,75,46]),([w57,w60,w75,w83,w99],[59,1,2,3,5,56,4,44,11,28,22,54,37,39,46])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G4x5_ok : K true stop_T stop_t 3 stop_D3 stop_G4x5 = true := rfl
noncomputable def stop_D4 : BTree StP := (BN (BN (BN (BN (BN (BL stop_G4x0) (BN (BL stop_G4x1) (BL stop_G4x2))) (BL stop_G4x3)) (BL [])) (BL stop_G4x4)) (BL stop_G4x5))
theorem stop_I4 : LevelNT true stop_T 4 stop_D4 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I3 stop_G4x0_ok) (LN (LL stop_B stop_W stop_I3 stop_G4x1_ok) (LL stop_B stop_W stop_I3 stop_G4x2_ok))) (LL stop_B stop_W stop_I3 stop_G4x3_ok)) levelEmpty) (LL stop_B stop_W stop_I3 stop_G4x4_ok)) (LL stop_B stop_W stop_I3 stop_G4x5_ok))
noncomputable def stop_G5x0 : List StP := [([w21,w57,w60,w74,w91],[25,60,9,37,6,2,16,24,11,39,1,14,21,230,228,0]),([w18,w57,w78,w83,w99],[18,2,7,3,59,12,54,1,34,17,13,14,69,5,236,244,241,257,258,0]),([w8,w51,w56,w57,w78,w91],[5,6,8,3,37,1,9,29,50,44,2,11,75,83,125,276,0]),([w8,w15,w51,w57,w78,w91],[5,1,9,6,8,3,37,29,115,131,2,25,122,75,170,278,0]),([w33,w56,w57,w66,w83,w99],[10,3,2,1,4,41,38,89,33,39,77,55,22,34,309]),([w33,w57,w59,w66,w83,w99],[4,10,3,18,2,1,38,7,33,43,14,55,36,34]),([w40,w57,w61,w66,w83,w99],[2,14,1,7,56,10,3,4,33,43,41,11,55,36,34,29,68,245,0]),([w40,w57,w60,w70,w83,w99],[1,2,42,108,19,7,41,3,4,33,56,10,14,103,22,225]),([w30,w51,w60,w78,w83,w98],[11,1,4,20,3,15,40,12,78,96,5,74,22]),([w32,w51,w60,w78,w83,w94],[8,107,4,10,3,15,53,12,65,101,5,30,22,17,31]),([0x5555555544004400,w51,w60,w78,w83,w98],[11,1,4,66,3,15,17,12,188,180,65,101,5,22]),([w33,w51,w59,w78,w83,w99],[4,3,10,17,18,1,12,73,65,101,5,30,36,31,242]),([w40,w51,w59,w73,w83,w99],[4,2,3,7,1,10,12,26,148,151,11,55,36,102]),([w40,w51,w59,w70,w83,w99],[4,2,3,42,1,7,10,26,13,30,56,23,102]),([0x5500555555005544,w40,w51,w60,w83,w99],[1,3,42,2,4,10,7,17,26,30,56,8,22,19,31]),([w40,w51,w59,w69,w83,w99],[4,2,3,7,1,10,12,26,148,151,11,55,36,102])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x0_ok : K true stop_T stop_t 4 stop_D4 stop_G5x0 = true := rfl
noncomputable def stop_G5x1 : List StP := [([w8,w57,w60,w78,w83,w99],[18,1,5,8,59,17,73,2,3,36,130,7,37,46,138,235]),([w33,w57,w59,w66,w83,w91],[4,43,1,2,3,10,11,92,164,88,5,162,14,18,63,132,36,67,31,66,61,32,85]),([w38,w51,w60,w78,w83,w91],[8,9,4,3,6,16,15,40,7,12,5,22,82,32,364]),([w30,w51,w60,w78,w83,w94],[8,107,4,3,15,40,12,7,26,61,78,96,5,30,22,1,31]),([w30,w51,w59,w78,w83,w99],[4,3,15,1,7,12,93,53,26,61,78,96,5,33,36,31,255]),([w5,w30,w51,w60,w78,w83],[11,31,4,24,8,5,6,49,85,104,1,15,40,26,78,76,158]),([w32,w51,w60,w78,w83,w91],[8,17,4,3,6,16,15,40,10,65,5,9,29,22,61,32]),([w31,w51,w60,w78,w83,w92],[23,17,4,18,20,3,13,1,189,96,5,12,85]),([w8,w40,w51,w59,w78,w99],[3,17,18,1,5,16,12,42,50,2,37,30,116,11,31,177,0]),([w33,w51,w59,w78,w83,w91],[16,15,17,4,3,10,9,1,65,29,36,66,61,32,85,242]),([w44,w51,w60,w78,w83,w91],[11,40,2,5,3,8,17,6,7,127,50,29,15,22,32])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x1_ok : K true stop_T stop_t 4 stop_D4 stop_G5x1 = true := rfl
noncomputable def stop_G5x2 : List StP := [([w57,w60,w78,w83,w91,w98],[11,39,3,17,81,15,1,4,50,22,67,30,72,76,29,68,6]),([w51,w56,w57,w74,w78,w91],[6,9,3,2,1,8,25,5,11,29,83,22,44,4,37,32,0]),([w15,w51,w57,w74,w78,w91],[6,1,3,2,9,8,83,5,25,22,122,29,115,77,37,32,0]),([w4,w51,w57,w60,w74,w91],[1,3,8,25,2,5,9,21,33,6,11,29,169,44,63,22,230,283,0]),([w15,w33,w57,w66,w83,w99],[2,10,3,1,77,56,38,14,33,89,4,34,39,0]),([w19,w40,w57,w66,w83,w99],[2,3,10,7,41,12,1,14,34,33,56,5,4,92,238,0]),([w51,0xddddddddcc88cc88,w60,w78,w83,w91],[11,4,3,1,6,16,15,17,12,39,7,5,22,31,135,63,32]),([w30,w51,w60,w78,w83,w95],[11,31,49,20,3,15,24,40,1,207,96,5,87]),([w40,w51,w52,w60,w74,w91],[1,5,26,3,9,70,2,21,39,37,63,11,157,6,22,283,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x2_ok : K true stop_T stop_t 4 stop_D4 stop_G5x2 = true := rfl
noncomputable def stop_G5x3 : List StP := [([w57,w60,w74,w78,w99],[59,1,5,18,8,14,2,24,27,60,17,12,37,235,225,249,259,260,0]),([w8,w57,w60,w78,w99],[18,1,5,8,14,37,73,17,24,59,12,2,225,235,261,263,264,265,0]),([w56,w57,w78,w83,w91,w99],[3,2,1,25,7,71,33,22,67,53,34,44,80,88,72,76,29,68,6,242]),([w15,w57,w78,w83,w91,w99],[3,2,7,1,71,8,25,22,53,67,115,56,80,88,72,76,29,6,246,242]),([w57,w59,w78,w83,w91,w99],[25,2,3,1,7,71,44,33,36,67,53,34,80,88,72,76,29,68,5,255]),([w40,w51,w59,w74,w78,w99],[18,1,5,16,12,17,60,50,4,30,3,111,2,11,31,42,0]),([w0,w40,w51,w60,w74,w99],[1,3,42,26,2,18,5,28,6,89,63,30,11,22,54,370,0]),([w8,w40,w51,w60,w77,w99],[2,1,12,16,18,17,42,5,37,30,116,11,54,6,0]),([w4,w40,w51,w60,w74,w99],[2,17,3,26,121,18,5,1,6,63,9,11,22,54,370,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x3_ok : K true stop_T stop_t 4 stop_D4 stop_G5x3 = true := rfl
noncomputable def stop_G5x4 : List StP := [([w57,w60,w77,w78,w83,w99],[59,1,3,18,5,17,12,2,11,22,54,7,8,39,0]),([w0,w57,w60,w78,w83,w99],[18,1,12,3,59,5,7,2,8,11,33,22,54,153,247,266,221,236,0]),([w57,w60,w74,w78,w91,w99],[25,1,3,2,71,44,4,22,33,67,53,34,37,72,76,29,68,39,6,260,270,225,230,0]),([w8,w57,w60,w78,w91,w99],[1,25,3,37,8,15,17,44,2,76,72,29,18,67,53,198,140,75,6,264,271]),([w4,w57,w60,w78,w83,w99],[18,1,5,3,8,17,25,73,2,76,72,22,140,29,247,0]),([w51,0xeeeeeeee00440044,w60,w78,w83,w91],[8,9,4,3,5,16,17,21,100,29,73,26,6,1,22,135,95,292]),([w40,w57,w60,w68,w83,w99],[1,2,42,8,5,7,41,155,10,73,33,154,14,103,160,248]),([w8,w30,w50,w51,w60,w91],[4,1,125,6,12,37,15,11,17,98,127,63,170,5,8,31]),([w30,w51,w52,w60,w78,w83],[5,1,7,3,9,63,8,6,113,150,26,46,11,29,32,22,0]),([w33,w51,w60,w74,w78,w99],[17,18,3,4,1,12,6,73,65,101,26,5,30,111,8,22,42,63,260,370,0]),([w8,w33,w51,w60,w78,w99],[1,3,42,18,17,12,16,6,65,4,37,5,30,116,8,264,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x4_ok : K true stop_T stop_t 4 stop_D4 stop_G5x4 = true := rfl
noncomputable def stop_G5x5 : List StP := [([w2,w57,w60,w78,w83,w99],[2,14,5,8,1,7,3,18,53,67,25,71,33,22,29]),([w24,w51,w56,w57,w78,w83],[3,7,1,6,2,5,9,46,11,8,29,83,22,44,50,239]),([w33,w57,w59,w66,w83],[4,5,34,2,3,10,57,13,43,38,147,60,91,14,309,244]),([w40,w57,w61,w66,w83],[1,2,14,3,43,11,206,147,10,13,23,4,5,245,315,314,316,0]),([w4,w51,w55,w60,w78,w83],[17,3,6,82,9,63,12,18,113,5,4,32,11,1,22,0]),([w3,w30,w51,w60,w78,w83],[8,31,4,12,15,1,3,5,49,104,40,26,46,24,37]),([w21,w30,w51,w60,w74,w91],[1,3,98,4,11,15,40,26,39,74,6,63,5,22,288]),([w41,w51,w60,w78,w83,w99],[4,3,1,7,12,15,18,53,93,6,30,182,74,22,5,54,266]),([w30,w51,w60,w74,w78,w99],[1,15,3,4,12,6,18,93,53,78,96,26,5,30,117,11,22,74,37,63,260,370,371]),([w8,w30,w51,w60,w78,w99],[1,3,37,15,12,17,6,96,78,4,18,93,53,125,121,5,30,152,11,264,372,230]),([w33,w51,w59,w78,w83],[5,18,31,13,4,3,10,41,38,16,19,11,393,253,242,0]),([w33,w51,w60,w77,w78,w83],[5,18,1,3,17,16,91,12,11,65,30,22,10,4,0]),([w40,w52,w60,w78,w83,w99],[18,1,3,5,8,17,10,73,7,44,50,30,2,72,22,29,247,0]),([w33,w51,w60,w74,w78,w91],[8,17,6,16,15,3,1,4,9,65,5,29,22,42,32,63,373]),([w8,w33,w51,w60,w78,w91],[1,9,8,15,16,6,3,42,65,4,32,37,5,121]),([w24,w40,w60,w70,w83,w99],[4,1,2,42,26,3,18,57,23,70,30,51,103,22]),([w18,w40,w51,w70,w83,w99],[4,2,7,10,3,42,1,56,30,19,26,144]),([w18,w40,w51,w69,w83,w99],[4,2,3,7,10,12,1,151,148,19,26,34])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x5_ok : K true stop_T stop_t 4 stop_D4 stop_G5x5 = true := rfl
noncomputable def stop_G5x6 : List StP := [([w57,w60,w78,w83,w98],[11,1,2,14,5,73,8,80,24,17,19,39,23,13,12,225,221,0]),([w50,w56,w57,w78,w83,w91],[3,6,1,39,5,17,8,11,178,7,29,71,22,4,50,75,46,0]),([w21,w56,w57,w78,w83,w91],[3,6,5,1,11,25,9,8,39,29,71,22,37,46,0]),([w15,w21,w57,w78,w83,w91],[3,6,1,83,9,5,71,11,22,8,39,29,115,37,46,0]),([w18,w57,w78,w83,w91,w99],[25,3,2,7,1,12,53,67,44,80,88,72,76,31,258,269]),([w36,w57,w60,w66,w83,w99],[4,7,1,10,2,3,18,8,19,33,14,145,28,22]),([w46,w57,w60,w66,w83,w99],[57,7,1,2,14,39,19,3,13,41,4,28,166,225]),([w18,w30,w51,w78,w83,w99],[4,3,7,12,1,15,53,93,30,18,26,61,78,96,54,34,369,258]),([w8,w16,w30,w51,w60,w91],[3,11,37,15,1,98,40,49,127,204,68,85,32,152,17,5]),([w0,w33,w51,w60,w78,w83],[1,12,5,18,63,3,10,17,113,8,31,4,11,65,30,22,393]),([w18,w40,w51,w74,w78,w99],[1,12,18,54,17,31,3,30,5,73,44,50,4,111,2,34,42,0]),([w8,w18,w40,w51,w78,w99],[3,17,18,1,54,31,50,44,12,2,30,5,73,37,42,116,34,0]),([w36,w51,w60,w78,w83,w99],[17,4,10,3,16,12,18,1,6,19,65,30,8,22,267]),([w4,w33,w51,w60,w78,w83],[5,8,17,3,18,1,6,63,113,4,32,82,65,9,29,22,121]),([w18,w33,w51,w78,w83,w91],[17,34,3,4,31,10,16,9,15,12,1,65,54,61,21]),([w28,w51,w60,w79,w83,w91],[39,1,99,52,4,20,3,16,78,5,23,32,85]),([w40,w48,w60,w66,w83,w99],[1,2,38,11,3,8,17,4,73,172,94,18,28,22,70])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x6_ok : K true stop_T stop_t 4 stop_D4 stop_G5x6 = true := rfl
noncomputable def stop_G5x7 : List StP := [([w56,w57,w78,w83,w99],[2,3,5,8,7,1,59,17,24,14,19,13,12,56,236,239,240,237,241,242,0]),([w15,w57,w78,w83,w99],[2,7,24,8,19,1,56,12,14,112,59,17,13,221,236,244,246,0]),([w57,w59,w78,w83,w99],[59,2,14,18,7,1,5,60,12,17,13,11,34,236,253,244,254,255,256,0]),([w51,w56,w57,w78,w83,w99],[2,3,7,1,12,5,6,30,67,59,8,83,33,22,44,50]),([w51,w57,w59,w78,w83,w99],[2,3,7,1,12,25,18,30,67,83,44,5,33,36,31,268,254]),([w1,w56,w57,w78,w83,w91],[7,3,9,1,2,5,6,11,8,29,71,22,44,50,46,239]),([w18,w33,w57,w66,w83,w99],[4,41,2,10,3,38,33,89,92,310]),([w33,w51,w57,w59,w66,w83],[5,1,10,2,7,3,31,4,100,29,68,146,14,102,36]),([w51,w55,w60,w74,w78,w91],[9,6,1,3,4,12,15,16,11,117,5,22,37,32,63,260,288]),([w8,w51,w55,w60,w78,w91],[1,9,6,3,37,12,15,16,4,32,11,196,125,5,158,264]),([w43,w51,w60,w78,w83,w91],[15,40,2,5,3,8,6,49,1,44,50,106,29,22,37,46]),([w18,w33,w51,w78,w83,w99],[3,4,10,12,17,18,1,30,73,65,101,54,34,394,258]),([w33,w51,w59,w66,w83,w86],[5,1,10,2,7,31,57,120,68,4,100,102,13,14])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x7_ok : K true stop_T stop_t 4 stop_D4 stop_G5x7 = true := rfl
noncomputable def stop_G5x8 : List StP := [([w57,w60,w78,w83,w91,w92],[23,1,43,3,15,81,21,13,4,33,67,53,142,6]),([w57,w60,w78,w83,w88,w99],[1,2,7,5,8,3,59,112,44,18,33,22,14,29,236,221]),([w7,w57,w60,w78,w83,w99],[13,2,5,8,1,7,59,14,18,3,112,50,33,46,248,249]),([w30,w51,w60,w78,w83,w92],[23,1,4,15,20,3,13,93,53,78,96,5,74,12,85]),([w31,w51,w60,w78,w83,w91],[8,17,4,20,3,6,16,15,1,23,65,5,22,31,32])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x8_ok : K true stop_T stop_t 4 stop_D4 stop_G5x8 = true := rfl
noncomputable def stop_G5x9 : List StP := [([w57,w60,w78,w83,w92],[23,73,1,2,14,5,8,81,24,13,27,19,17,76,228,221,0]),([w40,w56,w57,w66,w83,w92],[2,3,8,1,14,43,13,23,33,4,88,56,55,97,11,108,29,0]),([w35,w57,w60,w66,w83,w99],[4,7,13,10,2,3,15,39,19,1,14,145,28]),([w35,w51,w60,w78,w83,w99],[1,4,10,3,16,12,15,13,6,19,78,30,11,74,267])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x9_ok : K true stop_T stop_t 4 stop_D4 stop_G5x9 = true := rfl
noncomputable def stop_G5x10 : List StP := [([w56,w57,w78,w83,w87,w91],[2,6,19,43,1,23,9,29,83,36,87,11,3,231]),([w15,w57,w78,w83,w87,w91],[2,5,43,1,83,119,19,9,6,23,130,36,3]),([w6,w56,w57,w78,w83,w91],[6,2,13,3,5,1,43,8,11,29,83,33,44,50,46,0]),([w57,w60,w78,w83,w99,w103],[59,1,2,7,18,19,12,23,33,36,69,29,3,8,250,267,236,221]),([w33,w57,w60,w66,w83,w103],[4,1,2,10,43,38,8,23,33,75,39,77,137,100,28,36,3,309]),([w37,w51,w60,w78,w83,w91],[23,13,4,15,20,3,127,1,6,16,5,74,31]),([w33,w51,w60,w78,w83,w103],[17,4,10,12,1,73,23,32,65,101,5,30,56,8,36,31,3,393]),([w40,w51,w60,w75,w83,w99],[1,2,25,3,10,18,5,33,4,44,63,30,176,11,28,22,54,46,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x10_ok : K true stop_T stop_t 4 stop_D4 stop_G5x10 = true := rfl
noncomputable def stop_G5x11 : List StP := [([w10,w57,w60,w78,w83,w99],[57,13,2,7,18,1,19,12,8,59,23,33,69,3,68,225,0]),([w10,w33,w57,w60,w66,w83],[4,13,43,2,8,3,10,100,34,108,29,23,33,142,77,14,28,139,305]),([w39,w51,w60,w78,w83,w91],[11,40,4,127,24,5,8,6,49,13,15,7]),([w10,w33,w51,w60,w78,w83],[16,18,13,4,17,19,57,10,6,63,12,23,30]),([w25,w40,w60,w78,w83,w99],[18,1,11,12,8,17,2,73,30,94,72,6,4,101,65,36,42,68,267]),([w10,w18,w24,w40,w66,w83],[1,18,4,2,34,14,123,23,69,3,12,30,89,179,172,94,16])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x11_ok : K true stop_T stop_t 4 stop_D4 stop_G5x11 = true := rfl
noncomputable def stop_G5x12 : List StP := [([w57,w60,w76,w83,w91],[11,1,2,14,5,16,6,81,24,9,19,39,23,13,21,228,221,0]),([w57,w60,w78,w83,w99,w102],[59,1,2,19,8,7,13,15,18,33,3,267]),([w51,w55,w60,w78,w83,w102],[9,4,7,1,32,136,6,11,18,16,5,13,3,267]),([w30,w51,w60,w76,w83,w91],[11,1,4,20,3,15,40,78,16,5,87,74,22,32,85]),([w33,w51,w60,w78,w83,w102],[8,17,4,10,13,16,15,32,46,6,5,9,200,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x12_ok : K true stop_T stop_t 4 stop_D4 stop_G5x12 = true := rfl
noncomputable def stop_D5 : BTree StP := (BN (BN (BN (BN (BN (BN (BL stop_G5x0) (BL stop_G5x1)) (BN (BL stop_G5x2) (BL stop_G5x3))) (BN (BN (BL stop_G5x4) (BL stop_G5x5)) (BN (BL stop_G5x6) (BL stop_G5x7)))) (BL [])) (BN (BL []) (BN (BL stop_G5x8) (BL stop_G5x9)))) (BN (BL stop_G5x10) (BN (BL stop_G5x11) (BL stop_G5x12))))
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := (LN (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I4 stop_G5x0_ok) (LL stop_B stop_W stop_I4 stop_G5x1_ok)) (LN (LL stop_B stop_W stop_I4 stop_G5x2_ok) (LL stop_B stop_W stop_I4 stop_G5x3_ok))) (LN (LN (LL stop_B stop_W stop_I4 stop_G5x4_ok) (LL stop_B stop_W stop_I4 stop_G5x5_ok)) (LN (LL stop_B stop_W stop_I4 stop_G5x6_ok) (LL stop_B stop_W stop_I4 stop_G5x7_ok)))) levelEmpty) (LN levelEmpty (LN (LL stop_B stop_W stop_I4 stop_G5x8_ok) (LL stop_B stop_W stop_I4 stop_G5x9_ok)))) (LN (LL stop_B stop_W stop_I4 stop_G5x10_ok) (LN (LL stop_B stop_W stop_I4 stop_G5x11_ok) (LL stop_B stop_W stop_I4 stop_G5x12_ok))))
noncomputable def stop_G6x0 : List StP := [([w8,w51,w57,w60,w78,w91],[1,5,12,6,25,8,16,9,37,14,24,21,2,11,75,135,228,229,291,264,232,271,265,0]),([w33,w57,w60,w66,w83,w99],[4,17,2,3,10,57,7,8,38,48,24,14,13,27,308,250,307,305,309,0]),([w13,w30,w51,w60,w78,w83,w91],[4,3,20,16,6,9,12,15,8,25,11,1,5,34,77,22,32,251,365,0]),([w21,w30,w51,w60,w78,w83,w91],[1,12,16,9,6,3,7,15,11,8,4,40,78,100,22,32,230,0]),([w16,w30,w51,w60,w78,w83,w91],[11,24,47,16,6,25,3,49,1,17,4,5,8,89,40,32,230,251,0]),([w8,w40,w50,w51,w60,w91],[17,6,2,125,9,42,11,15,12,5,98,16,24,21,75,8,230,262,290,386,0]),([w21,w40,w51,w60,w74,w91],[9,6,42,24,1,16,11,15,2,60,4,8,25,21,230,228,0]),([w33,w51,w60,w78,w83,w99],[17,4,3,10,16,18,38,13,41,6,25,9,49,24,252,250,392,393,0]),([w40,w51,w60,w78,w83,w91,w95],[11,1,3,9,16,27,20,15,24,8,49,50,113,87,32,85,6,409,366,0]),([w8,w16,w40,w51,w60,w91],[12,25,60,11,6,8,42,14,1,47,16,21,17,98,265,403,410,0]),([w29,w51,w60,w78,w83,w91],[12,5,11,4,58,17,6,16,15,20,25,13,9,21,221,229,412,251,413]),([w34,w51,w60,w78,w83,w91],[12,7,6,86,11,17,25,15,99,20,58,90,21,221,378,366,349,341]),([w18,w40,w51,w66,w83,w86,w99],[2,10,1,7,12,3,18,17,54,31,57,30,5,118,25,120,4,34,14]),([w40,w51,0xccccccccffffeeee,w60,w66,w83,w91],[26,2,7,9,21,5,1,10,3,23,8,16,28,22,333,395]),([w40,w51,w60,w73,w83,w99],[7,12,10,14,1,4,79,94,51,26,9,2,214,13,484,252,479,0]),([w24,w40,w51,w59,w66,w83,w99],[4,2,3,1,26,10,9,21,7,12,16,55,36,396,482,0]),([w40,w51,w60,w70,w83,w99],[7,13,10,19,17,42,51,24,26,18,4,27,41,57,70,490,385,0]),([w40,w51,w60,w69,w83,w99],[4,1,2,14,12,94,19,51,9,7,10,26,41,24,57,27,13,252,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x0_ok : K true stop_T stop_t 5 stop_D5 stop_G6x0 = true := rfl
noncomputable def stop_G6x1 : List StP := [([w51,w57,w60,w78,w83,w91,w100],[9,7,3,2,6,1,14,8,25,15,29,83,113,22,82,32,5,284,250,220,221]),([w40,w51,w56,w66,w83,w91,w100],[2,14,7,8,1,6,3,9,10,39,25,82,4,29,41,11,55,22,51,32,5,246]),([w15,w40,w51,w66,w83,w91,w100],[2,3,1,7,8,14,6,10,9,39,83,82,77,29,56,123,51,32,5,242]),([w30,w51,w60,w78,w83,w99],[1,4,3,20,16,15,62,47,6,25,9,24,49,13,5,251,365,230,229,250,357,0]),([w8,w40,w51,w60,w78,w99],[1,9,5,6,18,25,14,12,42,91,16,24,2,37,41,11,228,263,391,399,265,0]),([w33,w51,w60,w78,w83,w91],[8,16,17,4,3,6,47,20,13,25,9,38,15,49,24,32,252,401,250,393,0]),([w8,w24,w40,w51,w60,w78],[1,9,8,11,21,5,6,25,16,24,2,18,42,37,399,228,408,265]),([w8,w24,w40,w51,w60,w78,w83],[1,5,11,6,8,17,25,16,2,3,18,46,138,7,87,193,36,130,10,42,408]),([w5,w40,w51,w60,w78,w83,w91],[11,9,13,21,16,2,8,24,5,10,6,4,190,23,15,20,216,0]),([w40,w51,w60,w67,w83,w91,w97],[70,1,2,3,42,6,108,17,20,26,16,95,4,23,117,103,22,31,32,5]),([w5,w30,w40,w51,w60,w66,w83],[11,31,2,24,62,4,8,49,20,6,15,40,104,1,161,26,102,0]),([w40,w44,w51,w60,w66,w83,w91],[11,17,2,90,6,49,62,8,40,27,5,3,4,70,15,51,0]),([w40,0xc0c0f0f0c0c0c0c0,w51,w54,w66,w83,w91],[4,2,3,19,1,7,10,9,12,16,26,55,36,11,79,485,487,323])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x1_ok : K true stop_T stop_t 5 stop_D5 stop_G6x1 = true := rfl
noncomputable def stop_G6x2 : List StP := [([w51,w57,w60,w74,w78,w91],[1,60,25,9,8,3,2,6,16,5,24,27,11,29,14,4,37,21,224,226,260,289,270,283,0]),([w8,w51,w57,w60,w78,w83,w91],[1,5,8,25,6,16,9,7,2,3,43,37,229,290,232,0]),([w18,w40,w57,w66,w83,w99],[2,3,10,7,18,1,54,41,147,14,12,48,13,69,17,5,4,257,304,307,244,241,324,256,325,326,0]),([w33,w51,w57,w60,w66,w83,w99],[1,10,2,3,7,4,38,6,88,33,5,18,30,67,8,77,14,64,28,22,306,0]),([w30,w51,w60,w65,w78,w83,w91],[4,12,20,1,8,25,6,16,3,15,40,5,106,11,9,33,24,32,251,0]),([w30,w50,w51,w60,w78,w83,w91],[1,3,16,6,15,4,11,17,12,40,78,5,8,7,39,22,63,32,251,363,0]),([w40,w51,w60,w78,w83,w91,w98],[11,1,3,9,16,2,20,15,21,4,50,87,22,6,384,366,0]),([w18,w40,w51,w78,w83,w99],[3,10,54,25,18,2,12,31,1,16,9,41,14,69,13,5,4,34,221,257,382,383,246,0]),([w24,w40,w51,w60,w74,w78],[1,60,9,8,3,6,11,5,2,24,27,16,18,25,4,29,42,224,398,406,407]),([w4,w40,w51,w60,w74,w91],[8,17,21,47,26,9,24,5,2,25,104,27,6,63,12,230,398,373,0]),([w33,w51,w60,w66,w83,w86,w99],[1,10,2,7,120,4,12,57,17,6,118,165,5,30,18,8,28,141,14,64,435,0]),([w32,w40,w51,w60,w66,w83,w94],[8,107,2,3,38,15,10,53,4,6,7,5,64,30,28,22,17,0]),([w33,w40,w51,w59,w66,w83,w99],[2,3,38,17,18,10,1,4,7,5,63,30,55,36,31,242,319,333,0]),([w24,w40,w59,w66,w83,w99],[21,9,2,4,35,14,10,18,41,11,48,13,23,7,34,242,481,483,482])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x2_ok : K true stop_T stop_t 5 stop_D5 stop_G6x2 = true := rfl
noncomputable def stop_G6x3 : List StP := [([w57,w60,w78,w83,w91,w99],[25,1,2,14,81,8,21,15,9,24,27,13,6,252,236,221,230,229,250,220,225,235,0]),([w51,w57,w60,w78,w83,w91,w99],[9,2,3,7,25,1,12,21,44,80,82,252,221,220]),([w40,w56,w57,w66,w83,w91,w99],[2,14,1,7,8,47,3,10,33,4,80,88,71,55,22,67,53,66,61,72,76,29,6,242,0]),([w15,w40,w57,w66,w83,w91,w99],[2,3,1,7,8,14,10,71,33,47,53,67,77,80,88,66,61,72,76,29,6,246,242,0]),([w40,w57,w59,w66,w83,w91,w99],[2,14,1,7,47,10,3,4,33,80,88,43,71,55,36,67,53,34,66,61,72,76,29,68,5,323,0]),([w33,w51,w57,w60,w66,w83,w91],[7,1,10,3,6,2,8,4,9,38,39,82,100,77,14,64,28,22,51,32,308]),([w26,w40,w59,w66,w83,w91,w99],[2,3,17,38,4,26,10,15,7,1,18,11,16,55,36,67,53,34,66,61,72,76,5,323]),([w51,w55,w60,w78,w83,w91],[9,13,4,3,6,84,178,25,15,12,16,49,24,32,251,250,363,219,364,0]),([w40,w51,w60,w78,w83,w91,w94],[40,8,12,15,16,2,9,10,3,21,4,50,22,53,1,66,61,6,381,382,383,0]),([w40,w51,w60,w74,w78,w99],[1,60,25,18,17,6,14,2,41,5,24,16,27,4,12,11,42,224,259,385,398,0]),([w8,w40,w51,w60,w78,w83,w99],[1,25,18,5,6,16,91,17,2,3,7,30,176,137,11,36,130,10,42,46,138,391,0]),([w40,w51,w59,w78,w83,w91,w99],[3,16,10,1,9,2,12,15,21,4,36,66,61,5,242,253,383,0]),([w18,w40,w51,w78,w83,w91],[12,10,31,69,1,34,25,47,9,20,4,14,15,21,221,378,383,258,341]),([w40,w51,w60,w66,w83,0xffffaaaacccc8888,w99],[4,1,2,3,7,10,12,18,17,57,25,30,11,28,22,5,54,6]),([w33,w51,w60,w66,w83,w86,w91],[8,7,1,10,6,2,9,120,4,11,165,82,181,100,18,28,141,51,14,197,64,346]),([w38,w40,w51,w60,w66,w83,w91],[4,8,9,2,3,6,7,40,10,15,12,5,64,28,22,51,32,380,447,0]),([w30,w40,w51,w60,w66,w83,w94],[8,107,2,3,15,4,6,40,12,26,66,61,110,134,5,37,64,30,70,28,22,1,163,51,0]),([w30,w40,w51,w60,w67,w83,w91],[70,1,2,3,98,20,117,40,4,26,5,166,74,6,64,23,103,22,367]),([w30,w40,w51,w59,w66,w83,w99],[2,3,15,1,7,4,10,12,26,93,53,66,61,110,134,5,33,55,36,31,323,0]),([w32,w40,w51,w60,w66,w83,w91],[8,17,2,3,6,38,15,40,10,4,7,5,64,9,28,22,51,32,355,0]),([w33,w40,w51,w59,w66,w83,w91],[15,17,2,3,38,4,10,55,36,333,242,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x3_ok : K true stop_T stop_t 5 stop_D5 stop_G6x3 = true := rfl
noncomputable def stop_G6x4 : List StP := [([w4,w51,w57,w60,w78,w83,w91],[1,21,8,16,9,3,84,5,17,25,2,6,29,22,82,230,227,251,0]),([w2,w40,w57,w60,w66,w83,w99],[2,14,5,1,3,8,10,7,88,80,18,53,67,26,33,47,71,28,22,29,0]),([w30,w51,w60,w74,w78,w91],[15,40,47,62,9,16,6,24,4,25,49,5,37,63,260,367,368,373,371,0]),([w8,w30,w51,w60,w78,w91],[15,40,9,62,98,8,25,24,6,16,11,4,5,264,367,368,229,372,0]),([w40,w51,w60,w77,w78,w83,w99],[1,3,18,16,17,12,91,5,2,4,50,30,11,22,54,10,6,79,400,0]),([w40,w51,w60,w74,w78,w91,w99],[1,16,3,9,2,15,21,4,12,117,22,42,6,398,385,259,402,378,230,0]),([w40,w51,w52,w60,w78,w83,w91],[1,3,5,9,16,10,8,21,149,7,50,11,70,29,2,6,22,66,428,227,427,0]),([w29,w51,w60,w66,w83,w91,w97],[11,17,2,3,26,20,15,13,90,6,27,95,4,29,31,194,5,446])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x4_ok : K true stop_T stop_t 5 stop_D5 stop_G6x4 = true := rfl
noncomputable def stop_G6x5 : List StP := [([w24,w51,w57,w60,w78,w83],[13,19,7,6,3,25,9,16,8,27,29,14,24,224,252,228,221,247,0]),([w2,w51,w57,w60,w78,w83,w91],[9,2,14,8,1,7,3,5,25,6,15,29,83,191,22,79,46,286,287,0]),([w18,w40,w57,w66,w83,w91,w99],[2,3,1,47,7,10,34,14,12,33,53,67,4,80,88,92,66,61,72,76,31,326,269,0]),([w2,w40,w51,w56,w66,w83,w91],[105,47,8,9,2,14,1,7,3,10,5,6,25,55,22,79,46]),([w2,w15,w40,w51,w66,w83,w91],[9,169,71,2,7,14,1,10,8,3,5,6,83,29,79,46]),([w40,w51,w57,w60,w68,w83,w91],[1,2,42,6,5,8,7,10,14,9,39,16,155,70,103,160,46,282,338,341,0]),([w8,w30,w51,w60,w78,w83,w91],[11,1,25,6,16,8,17,15,7,20,4,3,31,37,229,368]),([w0,w40,w51,w60,w78,w83,w99],[1,12,16,3,10,18,5,17,2,6,7,50,30,94,11,22,54,153,400,221,382,0]),([w18,w40,w51,w78,w83,w91,w99],[3,1,9,16,10,2,12,15,21,4,66,61,31,246,396,257,0]),([w4,w40,w51,w60,w78,w83,w99],[1,21,16,18,5,17,3,61,91,2,6,82,50,9,203,12,11,22,54,153,404,356,0]),([w40,w41,w51,w60,w66,w83,w99],[4,1,2,3,7,10,12,15,74,18,53,93,6,30,192,28,22,5,54,266,0]),([w40,w51,w59,w66,w83,w100],[2,14,12,1,18,26,10,133,7,41,5,60,35,13,4,11,54,474,253,333,475]),([w18,w24,w40,w66,w83,w99],[21,14,9,2,10,4,35,18,41,123,7,48,13,34,11,31,246,333,481,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x5_ok : K true stop_T stop_t 5 stop_D5 stop_G6x5 = true := rfl
noncomputable def stop_G6x6 : List StP := [([w50,w57,w60,w78,w83,w91],[17,19,6,3,23,43,15,8,13,39,9,81,149,7,29,14,24,21,224,221,226,223,0]),([w21,w57,w60,w78,w83,w91],[16,9,12,6,23,19,13,39,7,14,24,21,230,228,0]),([w51,w56,w57,w78,w83,w91],[2,3,6,84,9,13,19,8,25,12,14,21,83,220,242,275,231,274,0]),([w15,w51,w57,w78,w83,w91],[12,7,6,19,8,9,13,83,2,14,129,84,21,25,221,246,220,274,0]),([w33,w57,w60,w66,w83,w91,w99],[4,1,10,3,15,2,7,38,33,88,80,39,14,28,22,67,53,34,66,61,72,76,6,0]),([w47,w51,w60,w78,w83,w91],[17,7,19,6,58,25,14,52,8,84,21,9,224,379,228,251,220]),([w40,w51,w60,w78,w83,w98],[11,1,14,5,9,16,2,66,12,6,91,25,24,23,27,13,19,4,384,385,222,0]),([w33,w51,w60,w78,w83,w91,w99],[17,4,3,16,10,15,21,9,1,65,12,22,66,61,6,252,0]),([0x0000555500004444,w40,w51,w60,w66,w83,w99],[17,2,57,7,3,4,10,18,1,19,26,38,5,25,30,8,28,22,31,85,385,357]),([w18,w30,w40,w51,w66,w83,w99],[2,3,1,4,15,7,10,12,53,93,30,26,18,66,61,110,134,54,34,369,326,0]),([w45,w51,w60,w66,w83,w91,0xffffffffaaaaeeee],[23,13,2,3,39,20,1,14,6,26,16,95,4,52,28,31,32,5]),([0x0000ffff0000eeee,w40,w51,w60,w66,w83,w99],[7,13,2,26,19,57,6,18,1,10,3,16,30,8,28,385,357]),([w40,w51,w60,w66,w83,0xffff5555ffff4444,w99],[4,1,2,7,10,18,19,6,17,38,25,30,137,8,28,36,3,477,327]),([w36,w40,w51,w60,w66,w83,w99],[17,2,3,38,18,6,19,1,10,4,7,30,8,28,22,303,327,0]),([w40,w46,w51,w60,w66,w83,w99],[1,2,3,18,19,6,14,26,57,13,10,4,89,16,30,8,28,385,357,0]),([w18,w33,w40,w51,w66,w83,w91],[17,34,2,3,31,38,15,1,10,9,4,7,54,146,102,21,257,0]),([w40,w51,w60,w70,w83,w91,w99],[4,1,2,3,26,42,9,10,7,171,18,15,70,103,22,66,61,51,338,341,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x6_ok : K true stop_T stop_t 5 stop_D5 stop_G6x6 = true := rfl
noncomputable def stop_G6x7 : List StP := [([w57,w60,w78,w83,w99],[59,1,2,14,5,18,8,7,24,17,19,13,12,221,236,235,250,225,247,252,0]),([w51,w57,w60,w78,w83,w99],[12,7,5,25,9,2,14,6,13,221,224,252,228,250,0]),([w1,w57,w60,w78,w83,w91],[13,7,19,6,3,25,9,15,8,27,81,11,29,14,24,21,224,228,247,221,251,272,0]),([w40,w56,w57,w66,w83,w99],[2,14,5,24,109,1,7,10,41,48,19,13,12,33,4,56,241,304,239,313,312,237,242,0]),([w15,w40,w57,w66,w83,w99],[2,24,8,10,7,1,19,14,56,12,112,41,13,218,237,244,304,317,246,0]),([w40,w57,w59,w66,w83,w99],[2,14,12,1,5,7,41,18,10,60,48,13,4,33,11,34,253,304,320,269,321,244,322,323,256,0]),([w40,w51,w56,w57,w66,w83,w99],[2,14,12,1,5,6,10,7,41,8,55,22,312,237,0]),([w40,w51,w57,w59,w66,w83,w99],[2,14,12,1,10,7,5,33,18,55,36,31,320,329,328,244,330,322,0]),([w1,w40,w56,w57,w66,w83,w91],[3,2,7,9,6,10,1,14,5,8,39,11,29,4,71,55,22,51,46,239,0]),([w24,w40,w51,w56,w57,w66,w83],[3,2,6,1,7,10,5,8,14,9,51,46,39,4,11,29,55,22,239,336,0]),([w26,w40,w59,w66,w83,w99],[2,3,38,17,4,10,211,48,41,18,5,60,13,118,7,11,34,253,311,320,242,360]),([w4,w30,w51,w60,w78,w83],[8,17,21,16,82,62,24,11,5,15,6,40,9,63,113,230,251,365,367,0]),([w3,w40,w51,w60,w78,w83,w91],[15,9,3,1,8,16,2,12,5,27,6,4,50,24,42,79,46,216,0]),([w40,w51,w60,w78,w83,w94],[167,19,6,58,107,14,10,25,41,27,16,8,12,4,15,24,224,380,381,382,379,228,0]),([w40,w51,w59,w78,w83,w99],[14,18,16,2,1,10,12,9,5,41,25,60,13,4,11,31,253,382,242,396,383,0]),([w8,w40,w51,w60,w78,w91,w99],[1,9,3,16,42,12,15,21,2,37,152,199,121,6,399,341,263,403,230,0]),([w42,w51,w60,w78,w83,w91],[13,7,19,6,15,25,8,40,14,9,16,47,27,24,20,21,224,349,366,228]),([w40,w51,w59,w66,w83,w86,w99],[2,17,10,7,3,18,5,1,57,19,118,25,120,4,30,11,55,13,31,14,0]),([0x3333333333332222,w40,w51,w60,w66,w83,w91],[7,1,2,26,12,6,9,3,11,16,70,28,22,185,333,395,345]),([w3,w30,w40,w51,w60,w66,w83],[8,31,2,12,4,6,15,40,3,5,104,49,1,161,26,79,46,37,70,102,24,163,0]),([w40,w43,w51,w60,w66,w83,w91],[58,2,3,6,40,49,15,14,5,27,1,4,39,89,106,29,22,51,46,0]),([w33,w40,w51,w59,w66,w83],[18,31,2,3,38,13,5,4,10,41,60,133,7,11,253,478,242,333,394,0]),([w18,w33,w40,w51,w66,w83,w99],[2,3,38,10,17,18,1,4,30,7,54,31,146,34,394,360,326,0]),([w40,w48,w51,w60,w66,w83,w91],[11,1,2,38,19,3,8,17,6,4,16,26,5,70,28,22,51,358,345,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x7_ok : K true stop_T stop_t 5 stop_D5 stop_G6x7 = true := rfl
noncomputable def stop_G6x8 : List StP := [([w31,w40,w51,w60,w66,w83,w92],[23,17,2,3,134,18,20,13,4,1,26,5,43,6,64,28,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x8_ok : K true stop_T stop_t 5 stop_D5 stop_G6x8 = true := rfl
noncomputable def stop_G6x9 : List StP := [([w7,w51,w57,w60,w78,w83,w91],[13,2,5,9,8,6,7,14,25,16,3,129,50,229,282,283,0]),([w7,w40,w57,w60,w66,w83,w99],[13,2,5,7,8,14,10,1,41,3,118,33,112,28,46,305,247,0]),([w7,w15,w40,w51,w66,w83,w91],[13,7,119,2,5,8,1,10,6,14,77,3,33,23,31,129,183,51,46,299,341,274]),([w35,w51,w57,w60,w66,w83,w91],[7,13,10,3,6,2,9,4,39,43,14,82,11,75,77,145,64,28,51,46,352,0]),([w45,w51,w60,w66,w83,w91,w97],[23,13,2,26,3,20,8,6,14,1,16,95,4,52,28,31,33,89,32,5,445]),([w31,w40,w51,w60,w66,w83,w91],[8,17,2,3,62,6,15,1,20,4,26,5,64,23,28,22,31,470,0]),([w35,w40,w51,w60,w66,w83,w99],[1,2,3,110,15,6,19,10,13,4,7,18,74,30,11,28,327,0]),([0x0c0c0f0f0c0c0c0c,w40,w51,w54,w66,w83,w91],[4,2,3,19,7,10,12,1,9,16,26,34,79,487,485,326])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x9_ok : K true stop_T stop_t 5 stop_D5 stop_G6x9 = true := rfl
noncomputable def stop_G6x10 : List StP := [([w51,w57,w60,w78,w83,w88,w91],[9,7,6,2,5,3,1,8,25,23,29,129,44,16,22,14,32,279,220,221,0]),([w40,w57,w60,w66,w83,w88,w99],[1,2,8,10,5,38,7,3,41,33,112,28,22,14,297,304,218,0]),([w15,w40,w51,w66,w83,w88,w91],[2,6,1,3,7,10,8,5,33,23,22,31,39,129,141,77,29,123,112,51,14,32,298]),([w45,w51,w60,w78,w83,w91],[13,5,12,9,23,16,2,8,25,6,20,19,14,52,24,21,4,27,228,251,344]),([w45,w51,w60,w79,w83,w91],[39,1,6,2,23,14,5,16,9,20,13,52,25,27,4,229,282,222,344,0]),([w28,w45,w51,w60,w66,w83,w91],[39,1,2,3,52,99,20,4,6,26,5,14,64,23,28,32,342,293,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x10_ok : K true stop_T stop_t 5 stop_D5 stop_G6x10 = true := rfl
noncomputable def stop_G6x11 : List StP := [([w40,w57,w60,w66,w83,w91,w92],[1,2,3,43,23,15,20,81,21,13,4,33,142,28,67,53,6,0]),([w40,w51,w60,w78,w83,w91,w92],[23,1,3,16,2,15,20,9,21,13,4,50,6,301,0]),([w30,w40,w51,w60,w66,w83,w92],[23,1,2,3,62,15,20,4,13,26,93,53,5,43,74,6,64,28,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x11_ok : K true stop_T stop_t 5 stop_D5 stop_G6x11 = true := rfl
noncomputable def stop_G6x12 : List StP := [([w40,w57,w60,w66,w83,w92],[1,2,14,5,24,109,43,23,91,20,19,81,13,76,48,218,301,300,302,0]),([w40,w51,w60,w78,w83,w92],[1,5,159,16,23,25,6,91,24,2,13,20,19,4,27,228,301,0]),([w35,w51,w60,w78,w83,w91],[20,23,13,6,19,9,16,8,3,49,25,15,267,229,0]),([w40,w51,w60,w66,w83,w85,w99],[4,1,2,7,10,15,19,6,13,74,25,30,110,137,18,11,28,3,327]),([w30,w45,w51,w60,w66,w83,w91],[4,39,1,2,3,52,20,40,6,26,135,5,77,14,64,23,28,22,32,352,293,367])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x12_ok : K true stop_T stop_t 5 stop_D5 stop_G6x12 = true := rfl
noncomputable def stop_G6x13 : List StP := [([w10,w40,w57,w60,w66,w83,w99],[13,2,7,57,14,19,18,1,10,12,8,4,33,3,41,23,28,69,68,250,247,0]),([w10,w40,w51,w60,w78,w83,w99],[13,25,2,57,17,10,16,18,19,12,6,4,30,23,69,3,85,385,0]),([w25,w40,w51,w60,w78,w83,w91],[1,12,9,19,16,2,21,8,11,23,6,4,65,36,42,79,267,345,230,395,0]),([w25,w40,w51,w60,w66,w83,w97],[1,32,2,38,80,6,11,8,17,26,23,31,51,5,16,4,70,28,36,79,61,438]),([w10,w40,w51,w60,w66,w83,w100],[13,2,7,26,18,10,57,3,6,19,31,51,12,5,16,4,30,23,28,139,69,14]),([w10,w33,w40,w51,w60,w66,w83],[18,13,10,17,6,3,4,19,2,57,64,51,12,7,23,138,14,30,28,435,0]),([w10,w40,w51,w59,w66,w83,w99],[4,2,57,13,26,10,18,1,7,12,5,16,30,23,55,69,3,19,85,396,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x13_ok : K true stop_T stop_t 5 stop_D5 stop_G6x13 = true := rfl
noncomputable def stop_G6x14 : List StP := [([w40,w57,w60,w66,w83,w99,w103],[1,2,7,41,10,38,19,18,4,33,37,23,28,36,69,29,3,8,250,327,304,218,0]),([w40,w51,w60,w78,w83,w99,w103],[1,16,10,2,12,18,19,17,4,65,30,72,23,36,69,46,3,6,250,382,221,0]),([w39,w40,w51,w60,w66,w83,w91],[4,11,40,2,62,24,5,8,6,49,27,13,70,15,51,0]),([w33,w40,w51,w60,w66,w83,w103],[1,10,18,2,4,12,19,17,38,6,7,23,5,64,30,32,8,28,36,3,478,0]),([w10,w24,w40,w60,w66,w83,w99],[4,13,2,57,26,14,18,1,23,3,12,11,30,94,19,16,28,97,68,479,0]),([w10,w18,w40,w51,w66,w83,w99],[4,2,13,57,7,10,1,18,26,12,31,30,19,16,3,69,156,383,0]),([w10,w40,w51,w60,w70,w83,w99],[4,13,57,26,18,1,19,3,7,10,2,42,51,30,23,69,85,491]),([w10,w18,w40,w51,w66,w83,w91],[13,4,52,2,69,3,1,26,15,7,10,12,31,23,53,16,66,156,341,383,487,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x14_ok : K true stop_T stop_t 5 stop_D5 stop_G6x14 = true := rfl
noncomputable def stop_G6x15 : List StP := [([w57,w60,w78,w83,w87,w91],[13,19,23,43,6,16,9,27,81,3,224,229,0]),([w6,w57,w60,w78,w83,w91],[14,5,23,43,13,6,21,8,16,2,17,81,19,11,29,9,221,228,233,234,0]),([w40,w56,w57,w66,w83,w87,w91],[2,6,19,1,43,38,8,23,9,4,75,39,119,55,36,97,87,42,108,51,3,298,0]),([w15,w40,w57,w66,w83,w87,w91],[2,6,1,19,10,43,9,38,8,119,23,36,77,75,39,215,51,3,299,0]),([w30,w51,w60,w78,w83,w87,w91],[1,4,20,16,9,6,25,23,12,52,87,11,3,229]),([w8,w40,w51,w53,w60,w78,w91],[17,5,6,8,1,25,16,42,3,37,9,91,230,341,419,403])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x15_ok : K true stop_T stop_t 5 stop_D5 stop_G6x15 = true := rfl
noncomputable def stop_G6x16 : List StP := [([w30,w51,w60,w78,w83,w89,w91],[11,4,20,15,13,24,16,6,99,49,22,1,3,229,251,0]),([w25,w40,w60,w66,w83,w99],[19,26,9,10,12,4,18,27,8,41,48,35,38,58,36,327,333,488,489,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x16_ok : K true stop_T stop_t 5 stop_D5 stop_G6x16 = true := rfl
noncomputable def stop_G6x17 : List StP := [([w6,w30,w51,w60,w78,w83,w91],[13,4,16,6,40,20,52,23,3,11,12,78,5,68,74,32,251,367,0]),([w40,w51,w60,w78,w83,w91,w93],[11,1,21,8,6,17,16,10,20,7,78,87,15,36,31,85,3,5,421,366,420,426]),([w9,w40,w51,w59,w66,w83,w99],[4,2,57,1,3,26,10,15,9,7,12,21,5,16,11,55,36,69,396,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x17_ok : K true stop_T stop_t 5 stop_D5 stop_G6x17 = true := rfl
noncomputable def stop_G6x18 : List StP := [([w51,w57,w60,w78,w83,w91,w102],[9,7,8,25,1,2,21,19,16,79,46,3,6,229,267,0]),([w40,w57,w60,w66,w83,w99,w102],[1,2,8,19,10,7,41,13,15,4,33,210,72,18,28,3,250,327,0]),([w40,w51,w60,w76,w83,w91],[1,5,16,11,14,2,25,6,47,24,9,20,19,13,21,4,15,27,228,388,0]),([w40,w51,w60,w78,w83,w99,w102],[1,15,19,16,10,2,9,21,4,78,136,11,18,13,69,46,3,6,250,405,0]),([w40,w51,w55,w60,w66,w83,w102],[4,1,2,7,10,9,32,136,6,11,18,19,5,28,13,3,327,0]),([w33,w40,w51,w60,w66,w83,w102],[8,17,2,13,10,15,32,110,6,4,7,19,5,64,9,28,3,0]),([w9,w18,w40,w51,w66,w83,w99],[4,2,1,57,3,7,10,12,9,26,15,21,31,19,16,34,383,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x18_ok : K true stop_T stop_t 5 stop_D5 stop_G6x18 = true := rfl
noncomputable def stop_G6x19 : List StP := [([w6,w40,w56,w57,w66,w83,w91],[6,2,13,43,3,8,14,5,34,11,108,29,33,4,119,55,139,97,23,51,46,273,0]),([w30,w51,w60,w78,w83,w102],[20,15,40,32,9,49,16,11,19,8,5,3,267,229,0]),([w8,w40,w51,w60,w78,w91,w93],[8,17,11,1,6,16,42,98,21,78,85,3,37,15,31,5,421,420,422]),([w40,w51,w53,w60,w78,w83,w91],[5,9,12,25,10,6,8,16,1,149,7,11,70,68,91,2,3,36,46,374,379,424,425,419]),([w37,w40,w51,w60,w66,w83,w91],[4,23,13,2,3,62,6,15,20,1,26,5,43,74,64,28,31,389,390,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x19_ok : K true stop_T stop_t 5 stop_D5 stop_G6x19 = true := rfl
noncomputable def stop_D6 : BTree StP := (BN (BN (BN (BN (BN (BN (BL stop_G6x0) (BL stop_G6x1)) (BN (BL stop_G6x2) (BL stop_G6x3))) (BN (BN (BL stop_G6x4) (BL stop_G6x5)) (BN (BL stop_G6x6) (BL stop_G6x7)))) (BL stop_G6x8)) (BN (BL stop_G6x9) (BN (BN (BL stop_G6x10) (BL stop_G6x11)) (BL stop_G6x12)))) (BN (BN (BN (BL stop_G6x13) (BL stop_G6x14)) (BL stop_G6x15)) (BN (BL stop_G6x16) (BN (BL stop_G6x17) (BN (BL stop_G6x18) (BL stop_G6x19))))))
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_G6x0_ok) (LL stop_B stop_W stop_I5 stop_G6x1_ok)) (LN (LL stop_B stop_W stop_I5 stop_G6x2_ok) (LL stop_B stop_W stop_I5 stop_G6x3_ok))) (LN (LN (LL stop_B stop_W stop_I5 stop_G6x4_ok) (LL stop_B stop_W stop_I5 stop_G6x5_ok)) (LN (LL stop_B stop_W stop_I5 stop_G6x6_ok) (LL stop_B stop_W stop_I5 stop_G6x7_ok)))) (LL stop_B stop_W stop_I5 stop_G6x8_ok)) (LN (LL stop_B stop_W stop_I5 stop_G6x9_ok) (LN (LN (LL stop_B stop_W stop_I5 stop_G6x10_ok) (LL stop_B stop_W stop_I5 stop_G6x11_ok)) (LL stop_B stop_W stop_I5 stop_G6x12_ok)))) (LN (LN (LN (LL stop_B stop_W stop_I5 stop_G6x13_ok) (LL stop_B stop_W stop_I5 stop_G6x14_ok)) (LL stop_B stop_W stop_I5 stop_G6x15_ok)) (LN (LL stop_B stop_W stop_I5 stop_G6x16_ok) (LN (LL stop_B stop_W stop_I5 stop_G6x17_ok) (LN (LL stop_B stop_W stop_I5 stop_G6x18_ok) (LL stop_B stop_W stop_I5 stop_G6x19_ok))))))
noncomputable def stop_G7x0 : List StP := [([w30,w51,w60,w78,w83,w91],[15,40,20,62,49,23,24,16,9,6,13,25,5,251,365,367,368,331,0]),([w8,w40,w51,w60,w78,w91],[11,1,9,5,8,6,3,25,42,15,12,21,16,2,37,98,423,345,341,403,228,229,399,377,0]),([w40,w51,w60,w65,w66,w83,w91,w97],[2,12,58,1,20,105,6,14,8,17,26,16,95,4,106,11,15,9,55,24,107,32,5,333,252]),([w13,w40,w51,w60,w66,w83,w91,w97],[2,3,26,6,20,84,9,8,12,58,14,1,16,95,4,15,28,22,32,5,443,333,252,339]),([w30,w40,w51,w60,w65,w66,w83,w91],[2,3,62,1,8,20,15,4,40,49,6,26,5,64,106,11,9,55,24,318,339,450,0]),([w40,w51,w60,w66,w83,w99,w100],[1,2,14,12,26,10,18,6,7,41,9,35,27,24,48,13,4,45,333,250,252,476,218,332,328,435,0]),([w24,w40,w51,w60,w66,w83,w99],[4,1,2,3,35,10,12,9,21,7,297,252,218,479,335,0]),([w24,w40,w51,w60,w73,w83],[26,9,21,58,7,13,23,10,79,12,94,6,496,252,484,490,495,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x0_ok : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := rfl
noncomputable def stop_G7x1 : List StP := [([w40,w51,w60,w66,w83,w91,w100],[9,21,20,27,15,26,47,7,13,14,35,12,48,24,4,5,252,333,337,339,332,346,342]),([w40,w51,w57,w60,w66,w83,w91,w100],[1,2,14,6,3,10,9,7,8,26,82,29,28,22,51,32,5,252,250,333,294,218,0]),([w40,w51,w60,w66,w83,w97,w99],[17,3,20,27,6,15,47,26,80,24,35,14,9,12,48,13,4,45,252,333,443,229]),([w40,w51,w60,w73,w83,w91],[9,21,8,20,27,13,4,79,23,7,51,12,94,252,345,484,490,495,0]),([w5,w40,w51,w60,w66,w83,w91],[7,10,126,90,8,13,35,174,5,2,58,218,333,501,502,216,0]),([w40,w51,w60,w69,w83,w91],[9,171,8,20,27,13,4,26,19,23,7,51,12,94,24,252,509,345,507,508,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x1_ok : K true stop_T stop_t 6 stop_D6 stop_G7x1 = true := rfl
noncomputable def stop_G7x2 : List StP := [([w40,w51,w60,w78,w83,w91,w101],[12,10,11,104,25,8,6,40,15,20,21,4,150,1,5,221,378,416,341,251,418,0]),([w40,w51,w60,w74,w78,w91],[11,1,5,9,14,16,47,8,6,2,24,21,4,12,42,289,345,377,402,378,398,224,0]),([w8,w40,w51,w60,w78,w83,w91],[8,17,6,10,25,11,5,9,1,15,20,16,7,229,377,345,224,378,374,251,0]),([w13,w30,w40,w51,w60,w66,w83,w91],[2,3,62,9,8,20,4,6,15,7,1,26,5,77,64,28,22,449,318,339,0]),([w33,w40,w51,w60,w66,w83,w99],[17,2,3,38,18,10,4,48,6,41,24,9,13,7,49,27,250,392,252,478,333,436,435,0]),([w24,w40,w60,w66,w83,w99],[9,21,8,2,35,24,23,4,10,41,18,27,13,7,252,479,480,218,481,333,0]),([w18,w40,w51,w66,w83,w99],[7,10,12,14,4,133,1,69,18,9,2,41,13,5,16,34,218,383,257,487,333,396,0]),([w29,w40,w51,w60,w66,w83,w91],[10,12,5,90,11,4,17,19,2,45,15,13,8,9,20,21,218,412,499,318,333,414,0]),([w34,w40,w51,w60,w66,w83,w91],[10,12,6,7,90,86,11,17,20,99,15,21,2,4,23,218,417,416,346,342,333,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x2_ok : K true stop_T stop_t 6 stop_D6 stop_G7x2 = true := rfl
noncomputable def stop_G7x3 : List StP := [([w40,w57,w60,w66,w83,w91,w99],[9,21,20,27,14,8,47,7,15,24,81,13,252,247,218,304,305,229,250,294,0]),([w40,w51,w57,w60,w66,w83,w91,w99],[1,2,14,12,7,10,9,21,80,82,66,61,252,218,333,328,294,0]),([w40,w51,w60,w66,w83,w91,w96],[9,21,20,27,4,15,47,24,17,84,35,14,12,48,13,6,252,333,356,355,339,346,342]),([w26,w40,w60,w66,w83,w91,w99],[9,21,20,27,4,35,47,8,15,3,7,252,218,303,297,359,0]),([w40,w51,w60,w78,w83,w91,w99],[9,21,20,27,15,16,47,24,13,25,12,4,252,221,230,382,385,229,250,357,374,391,0]),([w40,w51,w60,w66,w83,w86,w91,w99],[17,2,15,7,3,10,21,105,1,9,52,25,4,28,22,66,61,6,252,333,432,340,434,342,0]),([w40,w51,w55,w60,w66,w83,w91],[4,1,2,14,6,15,84,9,20,12,47,27,24,13,49,32,250,318,401,447,339,346,342,0]),([w30,w40,w51,w60,w66,w83,w99],[1,2,3,62,15,4,20,6,7,47,9,27,24,40,13,26,5,49,318,250,451,449,229,217,436,328,435,0]),([w40,w51,w60,w66,w83,w91,w94],[7,10,99,58,35,14,27,174,12,4,8,53,297,333,328,380,381,383,0]),([w33,w40,w51,w60,w66,w83,w91],[9,21,20,27,13,38,6,8,47,4,24,7,49,64,252,392,478,339,346,342,250,333,0]),([w40,w51,w59,w66,w83,w91,w99],[4,2,14,1,15,47,12,35,7,9,10,48,13,18,11,5,333,328,396,253,485,320,335,383,338,0]),([w18,w40,w51,w66,w83,w91],[7,10,12,35,1,9,34,133,69,20,21,218,340,383,257,333,326,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x3_ok : K true stop_T stop_t 6 stop_D6 stop_G7x3 = true := rfl
noncomputable def stop_G7x4 : List StP := [([w2,w40,w51,w60,w66,w83,w91],[9,21,20,15,26,48,7,47,27,24,10,14,35,12,13,6,252,333,351,337,339,346,342]),([w2,w40,w51,w57,w60,w66,w83,w91],[9,2,14,84,8,1,10,3,5,7,6,26,29,28,22,79,46,252,333,0]),([w24,w40,w51,w60,w78,w83],[9,21,8,23,13,2,5,10,6,25,12,18,19,4,252,221,224,228,397,357,395,0]),([w4,w40,w51,w60,w78,w83,w91],[8,17,21,16,9,12,5,20,11,24,6,25,26,18,104,230,252,345,347,222,379,374,0]),([w33,w40,w51,w60,w66,w83,w91,w99],[17,2,3,38,15,4,10,1,9,28,22,6,333,252,0]),([w18,w40,w51,w66,w83,w91,w99],[7,10,12,14,1,35,15,2,47,4,17,13,34,218,333,383,257,487,328,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x4_ok : K true stop_T stop_t 6 stop_D6 stop_G7x4 = true := rfl
noncomputable def stop_G7x5 : List StP := [([w51,w57,w60,w78,w83,w91],[9,2,3,6,84,13,25,8,19,16,12,14,21,221,252,220,224,227,228,0]),([w40,w51,w56,w57,w66,w83,w91],[2,14,5,1,12,45,8,7,20,9,24,19,13,21,4,84,55,273,275,294,298,312,274,338,242,0]),([w15,w40,w51,w66,w83,w91],[7,10,12,9,209,1,8,119,20,21,218,277,340,274]),([w15,w40,w51,w57,w66,w83,w91],[10,12,6,7,14,19,1,2,8,9,84,20,21,13,218,274,277,299,294,246,0]),([w40,w51,w60,w65,w78,w83,w91],[14,5,25,2,58,20,21,1,6,52,8,17,4,106,11,9,40,221,378,375,341,251,0]),([w13,w40,w51,w60,w78,w83,w91],[10,19,6,3,9,58,25,52,12,20,11,1,8,4,34,21,224,379,277,228,252,374,0]),([w40,w50,w51,w60,w78,w83,w91],[17,14,6,12,19,11,15,16,9,2,24,25,4,10,21,230,224,345,252,363,379,374,0]),([w21,w40,w51,w60,w78,w83,w91],[12,13,9,16,6,11,15,19,25,10,8,2,7,187,24,21,230,228,219,0]),([w16,w40,w51,w60,w78,w83,w91],[12,47,60,25,8,27,16,17,6,49,21,230,221,374,251,345,0]),([0x5454545454545454,w40,w51,w60,w66,w83,w91],[38,10,5,21,8,4,114,17,52,2,45,104,48,9,19,13,20,218,453,346,342,318,333,375]),([w40,w47,w51,w60,w66,w83,w91],[58,17,2,14,5,7,12,45,20,52,19,21,84,294,277,339,455,217,456,342,318,333,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x5_ok : K true stop_T stop_t 6 stop_D6 stop_G7x5 = true := rfl
noncomputable def stop_G7x6 : List StP := [([w40,w57,w60,w66,w83,w99],[17,3,109,41,2,18,19,10,7,13,14,12,28,250,247,218,304,305,252,0]),([w40,w51,w57,w60,w66,w83,w99],[10,12,5,14,7,45,1,2,8,218,297,250,247,252,328,0]),([w1,w40,w57,w60,w66,w83,w91],[10,13,19,45,7,47,3,15,9,27,8,14,81,11,29,20,21,297,285,218,286,247,318,272,0]),([w24,w40,w51,w57,w60,w66,w83],[9,21,10,5,2,45,14,8,7,1,29,252,218,297,334,247,335,0]),([w40,w51,w60,w66,w83,w96],[82,10,13,19,8,4,2,12,17,16,38,297,218,250,356]),([w40,0xbbbbbbbb00000000,w51,w60,w66,w83],[7,10,13,19,35,45,14,11,27,8,18,87,24,297,284,358,318]),([w26,w40,w60,w66,w83,w99],[10,13,118,19,38,109,7,2,3,11,4,73,297,218,303,250,252,0]),([w40,w51,w60,w78,w83,w99],[1,14,18,5,16,2,41,10,9,12,6,13,19,25,4,250,221,382,228,224,252,357,0]),([w1,w40,w51,w60,w78,w83,w91],[13,10,19,9,3,6,15,25,12,16,11,4,47,143,27,24,20,21,224,286,228,357,251,379,374,0]),([w40,w51,w60,w66,w83,w86,w99],[10,13,19,7,27,45,18,41,48,5,3,128,114,12,11,24,297,250,437,328,436,333,252,0]),([w24,w40,w51,w60,w66,w83,w86],[9,8,10,19,48,27,45,3,7,11,5,24,18,128,25,29,252,297,440,335,439]),([w3,w40,w51,w60,w66,w83,w91],[12,7,10,8,1,35,14,47,5,2,60,9,13,218,333,454,216,342,346,0]),([w40,w51,w60,w66,w83,w94],[7,10,167,19,58,41,45,4,14,12,8,107,2,16,297,339,380,381,328,333,0]),([w40,w51,w60,0xf3f3f3f300000000,w66,w83],[9,21,8,35,27,7,10,12,13,23,45,18,19,252,335,458,217]),([w40,w51,w60,w67,w83,w91],[1,42,7,35,45,19,23,9,2,117,24,108,20,21,465,466,463,464,462,345,0]),([w40,w51,w59,w66,w83,w99],[4,2,14,7,48,12,18,10,60,17,41,13,16,11,31,396,328,486,253,333,335,383,0]),([w40,w42,w51,w60,w66,w83,w91],[10,12,5,7,14,45,15,1,2,8,40,19,47,21,13,20,218,348,286,352,333,342,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x6_ok : K true stop_T stop_t 6 stop_D6 stop_G7x6 = true := rfl
noncomputable def stop_G7x7 : List StP := [([w7,w40,w51,w60,w66,w83,w91],[13,10,19,45,7,23,9,109,114,27,128,52,48,20,3,297,342,290,345,281,337,339,333,318]),([0x3333222233332222,w40,w51,w60,w66,w83,w91],[9,6,12,10,48,7,11,114,24,58,27,15,45,19,38,20,8,128,21,434,297,219,345,337,339,333,318]),([w40,w51,w60,w66,w83,w91,0xffffffffffffaaaa],[9,8,20,27,26,48,6,11,7,62,24,35,58,4,5,252,342,333,441,217,337,339,0]),([0x00000000ffffaaaa,w40,w51,w60,w66,w83,w91],[9,8,20,21,13,27,7,35,62,23,24,10,6,252,333,442,217,339,337,0]),([w40,w51,w60,w66,w83,w84,w91],[20,17,7,11,35,27,19,58,48,86,4,57,60,297,252,342,497,337,339]),([w35,w40,w51,w60,w66,w83,w91],[9,6,8,48,20,27,4,3,62,11,58,7,19,49,15,45,229,327,504,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x7_ok : K true stop_T stop_t 6 stop_D6 stop_G7x7 = true := rfl
noncomputable def stop_G7x8 : List StP := [([w40,w51,w60,w66,w83,w88,w91],[10,13,19,7,45,8,128,27,9,114,52,5,23,11,20,14,297,342,343,337,339,296,318,333]),([w40,w51,w57,w60,w66,w83,w88,w91],[1,2,6,38,10,5,7,8,33,3,23,28,22,51,14,32,297,338,279,294,218,0]),([w7,w40,w51,w57,w60,w66,w83,w91],[13,2,5,9,7,8,6,14,10,3,105,28,51,229,293,227,338,0]),([w45,w51,w60,w66,w83,w91],[13,10,19,23,7,9,35,45,14,52,27,24,20,21,293,344,217,461,295,229,0]),([w40,w45,w51,w60,w66,w83,w91],[8,17,6,2,14,9,12,20,52,5,27,23,24,21,229,344,217,461,295,345,333,318,0]),([w40,w51,w60,w66,w83,w91,w92],[4,23,2,14,13,9,126,175,7,35,10,27,24,333,390,217,468,301,469,435,0]),([w24,w40,w51,w60,w66,w83,w84],[9,8,10,7,48,27,35,23,4,60,21,57,13,252,297,497,489,335]),([w40,w51,w54,w60,w66,w83,w91],[9,126,20,27,24,4,15,35,19,48,7,86,252,435,494,506,339,337,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x8_ok : K true stop_T stop_t 6 stop_D6 stop_G7x8 = true := rfl
noncomputable def stop_G7x9 : List StP := [([w40,w51,w60,w66,w83,w85,w91],[114,20,23,13,19,45,8,49,27,9,7,58,48,15,3,327,342,430,0]),([w40,w51,w60,w66,w83,w92],[7,10,13,35,23,9,19,45,14,159,27,24,20,435,390,217,468,469,301,333,0]),([w40,w51,w60,w66,w89,w91,w102],[2,4,11,35,19,62,58,213,13,15,20,39,21,90,24,1,46,6,489,229,353,318,500])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x9_ok : K true stop_T stop_t 6 stop_D6 stop_G7x9 = true := rfl
noncomputable def stop_G7x10 : List StP := [([w40,w51,w60,w66,w83,w89,w91,w97],[11,2,13,24,20,8,26,6,99,90,105,16,4,15,27,22,1,3,229,252,333,0]),([w40,w51,w60,w66,w83,w91,w103],[17,2,15,4,19,35,20,23,7,9,27,86,11,3,229,297,460,337,339]),([w40,w51,w60,w66,w83,0xffff333300000000],[9,21,8,20,35,7,23,27,13,5,6,18,24,252,471,438,217]),([w40,w51,w60,w66,w83,w99,w103],[4,1,2,7,10,38,19,35,18,41,27,17,86,12,23,36,3,297,333,460,489,328,250,218,0]),([w10,w40,w51,w60,w66,w83,w99],[13,7,10,35,19,57,48,27,18,4,86,17,14,24,12,41,23,297,491,250,328,436,333,0]),([w10,w40,w51,w60,w66,w83,w91],[17,7,10,15,35,19,23,9,27,60,48,86,20,12,175,229,297,494,345,339,337]),([w25,w40,w51,w60,w66,w83,w91],[26,9,20,12,48,19,11,7,21,58,27,35,8,38,23,36,86,327,505,297,489,216,337,345,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x10_ok : K true stop_T stop_t 6 stop_D6 stop_G7x10 = true := rfl
noncomputable def stop_G7x11 : List StP := [([w40,w57,w60,w66,w83,w87,w91],[6,9,2,23,43,5,20,52,48,47,27,45,81,3,229,297,295,234,0]),([w40,w51,w60,w78,w83,w87,w91],[13,19,10,25,6,9,23,52,27,20,16,4,38,47,87,11,3,224,229,387,0]),([w6,w40,w51,w60,w66,w83,w91,w97],[13,2,9,26,6,20,23,3,14,52,1,11,12,81,16,95,4,68,28,32,5,252,333,429,0]),([w30,w40,w51,w60,w66,w83,w87,w91],[1,2,20,4,6,23,12,9,62,52,7,40,26,87,11,28,3,229,297,0]),([w6,w30,w40,w51,w60,w66,w83,w91],[13,2,4,6,23,40,20,3,52,11,12,26,5,43,74,14,64,68,28,32,318,342,216,366,346,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x11_ok : K true stop_T stop_t 6 stop_D6 stop_G7x11 = true := rfl
noncomputable def stop_G7x12 : List StP := [([w40,w51,w60,w78,w83,w89,w91],[5,11,2,8,25,6,90,15,16,4,1,20,221,229,341,374,216,377,251,0]),([w30,w40,w51,w60,w66,w83,w89,w91],[11,2,13,20,24,15,4,6,99,49,26,39,90,27,22,1,3,229,318,346,0]),([w10,w40,w51,w60,w66,w83,w91,w99],[4,13,2,9,52,26,3,10,15,7,16,18,23,28,19,333,435,357,338,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x12_ok : K true stop_T stop_t 6 stop_D6 stop_G7x12 = true := rfl
noncomputable def stop_G7x13 : List StP := [([w40,w51,w60,w66,w83,w87,w91,w97],[1,2,9,20,26,12,23,6,38,52,105,81,16,95,4,87,11,28,36,3,136,5,333,252]),([w9,w40,w51,w60,w66,w83,w99],[9,10,7,19,15,27,35,14,41,24,86,4,21,12,252,297,493,436,328,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x13_ok : K true stop_T stop_t 6 stop_D6 stop_G7x13 = true := rfl
noncomputable def stop_G7x14 : List StP := [([w6,w40,w57,w60,w66,w83,w91],[2,14,5,21,45,43,23,8,20,13,47,17,109,19,11,29,81,48,9,218,281,293,233,280,0]),([w40,w51,w57,w60,w66,w83,w91,w102],[1,2,7,8,62,19,10,9,4,21,80,28,79,46,3,6,229,327,216,353,340,333,0]),([w6,w40,w51,w60,w78,w83,w91],[1,5,16,23,14,2,6,25,24,9,20,52,19,12,4,27,21,228,377,281,252,379,374,345,0]),([w40,w51,w60,w78,w83,w91,w102],[8,17,2,19,16,11,62,9,20,1,25,27,4,15,86,60,229,252,377,431,222,374,379,230,345,0]),([w40,w51,w60,w66,w83,w97,w102],[8,17,2,26,32,6,20,11,19,27,80,35,62,9,58,48,4,86,60,45,229,252,333,444,443,0]),([w30,w40,w51,w60,w66,w83,w102],[15,7,40,20,27,49,11,19,9,58,48,26,86,60,46,62,5,3,327,229,452,0]),([w40,w51,w60,w66,w83,w99,w102],[7,10,13,49,27,19,15,17,110,21,86,16,41,11,3,297,333,492,489,250,328,0]),([w24,w40,w51,w60,w66,w83,w102],[9,10,7,48,21,27,11,35,19,23,4,15,79,8,13,252,297,498,489,335])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x14_ok : K true stop_T stop_t 6 stop_D6 stop_G7x14 = true := rfl
noncomputable def stop_D7 : BTree StP := (BN (BN (BN (BN (BN (BN (BL stop_G7x0) (BL stop_G7x1)) (BN (BL stop_G7x2) (BL stop_G7x3))) (BN (BL stop_G7x4) (BN (BL stop_G7x5) (BL stop_G7x6)))) (BL [])) (BN (BL stop_G7x7) (BN (BL stop_G7x8) (BL stop_G7x9)))) (BN (BN (BL stop_G7x10) (BL stop_G7x11)) (BN (BL stop_G7x12) (BN (BL stop_G7x13) (BL stop_G7x14)))))
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_G7x0_ok) (LL stop_B stop_W stop_I6 stop_G7x1_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x2_ok) (LL stop_B stop_W stop_I6 stop_G7x3_ok))) (LN (LL stop_B stop_W stop_I6 stop_G7x4_ok) (LN (LL stop_B stop_W stop_I6 stop_G7x5_ok) (LL stop_B stop_W stop_I6 stop_G7x6_ok)))) levelEmpty) (LN (LL stop_B stop_W stop_I6 stop_G7x7_ok) (LN (LL stop_B stop_W stop_I6 stop_G7x8_ok) (LL stop_B stop_W stop_I6 stop_G7x9_ok)))) (LN (LN (LL stop_B stop_W stop_I6 stop_G7x10_ok) (LL stop_B stop_W stop_I6 stop_G7x11_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x12_ok) (LN (LL stop_B stop_W stop_I6 stop_G7x13_ok) (LL stop_B stop_W stop_I6 stop_G7x14_ok)))))
noncomputable def stop_G8x0 : List StP := [([w40,w51,w60,w66,w83,w91,w97],[9,21,8,20,23,27,35,6,13,84,12,24,95,4,15,5,252,429,443,444,217,339,0]),([w30,w40,w51,w60,w66,w83,w91],[15,40,20,62,24,4,23,27,6,7,9,13,26,49,318,216,366,449,448,217,339,0]),([w40,w51,w60,w66,w83,w91,w99],[4,1,2,14,35,47,21,9,20,15,7,13,12,18,28,357,218,297,250,328,318,333,337,0]),([w24,w40,w51,w60,w66,w83,w91],[9,21,35,7,58,23,20,13,27,12,15,143,252,395,218,297,335,357,0]),([w40,w51,w60,w66,w83,w91,w101],[7,10,12,11,35,40,45,86,15,8,9,150,1,20,21,5,218,340,415,416,318,333,418,0]),([0x0f0f0f0f00000000,w40,w51,w60,w66,w83,w91],[20,21,105,47,7,9,5,16,31,252,218,340,503])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x0_ok : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
noncomputable def stop_G8x1 : List StP := [([w24,w40,w51,w60,w66,w83],[4,1,2,3,9,45,58,19,7,23,35,10,13,21,8,12,18,28,395,218,252,297,335,357,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x1_ok : K true stop_T stop_t 7 stop_D7 stop_G8x1 = true := rfl
noncomputable def stop_G8x2 : List StP := [([w40,w51,w57,w60,w66,w83,w91],[1,2,14,5,109,45,12,9,20,13,19,7,21,84,28,227,216,218,294,297,252,337,0]),([w26,w40,w51,w60,w66,w83,w91],[10,13,105,19,38,8,4,20,7,16,9,21,297,218,216,354,318,0]),([w40,w51,w60,w63,w66,w83,w91],[12,8,6,10,35,15,20,21,49,74,17,4,1,362,218,361,340]),([w40,w51,w60,w78,w83,w91],[11,1,14,5,9,16,2,20,8,6,12,15,24,19,23,27,13,21,25,4,216,374,345,377,252,331,0]),([w40,w51,w60,w66,w83,w86,w91],[11,1,2,5,9,45,8,114,186,20,15,7,12,24,21,28,433,346,216,340,432,297,252,342,434,0]),([w40,w51,w60,w65,w66,w83,w91],[4,2,14,5,58,35,21,1,52,45,8,17,106,11,9,40,20,218,376,340,375,318,0]),([w13,w40,w51,w60,w66,w83,w91],[7,10,19,12,58,35,52,45,9,11,1,8,34,20,21,297,339,457,277,318,337,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x2_ok : K true stop_T stop_t 7 stop_D7 stop_G8x2 = true := rfl
noncomputable def stop_G8x3 : List StP := [([w40,0xcccccccc00000000,w51,w60,w66,w83,w91],[20,84,40,126,49,24,27,11,8,16,5,6,15,18,252,297,350,339,337,395]),([w40,w51,w60,w66,w83,w99],[4,1,2,14,12,7,41,45,19,9,18,10,13,16,11,28,357,218,297,250,328,395,0]),([w1,w40,w51,w60,w66,w83,w91],[7,10,13,19,12,35,15,45,9,11,143,20,21,297,218,473,286,357,318,333,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x3_ok : K true stop_T stop_t 7 stop_D7 stop_G8x3 = true := rfl
noncomputable def stop_G8x4 : List StP := [([w40,w51,w60,w66,w83,w87,w91],[7,10,13,19,35,45,23,38,9,52,126,87,11,28,20,297,387,218,459,296,318,0]),([w6,w40,w51,w60,w66,w83,w91],[1,7,10,19,35,45,23,14,9,52,24,27,12,20,21,217,346,467,281,340,472,216,318,0]),([w40,w51,w60,w66,w83,w89,w91],[4,2,5,11,8,90,35,13,45,24,15,20,23,99,3,202,218,346,411,414,337,318,0]),([w40,w51,w60,w66,w83,w91,w102],[4,11,1,2,9,35,15,60,62,20,7,21,8,28,13,431,346,340,353,430,297,318,333,327,0]),([w9,w40,w51,w60,w66,w83,w91],[9,15,35,7,14,48,60,2,23,10,24,21,12,252,510,346,340,511,217,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x4_ok : K true stop_T stop_t 7 stop_D7 stop_G8x4 = true := rfl
noncomputable def stop_D8 : BTree StP := (BN (BN (BN (BN (BL stop_G8x0) (BN (BL stop_G8x1) (BN (BL stop_G8x2) (BL stop_G8x3)))) (BL [])) (BL [])) (BL stop_G8x4))
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LN (LN (LN (LL stop_B stop_W stop_I7 stop_G8x0_ok) (LN (LL stop_B stop_W stop_I7 stop_G8x1_ok) (LN (LL stop_B stop_W stop_I7 stop_G8x2_ok) (LL stop_B stop_W stop_I7 stop_G8x3_ok)))) levelEmpty) levelEmpty) (LL stop_B stop_W stop_I7 stop_G8x4_ok))
noncomputable def stop_G9x0 : List StP := [([w40,w51,w60,w66,w83,w91],[4,11,1,2,14,5,9,7,35,12,15,45,20,24,19,8,23,27,13,21,331,216,337,346,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G9x0_ok : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
noncomputable def stop_D9 : BTree StP := (BL stop_G9x0)
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LL stop_B stop_W stop_I8 stop_G9x0_ok)
theorem stop_L : LowN true stop_R stop_T 10 := lowSearchT stop_B stop_I9 24 rfl

def target (x : Fin 6 → Bool) : Bool :=
  (17215819782549127377 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)

def inputWords : List Sig := rootsW [0,1,2,3,4,5]
def raw : Sig := W 0xeeeae0e0fffbc0d1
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
    let r1 : Row := ⟨8, by decide⟩
    let r2 : Row := ⟨24, by decide⟩
    let r3 : Row := ⟨56, by decide⟩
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

def witness : Circuit := ⟨[⟨.not, [5]⟩,⟨.or, [0,6]⟩,⟨.or, [7,1]⟩,⟨.or, [0,3]⟩,⟨.and, [9,4]⟩,⟨.or, [1,9]⟩,⟨.not, [11]⟩,⟨.or, [10,12]⟩,⟨.or, [1,5]⟩,⟨.and, [2,14]⟩,⟨.or, [13,15]⟩,⟨.and, [16,8]⟩], 17⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 12 := by
  refine ⟨witness, by simp [PEqualNP.MetaComplexity.FanInTwo, witness], by decide, ?_⟩
  decide +kernel

end LB
end PEqualNP.Outside.V_meta_128697__k12

theorem PEqualNP.Outside.V_meta_128697__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215819782549127377 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215819782549127377 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128697__k12.LB.upper, PEqualNP.Outside.V_meta_128697__k12.LB.lower⟩
