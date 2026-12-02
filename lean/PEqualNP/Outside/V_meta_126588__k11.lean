import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_126588__k11_aux

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

-- Backward extraction: NatReach d roots p bank + Avail d bank T -> RunD d (T &&& d) s ws!
theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

-- Essential variable lemma + lower_slice + lower_base + lower_iso!
theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

-- moveBits & lower_iso!
def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

-- lower_slice!
def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)

def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))

theorem countP_ge_sublist (p : Nat → Bool) {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hall : ∀ a ∈ xs, p a = true) :
    xs.length ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    have ham : a ∈ ys := hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ham
    rw [hperm.countP_eq, List.countP_cons, hall a List.mem_cons_self]
    have ih' := ih hnd' (fun x hx => by
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true, List.length_cons]
    omega

theorem lower_slice {d dSub T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask256 = d) (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB dSub rootsSub) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (T &&& d) (roots.map (· &&& d)) e.1 e.2) = true)
    (hprior : Lower dSub rootsSub TSub L) :
    Lower d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T &&& d) := by
    intro h
    have e : (T &&& d) &&& dSub = TSub &&& dSub := by
      rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub]) hav
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : Avail dSub next TSub := avail_of_eq (by
    rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst, isConstB dSub a = true := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt := countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega

-- poolCut (compact 52-bit hint!) + covers + eval6 + bar!
def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)

theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega

-- covers, eval6, hw256, hk, bsr, bar, bar_all!
def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

-- Fast bitmask-decorated covers (150x faster than per-pair testBit!)
def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, andD, Nat.testBit_and, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, orD, Nat.testBit_and, Nat.testBit_or, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n := by
  induction ws generalizing n with
  | nil => simp [sumBelow]
  | cons w ws ih => rw [sumBelow, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]; omega

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

theorem scoreCheck_no {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    scoreCheck dm y s ws code = false := by
  unfold scoreCheck
  by_cases hok : dm.testBit (code &&& 255) = true ∧ dm.testBit ((code >>> 8) &&& 255) = true ∧
      dm.testBit ((code >>> 16) &&& 255) = true ∧ dm.testBit ((code >>> 24) &&& 255) = true ∧
      dm.testBit ((code >>> 32) &&& 255) = true ∧ dm.testBit ((code >>> 40) &&& 255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha, hb, hc, hd, he, hf, hl⟩ := hok
    simp only [ha, hb, hc, hd, he, hf, hl, beq_self_eq_true, Bool.true_and]
    by_contra hbad
    have hsum := (sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false := by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [scoreCheck_no h x]; simp

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

def fld (T w i : Nat) : Nat :=
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let x := (((w &&& 4294967295) ^^^ seed) * 2654435761 +
            (((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822519 +
            (((w >>> 64) &&& 4294967295) ^^^ seed) * 3266489917 +
            (((w >>> 96) &&& 4294967295) ^^^ seed) * 668265263 +
            (((w >>> 128) &&& 4294967295) ^^^ seed) * 374761393 +
            (((w >>> 160) &&& 4294967295) ^^^ seed) * 1274126177 +
            (((w >>> 192) &&& 4294967295) ^^^ seed) * 2869860233 +
            (((w >>> 224) &&& 4294967295) ^^^ seed) * 1640531527) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  ((y ^^^ (y >>> 13)) * 3266489917) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))

theorem bar_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i) := by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb := hc s hs i hi
    cases s with
    | zero => simp [bar, zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversP pairs s zs && !(scr dm (T &&& dm) s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, scr_no pool hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr dm (T &&& dm) s pool zs') &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def pickMin (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [], best, _ => best
  | ms :: rest, best, bestH =>
    let img := orig.map (applyMoves ms)
    let h := hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH

theorem pickMin_runD {dm Y u} (seed : Nat) (orig : List Nat) (h0 : RunD dm Y u orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunD dm Y u best →
      RunD dm Y u (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb

-- Bridge: HasCircuitSize 8 fG s -> Lower mask256 xs256 (enc256 fG) lb -> lb <= s!
def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    -- Use gvN_step directly on roots=roots:
    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def xs256 : List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

def pt8 (r : Nat) : Fin 8 → Bool := fun i => r.testBit i.val

theorem xs256_bits : ∀ r : Fin 256, xs256.map (·.testBit r.val) = List.ofFn (pt8 r.val) := by
  decide +kernel

theorem lower_to_circuit (f : (Fin 8 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = f (pt8 r.val))
    (hlow : Lower mask256 xs256 T lb) :
    ∀ t : ℕ, HasCircuitSize 8 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs256, Avail mask256 xs256 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs256 hfan 0 xs256 xs256 rfl hsup0
  have hout : (execN C.gates xs256).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs256 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs256_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs256).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs256).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs256)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt8 r))).getD C.output false = f (pt8 r) := hev (pt8 r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs256).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs256).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def dom_11 : Nat := 0xf0f
def goal_11 : Nat := 0xaa99aa99aa99aa99aa99aa99aa99aa99aa99aa99aa99aa99aa99aa99aa99aa99
def roots_11 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]

def dom_41 : Nat := 0x30300000303
def goal_41 : Nat := 0xaa55aa5500000000aa55aa5500000000aa55aa5500000000aa55aa55
def roots_41 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_35 : Nat := 0xf0000000f
def goal_35 : Nat := 0xcccccccc99999999cccccccc99999999cccccccc99999999cccccccc99999999
def roots_35 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 5 0]

def dom_42 : Nat := 0x50500000505
def goal_42 : Nat := 0xcc00cc0033003300cc00cc0033003300cc00cc0033003300cc00cc00330033
def roots_42 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0xd9d99999d9d99999d9d99999d9d99999d9d99999d9d99999d9d99999d9d99999
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0xcc00ccaa99aa9900cc00ccaa99aa9900cc00ccaa99aa9900cc00ccaa99aa99
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xf0ff00ff00000000f0ff00ff00000000f0ff00ff00000000f0ff00ff
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0xfa55aa55fa55aa55fa55aa55fa55aa55fa55aa55fa55aa55fa55aa55fa55aa55
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0xccccccccf3f33333ccccccccf3f33333ccccccccf3f33333ccccccccf3f33333
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xfad9aa99fad9aa99fad9aa99fad9aa99fad9aa99fad9aa99fad9aa99fad9aa99
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xccccccccd9d99999ccccccccd9d99999ccccccccd9d99999ccccccccd9d99999
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xfa55aa5500000000fa55aa5500000000fa55aa5500000000fa55aa55
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xcc00ccf0f3003300cc00ccf0f3003300cc00ccf0f3003300cc00ccf0f30033
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xcc00ccfad9aa9900cc00ccfad9aa9900cc00ccfad9aa9900cc00ccfad9aa99
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_11
def pairsG : List (Nat × Nat) := [(1, 0), (2, 0), (8, 0), (1, 3), (1, 9), (2, 3), (8, 9), (10, 11)]
def r1sG : List Nat := [1, 2, 8, 1, 1, 2, 8, 10]
def r2sG : List Nat := [0, 0, 0, 3, 9, 3, 9, 11]
def mpG : Nat := 0xff
def pool6G : List Nat := [11038233722880]
def xsM : List Nat := roots_11.map (· &&& dom_11)
def goalM : Nat := goal_11 &&& dom_11
def NN : Nat → Nat
  | 2 => 3
  | 3 => 5
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xddf3777b5611f0c04c668af8
  | 3, 0 => 0x4c668af821e7ded9183c7911125798bf00f1fb7f
  | 4, 0 => 0x183c7911
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0cf00303003505f0ca0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x3228882
  | 3, 0, 0 => 0x82b91dc0cd07443
  | 4, 0, 0 => 0x1703
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 10
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 12 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa2c45d19e6e619
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa8d0570707f8f8
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 8 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 8 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 7 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 7 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 7 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 7 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_11 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_11 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_11 == dom_11) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_11 goalM u ys) : RunD dom_11 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_11 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_11 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_11 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_11 roots_11 goal_11 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_11 goal_11 := by
    have h0 : isConstB dom_11 goal_11 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_11

theorem low_11 : Lower dom_11 roots_11 goal_11 5 := S_11.noCircuit

namespace S_41
def pairsG : List (Nat × Nat) := [(1, 0), (8, 0), (32, 0), (1, 9), (8, 9), (41, 9)]
def r1sG : List Nat := [1, 8, 32, 1, 8, 41]
def r2sG : List Nat := [0, 0, 0, 9, 9, 9]
def mpG : Nat := 0x3f
def pool6G : List Nat := [45256758263808]
def xsM : List Nat := roots_41.map (· &&& dom_41)
def goalM : Nat := goal_41 &&& dom_41
def NN : Nat → Nat
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x9ed4246980d00bcb4435cab705c6ada2
  | 4, 0 => 0x80d00bcb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0e020000020200c0000000f0300000202c0c000000030000000300
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x129910cc66883
  | 4, 0, 0 => 0x443
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 42 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x6e936d932
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff81f8038
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_41 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_41 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_41 == dom_41) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_41 goalM u ys) : RunD dom_41 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_41 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_41 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_41 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_41 roots_41 goal_41 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_41 goal_41 := by
    have h0 : isConstB dom_41 goal_41 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_41

theorem low_41 : Lower dom_41 roots_41 goal_41 5 := S_41.noCircuit

def isoMv_35 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_35 : Lower dom_35 roots_35 goal_35 5 :=
  lower_iso isoMv_35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11

def isoMv_42 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_42 : Lower dom_42 roots_42 goal_42 5 :=
  lower_iso isoMv_42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41

namespace S_23
def pairsG : List (Nat × Nat) := [(1, 0), (2, 0), (1, 3), (2, 3), (5, 4), (6, 4), (5, 7), (6, 7), (6, 22), (17, 16), (18, 16), (17, 19), (18, 19), (18, 22), (21, 20), (21, 23)]
def r1sG : List Nat := [1, 2, 1, 2, 5, 6, 5, 6, 6, 17, 18, 17, 18, 18, 21, 21]
def r2sG : List Nat := [0, 0, 3, 3, 4, 4, 7, 7, 22, 16, 16, 19, 19, 22, 20, 23]
def mpG : Nat := 0xffff
def pool6G : List Nat := [23180290818048]
def xsM : List Nat := roots_23.map (· &&& dom_23)
def goalM : Nat := goal_23 &&& dom_23
def NN : Nat → Nat
  | 2 => 1
  | 3 => 7
  | 4 => 8
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x94e0a36
  | 3, 0 => 0xcaa531cac864f4195053c3714ac70c143e9597811ec32cd80fa8e5b6
  | 4, 0 => 0xb98739f5a7c90e0587f6a35c5f451fac5053c371435130c2279066a0066c47c7
  | 5, 0 => 0xb98739f5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc00000330033f00000550055fa00aaaa00aaea00aacc00cc
  | 0, 1 => 0xffff00aaf000f0ff0000c000c0fa00000f00ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102
  | 3, 0, 0 => 0x9023028350230723526350433023
  | 4, 0, 0 => 0xbc024bc264bc044c502405023c02e4dc024b0a24
  | 5, 0, 0 => 0xbc024
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 24 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xca55c00035aaca55ca55ca5535aa
  | 0, 1 => 0x1fffe55c1f0fe0001a0ca003fff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa1004633e1006733f9cc98ccb9ccb9cc
  | 0, 1 => 0xffffcce1f0ff00a1c0f9001eff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 15 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 15 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 15 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 15 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_23 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_23 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_23 == dom_23) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_23 goalM u ys) : RunD dom_23 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_23 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 7 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_23 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_23 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_23 roots_23 goal_23 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_23 goal_23 := by
    have h0 : isConstB dom_23 goal_23 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_23

theorem low_23 : Lower dom_23 roots_23 goal_23 6 := S_23.noCircuit

namespace S_43
def pairsG : List (Nat × Nat) := [(1, 0), (2, 0), (8, 0), (32, 0), (1, 3), (1, 9), (2, 3), (2, 34), (8, 9), (41, 9), (10, 11), (43, 11), (32, 34), (33, 35), (42, 34), (43, 35)]
def r1sG : List Nat := [1, 2, 8, 32, 1, 1, 2, 2, 8, 41, 10, 43, 32, 33, 42, 43]
def r2sG : List Nat := [0, 0, 0, 0, 3, 9, 3, 34, 9, 9, 11, 11, 34, 35, 34, 35]
def mpG : Nat := 0xffff
def pool6G : List Nat := [47464405008384]
def xsM : List Nat := roots_43.map (· &&& dom_43)
def goalM : Nat := goal_43 &&& dom_43
def NN : Nat → Nat
  | 4 => 6
  | 5 => 26
  | 6 => 8
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x915c49ab562107ee3f5e83563dbc0eff0e43c6de0a3f6c70
  | 5, 0 => 0xd27c8c12bbba077aba27dbcb9ebbf3e89d197f918f34d17e768154b074ef2901734cb4aa7085045066450a915c91b4045c4df4814d6b47e1491bf0ac44fa7a6e4144b90631ff5ffe2ff3c6f427492fbf1ce4c9a41ce1b8780df563af0d32c9f90c25a2200178e1c1
  | 6, 0 => 0xb9e75b0c88bebc244f517d914d45e4873869959f36835fef1b17780c126ce0d7
  | 7, 0 => 0x3869959f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x30300000303f0f00000a0af0000000f0000300000003f0f00000000c0c00000c0c00f0000000f00000000505
  | 0, 1 => 0xe0e00000e0ef0e00000f0ef0f00000f00f0f00000f0af0c00000f0c50500000505a0a00000a0a00000000f0f
  | 0, 2 => 0xf0f00000c0cf0a00000f0a0000000000f10100000101f0f00000e0e00000000303
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x194e042a8e8449c28430ce1430ca44188204
  | 5, 0, 0 => 0x1aca9228ca24cd4651264a378921589865128ca24c140549d083595e9500d65520d651294c31242a371449568ca93ab0651254032880861aca95
  | 5, 0, 1 => 0x32a8e801a4e14009214201654a10061aca8c30ca251d0a93ad0a24a14c3a144a3289205
  | 6, 0, 0 => 0xa8ca24ab4651254657892a01944a400ca24a0062485003595283594495
  | 7, 0, 0 => 0x194494
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 29
  | 7 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 44 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x333dfa39cf043039fa08ccc230fb05c6
  | 0, 1 => 0xeef3eff7ff0cff3dcfc655ceaa3105f7
  | 0, 2 => 0xfecaef3500f3110cfefb0135
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x32ffff00f20000ff080fcd0f0df000f
  | 0, 1 => 0xfff0fff0ffa0fff0fff0508faf700f7f
  | 0, 2 => 0xfcd0af70005f000ffff0032f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 22 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 22 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 22 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 22 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 3 => 1
  | 4 => 45
  | 5 => 78
  | 6 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x262c4955
  | 4, 0 => 0xd4724459bcf585c49e26472998feb329964dce63946f16e993ea78cc9367cfdd8a9c8ab78a5b89a9806caeac77724edc751fc4b168cc9aa1613da6085ff835284d45e4874ac2b206454e2877419252be4000270f3c29e3503a7fc278390377d438d1a6893869959f37f6744636835fef36103e963453bfb8303f1d572e6d5a282e0d91442b01746827d46bdc2642174020bdfb6d1fbed01c1b17780c1aa456b31632bfd908aa21e8033743dd0194cf8601448fa3
  | 5, 0 => 0x81ff1f427f0d0c707da013c77d3056f7791d674f7773467776e830cc74f57c927414d487731739146dc6c69e6d608b476b3b80c868362bda67f4f867642dcc79615373f3600fd6bd5db17f6c55e81f9e5473731554429f0f51441c8c4f517d914d45e4874c77250b461172ac456810c3446efe5543046dbc3e48a0903d8bd6e83ca62c393be96291398e9fc8389a21d13869959f37f6744636f7ad7a36f0817c36dbee4236835fef3549c29333a74e3c2f2507782d65ac522a310c4c20bb0d631b17780c1931425c17c72979146a2af0126ce0d71086ab270f83a10c0c6338000acfdc880ac0c3a909aa7301093db0d908bb3123079b3c820626fc0d003a448a
  | 5, 1 => 0xea7e1a64c26cf6d0c01780ecb9e75b0cb93bdbcdb1a546b7b132255eac2d095ba940a056a82f04c78fdfebe788bebc24861eb834859934fd
  | 6, 0 => 0xc26cf6d0b1a546b7a82f04c7859934fd54429f0f4c77250b
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x210302144080061030124404006101000840400a1000018400002102002840c0811000018408000002000000c085103000000404110200000000021000028404081101002840b881200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 26 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x4012a13dc16a0ac528ab1a14449c8829cc520c41
  | 4, 1 => 0xc0ce488c18e7c607
  | 5, 0 => 0x126a3528457142a2b94a294e539589725212a954
  | 5, 1 => 0x8154b6a0ea2a94951d2a20906394aa5142752869
  | 5, 2 => 0x2a29d4a51ceab152a
  | 6, 0 => 0x14a528a5
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_35 roots_35 5 s ws hint
  | 1 => checkCutEntry dom_41 roots_41 5 s ws hint
  | 2 => checkCutEntry dom_42 roots_42 5 s ws hint
  | 3 => checkCutEntry dom_11 roots_11 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_43 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_43 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_43 == dom_43) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_43 goalM u ys) : RunD dom_43 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_43 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 26 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 26 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 8 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_43 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_43 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_43 roots_43 goal_43 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_43 goal_43 := by
    have h0 : isConstB dom_43 goal_43 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_43

theorem low_43 : Lower dom_43 roots_43 goal_43 8 := S_43.noCircuit

namespace S_60
def pairsG : List (Nat × Nat) := [(8, 0), (32, 0), (12, 4), (36, 4), (12, 28), (24, 16), (48, 16), (52, 20), (24, 28), (60, 28)]
def r1sG : List Nat := [8, 32, 12, 36, 12, 24, 48, 52, 24, 60]
def r2sG : List Nat := [0, 0, 4, 4, 28, 16, 16, 20, 28, 28]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [66229402337280]
def xsM : List Nat := roots_60.map (· &&& dom_60)
def goalM : Nat := goal_60 &&& dom_60
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x57ed3edb
  | 4, 0 => 0x729331ec
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x11110000111100008080808080808084444444400000002200220022002201010000010100000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x50b4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 61 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3e0a72cacd680
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3f0e7000c4390
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_60 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_60 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_60 == dom_60) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_60 goalM u ys) : RunD dom_60 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_60 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_60 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_60 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_60 roots_60 goal_60 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_60 goal_60 := by
    have h0 : isConstB dom_60 goal_60 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_60

theorem low_60 : Lower dom_60 roots_60 goal_60 5 := S_60.noCircuit

def isoMv_29 : List (Nat × Nat) := [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]
theorem low_29 : Lower dom_29 roots_29 goal_29 6 :=
  lower_iso isoMv_29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23

def isoMv_54 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]
theorem low_54 : Lower dom_54 roots_54 goal_54 6 :=
  lower_iso isoMv_54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23

theorem low_31 : Lower dom_31 roots_31 goal_31 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccc, 0, 2)] (by decide +kernel) (by decide +kernel) low_29

theorem low_55 : Lower dom_55 roots_55 goal_55 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa, 0, 1)] (by decide +kernel) (by decide +kernel) low_54

namespace S_61
def pairsG : List (Nat × Nat) := [(1, 0), (8, 0), (32, 0), (1, 9), (5, 4), (12, 4), (36, 4), (5, 13), (8, 9), (41, 9), (12, 13), (12, 28), (45, 13), (17, 16), (24, 16), (48, 16), (17, 25), (21, 20), (52, 20), (21, 29), (24, 25), (24, 28), (57, 25), (60, 28), (61, 29)]
def r1sG : List Nat := [1, 8, 32, 1, 5, 12, 36, 5, 8, 41, 12, 12, 45, 17, 24, 48, 17, 21, 52, 21, 24, 24, 57, 60, 61]
def r2sG : List Nat := [0, 0, 0, 9, 4, 4, 4, 13, 9, 9, 13, 28, 13, 16, 16, 16, 25, 20, 20, 29, 25, 28, 25, 28, 29]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [67333225709568]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 3 => 1
  | 4 => 7
  | 5 => 11
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x8b786bf3
  | 4, 0 => 0xc25093dea6e236f9830e3eb73c7892d8381d2ba6101ee34a082d0467
  | 5, 0 => 0xc4ec6a0db759cd28af7648c1919373f090a0db9c9037c3bb4beb2c56492efa59446a71bb2fdaaebc142ecbba
  | 6, 0 => 0xe8865fd0e3c1d732c5df026130ead967300049142f8f2932
  | 7, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c00000c0c00001111111111111111c0cc00ccc0cc00ce22222222222222200cc00cc00cc00cf333333300000000cc88cc88cc88cc8b200220032002200
  | 0, 1 => 0x404040404040407333000033330000c800c800c800c803333222233332222c0c0c0c0c0c0c0c0101111101011111c8c88888c8c8888b300330033003300
  | 0, 2 => 0xc8c8c8c8c8c8c8cb333003333330033
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x8203
  | 4, 0, 0 => 0x1050941208a4124834120a4412004411cc34114834
  | 5, 0, 0 => 0xa0859140242488272cc35008e41a0a0b20d44141c8a27208f5120e41a804839904e4348a262c835
  | 6, 0, 0 => 0x1390b20d8027216650004839100272c835009c889144e0a1646
  | 7, 0, 0 => 0x2721645
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc700002d3359b1f41bb4b329907d06ef124913f6ff77c01200
  | 0, 1 => 0x1860837ff8003803c41fff299c70e780c3359b9e6533f05f22
  | 0, 2 => 0x39e7df3ffe0dd
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd7040029ba1df5dd0ef59178803703b8000003f23f11f91f88
  | 0, 1 => 0x7003fffa003f23f11ffff88d70e7800381dffe3f11f91f88
  | 0, 2 => 0x3fe3ff1ffe877
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 18 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 18 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 18 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 18 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 3 => 1
  | 4 => 25
  | 5 => 50
  | 6 => 24
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x328b90f0
  | 4, 0 => 0xf4eb05b5ef44c1c7db2d3b10cfce6401ca51b71dc5df0261b7c4cf8ab71ced5eac0641eaa4fe51e3a48b5de58e0438db8bf46e9987b5ed2c863fe8b283a20e8362341d346111918d57625bb04522bfa735e53c821d1b76fb1cf7663610d7313604edd1bf
  | 5, 0 => 0xf6b9c127dada9920d8d6ec56bb40cffcba8b7723b8eb70c5ae8bb86ea7e7666794dc704693f1dff38e9c273e79ed71c770b9526d690b0e82653667d861c1332d5935986352d498445167056c5142f4a74ee7e51747b36e114455b75a4441741443e2c35c4356e3c142f8330941e7d99e41a6179f3acb03cd3939603034ff1521345aacdf2b4bd4102854d8d6270d52a32626ca0d25974e29253f9b2524acbdd6234cf2141af66afe18affc701522786a13443b67110a6d1e0f78c98105d65b6e03cc6c5f01bb6b1a
  | 6, 0 => 0xd3b21256c7ac3e4dc57e2f84c50133acc2a4578bb9bca21db479dde1a323d1d6788d0285782e51cd7633680f75f1a6106921a5eb6888f6dc66c80b75653667d859e2dc9a390efd9136487f0126460bbe1c4a1dc11acbddc71944d73e1010b7e4
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x608808000000100004202000284040020880800c410100000004000084020262100b100220100100204c4028804000308000000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x5414526052264320534031211
  | 5, 0 => 0x88ba1a09110063b878a098608700030
  | 5, 1 => 0xb98d8073a9b887c608
  | 6, 0 => 0x7cc0ccc70c00000cc070cccc
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_41 roots_41 5 s ws hint
  | 1 => checkCutEntry dom_29 roots_29 6 s ws hint
  | 2 => checkCutEntry dom_60 roots_60 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_61 == dom_61) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 11 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 6 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_61 goal_61 := by
    have h0 : isConstB dom_61 goal_61 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_61

theorem low_61 : Lower dom_61 roots_61 goal_61 8 := S_61.noCircuit

namespace S_62
def pairsG : List (Nat × Nat) := [(2, 0), (8, 0), (32, 0), (2, 34), (6, 4), (12, 4), (36, 4), (6, 22), (6, 38), (12, 28), (14, 30), (18, 16), (24, 16), (48, 16), (18, 22), (18, 50), (52, 20), (24, 28), (26, 30), (60, 28), (62, 30), (32, 34), (42, 34), (36, 38), (46, 38), (48, 50), (58, 50), (52, 54), (62, 54)]
def r1sG : List Nat := [2, 8, 32, 2, 6, 12, 36, 6, 6, 12, 14, 18, 24, 48, 18, 18, 52, 24, 26, 60, 62, 32, 42, 36, 46, 48, 58, 52, 62]
def r2sG : List Nat := [0, 0, 0, 34, 4, 4, 4, 22, 38, 28, 30, 16, 16, 16, 22, 50, 20, 28, 30, 28, 30, 34, 34, 38, 38, 50, 50, 54, 54]
def mpG : Nat := 0x1fffffff
def pool6G : List Nat := [57235775824384]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 3 => 3
  | 4 => 100
  | 5 => 260
  | 6 => 137
  | 7 => 18
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd6653992bf0b69e4ab901c40
  | 4, 0 => 0x964bd416955dd6938c0a28918b80b70589dfd81789427e1985d3ffe27676258b73095e666fccd3a36b31a1675f0687b55ebd5e485d77c5505c95ee6a5b4d74d657ce84625550f323511e9cf34f37b0b44ed5ed144e43be274cb2f1394bbbfbab4a6ee0e8497ce48147bcf48946e1483641899dbe4111ebfe3f5f4d443e96b6f53d4c50be3174f956314314fd2daff7a92b85a72f1e51ca9e1c7faf0a1b093910158f6a79155a62b914a84e0d1172a2bb10d8beb91040af8c0fe21fb10e1db3b10dc39bcd0d0271cc0c9d05c80ab2c4dd0a72b54e0a00a71e09d28804096d2be508ec7f5c07ddab4307d037810742db6b06038fcb057afac704087513037b7472
  | 4, 1 => 0xfcce2ec7fbc7d744fb718242fa3924bcf91da85bf2406193ee530f72e3d0b6a6e1fe4419df8b5070dd6a5febdc677999d999f1dad4e52b7ad0791916cf0b11d3cce0c159cc98a298ca9f6619c875159fc18de609bf3c3ad2bc5ba0d5bad08f18b3511c5ab2859e24b1e67ea4afc382c9ae62112bac8cc9d4a8c3955ca766e8d7a4ca66a2a4476c8ba0bd8aa49ad4913b
  | 5, 0 => 0x2da21aef2d4a26742cf08da32ce045d829d1acde28442205255adc752430a179222ad18621c8414b21958a832151d15d1f23464a1ea9ff841de7d1d81de120a81d71d1631d5243c21d1697e41cf4aad71ca838db1c7faf0a1b4780e91a7de861197fa045174fe5ba168d18961615189815aac36c14eed1cc14c8c22612cd4164117c48a30f9fb8430edb28830e4da2350e3354f90e311d910dd77d6d0d98a6310d4530600d2698010ce68ba00cd961da0c8021200b1adfe60b039c260abc3b260a3872b50a1d9d050910752f090fe8220825517507f34c8b0781fd420781ca7606e624b505745ccf04695e21043d06b403ce1c34016bd17f00c93a16006ae3ed
  | 5, 1 => 0x597564c3581566475799b95c5576907a54e6fa5d54ae14a853b32f76536a8632534c400053430693513189b44e43be274cc892814be03c904bd19cf34bbb6aab4b5202e54abb688f4a70dfc049788fe649748884494efeaf48a78ae94891181547cae25b45a7b9794449345543d1f3c543a59c5842423c4a419831634122230940499e2d3ff9deb33f6de0e93edeb1c23e8aca763e1f4db33cba23bc3be9d4a23b845ada3aef7d553a8fd34239a9b8e5394aec4d39364abe38a271dd389adb953812f90636ef63dd35fd12b235d9896834a6e4cd3401ee1f3352386d3235ff1d315799cf30721304304e6fbf3031d69b2f7476ee2f349df42dcdc4612dc598f1
  | 5, 2 => 0x9bf3b6af9a9dbd2198c7de4a97a257f8977abad693c694679218afaf9156ea298f58bb808f50c6b88efa16c08d840bc28c1fc9d98c1266c88b24004f8a07ac1d899a1bed88f9074988f0110687abe3d5878a2f2186c5c08c85cc04ea833f375f81edeec981ba911481acb45a808ab8ad7f90409a7d8f53847c3b51907a9d6da47849da817825999c75fb492274fcc61c746f4980721f17c86cb2bc186c007be769392cdd68d35b916892a39d687b03806856c29b674d9844647ceba962529b2f62284d1c6174c8d76117b1d8611079bd5fb3f4805de4f8395db8a0cc5d3a2cd05c9d736c5be844ae5ba073f45b9fb53d5aea7fe15ae9c1a85ac981f05a386222
  | 5, 3 => 0xfa3924bcf99e54e4f95177eaf79ea3dbf50221a6f4267b79f26d1cacf266b896f1d668cdf1ac09f2f19d200eeef717aeee87d02fe8b372a4e6d11fd0e69076c9e615f95ce5f5a6f1e5959197e44c6678dfbab0a6dc7d1ae1dc702dc1db94c88cd99ff7a7d8d63688d78a1b9ad6abe60ed006b23ccfd9ec53cdaf9bd9cb9b0682cab50761c9075f87c5ceb85ec3abbc83c2698b6cc25d294dc1921138bf67c0bebf3c3ad2bad08f18ba98ddb9b5224b43b3048708b1c33a37b188020eb0910c80afd92411afa220a7af2b7351ad0122d7a727e125a6442c99a53704c3a3956b68a2216193a1adbd11a1821a64a0bd8aa49fc695169fb9df8e9ef6343b9c0e03b2
  | 5, 4 => 0xfec5eeaffcce2ec7fc5c2097fb7bc864
  | 6, 0 => 0x5f0e35915e0f38715cb7dc245a555809582b078f567230e35645d97654ae14a84efda9b34eaee8914e43be274c93db9b4c8498174bd0de3c4a70dfc04920aa2747fdffd545a7b9794563143143df3b8f42a4d7b041add2ab3f2ed2b23aec918e38eb2da838289a4e36c831cd3484217c3392251531c95a62307ac72c2f4a3f3c2deafb612ceb4cbb29fd525229186e54256d7e822470867523a3cfc42078518b1fa59fed1e20ac6f1cbdda231b2d707e1943b97d17b655ee12a1467011f623a911c9cc3c0fcbd32f0f9f7bc20f0569e00efafc5a0edb28830da2fa620cd961da0b5e997d0b281df30b193d6e05ae739b050d59ca01faf53b0184a2dd012bac3f
  | 6, 1 => 0xe18ea52ddf8881bcdcfaaa71dc4a21ccdad059f7da3f6721d9d1d6f1d7c1ea25cc303307ca05e28dc9075f87c85d54a0c6330426c3c15dcbc28db1a1c00b1552bc615c06b90b1695b88e7d9fb4b4a6adb37d9b99b28a5633b1c33a37b02713baadf05bd0ac1fffb2abd82ef8a7d17460a4e5cfac9f5c9c509e7b792b9c0957f79b89bde998029d5f95a2cace95646d4193dd575c93787a548d40e4298c1d927189a98de08905b24e8634cdb6833f375f80cc57747b35d1fe79213a05783b3ae474685c7d73da2afa71ebba13715531f56e8881cc6d4e52e86beadd156a97b20168cf34176856c29b6787a0be65788c1265007d2a6304fc6860e3fb45608aba8b
  | 6, 2 => 0xff632e55fd38dddbfa4ec604f9419e2ef67be79deffe501aeff19a92ebacf163ea7231cf
  | 7, 0 => 0xef945754cd2bd370c872f5e8bc615c06b88e7d9fb0c2758fa4e5cfac9e7b792b85d3f3cd60e3fb455f32b75e4a8681083ee011901c67ee0b1a3d9d910c99170a02274ca801faf53b
  | 8, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa00aaaaaaaa0000000141400002aaaaaaa800000005511551155115511a0a20022a0a2002354015401540154028280000282800004444444411111111
  | 0, 1 => 0xaa00aa00aa00aa0000000155555556aaaaaaaaa802a805040000050400000002200220022002354455445540154022222222222222225544554455445544
  | 0, 2 => 0xa8a88888a0a0000155555555111111122222222000000005554000050500000aa88aa88a08000004444444444444446aaaaaaaa82800005454444400000000
  | 0, 3 => 0xa0a20000a0a20000141555541415555622222222aaaaaaa8000000044444444aaaa0000a0a000014141414141400000000000008888888d500550055445544
  | 0, 4 => 0xaaa8aa88a0a000015541554000000002aaaa222000000004040000050500000a0a08080a0a000014544444541400002aa82a802aa82a805151000050500000
  | 0, 5 => 0xa0a00000a080000155540001555400000000000282828285550555050500000aaaaaaaaa08000000404444414155556aa82a80000000000000000005055555
  | 0, 6 => 0xaaaa8888a0a00000141155101411551220022002a802a805544554400000000a0000000a0a0000151511111515111122222222202000005454000050500000
  | 0, 7 => 0xaaaaaaaaa0a0a0a15555111155540002aaaaaaaaaa82a805555555555550000a0a0a0a0a0a0a0a15555555555115512aaaaaaaaa2a22225050001050500010
  | 0, 8 => 0x22222222000000001414141414141416aaaaaaaaaaaaa800000000005050505a0a0a0a0a0a0aaaa0000000000015556aaaaaaaaaa200004444444444440000
  | 0, 9 => 0xaaaa0000aaab4141415541414156aaaaaa82aaa80005555550055555500a8a8a8a8a8a800015554444555540002aaaaaaaaaaaa2225544000055440000
  | 0, 10 => 0xaaa0aaa0aaa000000001555400014142aaa80002aaa8282c440440044404400aaaa0000aaaaaaab111000015554000000000002aaa80000000000000550055
  | 0, 11 => 0xaaaaaaaaaaa0aaa141414141555555542820282028202825000500050505050020202020a0a0a0b1111111101010100002800280028002d555555554545454
  | 0, 12 => 0xaaaa8888aaaa88880404040404040406828a828a828a828d454545400000000000a00aa000a00ab4101410141014102a2a2a2a2a2a2a2a5454545450505050
  | 0, 13 => 0xaaaaaa88aaaaaa895511551154015402aaa2aa22aaa2aa25544554455440000a0a0a0a0a080a0815555551155540002aa82aa82aa82aa85050000055555555
  | 0, 14 => 0xaa000000ab5551555155515552aaaaaaaaaaaa828444044404440444088888888880088015554040555540406aaaaa2a282828280101111101011111
  | 0, 15 => 0x111100001111
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x80e18c284066080803
  | 4, 0, 0 => 0xe0848640404a9940a201174300448e40a5c48f42c04a8f40a504024100870640a209824024878e422088094123c70640a2020141a0848640a0860b40a280894
  | 4, 0, 1 => 0x80808e40a2038140a0818941008f0e4127878e40a6c10b4221448f40a8420140a0901240a2011f40a0818b40a48f0f40404e9c42c08d1540a6c2024046890e4
  | 4, 0, 2 => 0x22a410940a08f0b40a0892840a9c1094225811540a080924220890e4040458e42298109422941094042520e40a1011e40a2012340a2010340a8c48f40a091094
  | 4, 0, 3 => 0x4c048e40a2809241008d0e404487064342478e40a2012f45c203ad40ab01094561440240a6890f4042472840a9c40240a6008940a2010640a084aa40a247864
  | 4, 0, 4 => 0xa09c0b40a084a840a201364220848e40adc10940a0861242c08a9e40448f0e4221490f40a084b64045c48e40225a8e42cd0101404cc48e4221411240a099314
  | 4, 0, 5 => 0xa4c1094221410b41a1420142214202474d010140a089064101c08e4100860e40a1008b4721413140a0911240a2012840a247a84043048e4222010e4222478e4
  | 4, 0, 6 => 0xa08b8945c09d8040a044b54040490e4
  | 5, 0, 0 => 0xa0849e1ca144020249428804c80ac50a08d0950a6c10988a14089243d4282862612c10a2013b50ac80891ea1411a13015f910a084a912c14109500141123c815f0246255e8504044abc0aec90f5
  | 5, 0, 1 => 0xa0a5bb12a16502762540110a084a490a09dc050a08d0924a164027649428202263a85045dd89578144028ca5813b025542ae10096abc04ec48e51a080891caf02898c3d413b024872855c247ad5
  | 5, 0, 2 => 0x1009d8ea2af0282131142d304044a82762690e5782013b1ca00885123d1d891e3a8abc762478e51a09d89a2a1410113415f82133c728d0a0849e50ab814e12a16682762543820224728598080925
  | 5, 0, 3 => 0x5c203bb1ca442bb123d5fae4c084acc040448e50ab823b16b2013b123942bb243e7a88040448e57e14109aca1c13b13455f85aa084a8504044d450a8410124a008851009029b0424aa800424f0e4
  | 5, 0, 4 => 0x112013b1ca14101136941013a2472bc0a1013b50a08089b2b6029b04255c8504044aba5cd013b57e597022aa0028804310b0536084a8504c80955221440276afd702243942d704ec4a85100849e5
  | 5, 0, 5 => 0x7e14d8804af0282c0255d891f3c72df0a0808951a1570476afc29b123d5e0510080a82bc0448e50ab814312ab81121cb55e0502247a855c084dd5221410962a8410112395702b82472855c084db5
  | 5, 0, 6 => 0x4044951ca0029b10091702764872855c2015d50a0b20112a14101138d5e05100b12800a6c48f40ad010112af1f8504255e0504ec5abf0a0809252c1410124a141099f114402773c72910a0b0895
  | 5, 0, 7 => 0xb9c0891eab9d921e39428868080abc7e1440250a084953ca14101123942ae14ec4a8504044e6578fc2891eaf48850425648504044a800a080924221410924a15702ca2d428202245a910a099095
  | 5, 0, 8 => 0x1411a248442e904254168022472ae04ece9c50b2013b16afc10112394b02022472ae04eca9950af81098ca00281243d028804045a85ce2010155c61d891ca157022511428404ee7a965ceca8f5
  | 5, 0, 9 => 0xab8402caa0040202390001123c722e042474451a1411a12a17502762542bb02487abe04ec48e50a09d8b9ea1438202254282342472855c0b289500080891c8582821279428804047285022478e5
  | 5, 0, 10 => 0xa0808988a176820225440276047285d809d895040448e38aec0891e395c910a084abf0ab811250ba840276a00288047902ae101dda8505840925001449e1e84428202494002342472055c2016b5
  | 5, 0, 11 => 0x5c09d8b1ca0b081123942ed10080a91040448e50a2360276a1778202255fae05904a800a10101478141128ca17702022542ae04496aae0809d8e50a2011a12a15f0202254282640492850404e895
  | 5, 0, 12 => 0xa084923ca178ae042542880404aa850224a8f522141091ca080892439413202247285de2010150a1013b02a14110022542ca04ec928022141124001410116814101251d42820227828504044a85
  | 5, 0, 13 => 0x221440212a1570213114b0276567a82764a78e50a0808932afc29b04494b0510080a960a0448f5001410950800882123902f204ec4a8505a008951a4428212a582820225488504ec928504ec08b5
  | 5, 0, 14 => 0xa08089e6a141091c1942ae14ec92854c080895221508212a1440218255f9b04247285040449c50a08b8112a1570805115e3f0a0892855c247c450a09d8950a15f0804ed42be76247a9104ec48e5
  | 5, 0, 15 => 0x80921c8001091c19088502247aae7625a8e52cb9a0276a1410113d14685040492bf0424751522141092aa1548202255e3f042472ba0a080895221410950a582820255428202258a85040490e5
  | 5, 1, 0 => 0x741440202a002822e2500160404aa110a201015
  | 6, 0, 0 => 0x2c1570804ed9f855cec48f62c1573b123d9e055c09d926001748202254000221410940009d891d45403c04ec48e50abbb027625976904ec48e60a09d811249ac055c09d896783428276258b055c09d896eaf02827625803f0ab84025
  | 6, 0, 1 => 0xb9d7027649803c0a0808951a1413b133d9e2e04ec48e67816602762582ae04ec4f867e15702c22582ae04ec4f76004428276254282762678e67814402762582aeec2013b6a6b813b1239800504ec94f50ab813b12659f855c2013b6
  | 6, 0, 2 => 0xceb813b1239803c7e1410958a1570276259e0504ec49561a157027649828804ec4cf67415702762580000a6c10942c15702765582889009d8960ab813b243982ae4c09d8960a9570276258002762678e500fc29b04255f855c084926
  | 6, 0, 3 => 0x1413b024942ae04ec4c761ab813b123982ae1009d9260ab9d89243d9e3f0a09d896785828276258005040448e5741570804ed82ae100b0bb60000282024900165c09d9550abb0bb123d8005ce08089500b813b24395e0504ec4c26
  | 6, 0, 4 => 0x5c2013b1239afbf0ab8109600002821279068504ec089600f02bb123d42d35c09d8967e157021369803f0a084cf50a09d892b3d8000040448e40ab813b13418282760448e65c1c13b123982cc5c09d92600f02827625400d0a080895
  | 6, 0, 5 => 0x5c09d892a3982ae6809d8960014402773d42ae042472d62c157027649800576247cf5001508202254005112013b57e157021239828804ec08965c09d9d1239803f0ab811257e173ae04258b0504ec4cf60009d811239400510080895
  | 6, 0, 6 => 0x282022502ae0e09d89600b813b123942ae1009d8e67817482762582ae762478e6005828202254282760449562cb813b123980055cec90f50ab8402762d82ae10d013b60ab813b12398005040449550015702764942ae04ec48b6
  | 6, 0, 7 => 0x1570404ed42aedc09d8960014402760542be5c09d8960015d81123d42ae04ece8960ab813b13119702762471c60000288040500000a0448f400157021311402e1009d8e500b9d891e394282762494f62c1413b022580057c09d895
  | 6, 0, 8 => 0x2ae1009d9560ab9d892a3d800504044925001413202255702762490e60015702762d42ae04ec9476004428202256c3f0ab81096
  | 7, 0, 0 => 0xab8402762580000a08089400b813b123946855c09d8960ab813b123980055c09d925001413b133d403c0a09d8950abb482762582ae04ec49260ab8161762580055c2013b5001573b123d40055c09d8957e1570276258b055c09d896
  | 7, 0, 1 => 0xab813b1255800504ec0895
  | 8, 0, 0 => 0x55c09d895
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xaaf6fdd80000003ff24089fff3666d5c90225578588b03200015521222
  | 0, 1 => 0x550f4ee801b7eefffe6ccd018000055090227ffcd99aaa99b3355edfbb
  | 0, 2 => 0xeac80007ff7b776aa00001c190000aac00002aacc99bff24089d590000
  | 0, 3 => 0xd0c90001f9bfffeaadbf76004cd99f0c900066640100004244555edfbb
  | 0, 4 => 0xeac800077640103eb240010100000c8c80006ae48113abe2c45a192000
  | 0, 5 => 0xc0c8000787fe0000000f61dd90040ffc90220a9bffffab20000006dfbb
  | 0, 6 => 0xfac9000151b7eeeaac2c45558000080c000075773666aa00001c190000
  | 0, 7 => 0xffc93fa7d7fe003ffe6ccdffff844ccc83f87fffffffffbdbbb8990040
  | 0, 8 => 0x5549022199be03fffffccc006d80bccc83fd80001eefffff089554c800
  | 0, 9 => 0xf003ffe6e41ff7fbff081f5ffe22eeee4207affe113ffffbbb41ed800
  | 0, 10 => 0xeef882007801fd3c3ff0175540400f0fffddd05b600000db000000c999
  | 0, 11 => 0xfff9bfb667f7fec88db01711807b01137c07d5401640441d01bffdeffd
  | 0, 12 => 0xfaffecc8888c01b7724fe9dd9004015074eec4601ec3bbb9ff3dd907f0
  | 0, 13 => 0xfafffddd578588babfbf7755ed800ccc83f87d7fe003bbe2fe581fdfbb
  | 0, 14 => 0x5000eef77f7feffffffe95540590aaa020078ffe01bfb24fe02a23266
  | 0, 15 => 0xa00266
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfbf7b807d1a03fc1021001f3e77c0fbf7b8078180303e8d01febbb7f
  | 0, 1 => 0xff0fcff807dfbdfffd0e1181e46800009c3b80781803fe98b11ffec788
  | 0, 2 => 0xfffe3c47fd31623fc10211e1fc680fff63c4002ce9dffff8f11fe08108
  | 0, 3 => 0xc0fbf401f82e5ffffffffe0144480f0fe340667d1e0001674ee01e4680
  | 0, 4 => 0xfffe3c466000403fc1021181f4680ccfa3c0607d1a0303e8d0181f4680
  | 0, 5 => 0xc0f2340787ffa0003e8de199f4780fff63c40000e1df00000000003877
  | 0, 6 => 0xfffe3c41f82042003c0c01fe0810800fa3407fff1e23fe98b11e1fc680
  | 0, 7 => 0xfffe3fc7ffffe23fff8f11fffff88ccfa3f87ffb1e23fff8f1181f46f0
  | 0, 8 => 0x1982e03ffffff100003807ccfa3fb800001dfffd8f11ff4c588
  | 0, 9 => 0xf000bfe7fd1ffff3fff01e1ffe80fffe3c4787ffa03fffff11e1ec680
  | 0, 10 => 0xccfa3c0078005e3c3ffd0f8144480f0fff7bf87ffa0003efd0000178f7
  | 0, 11 => 0xfffe3fc667dffdccc1001001f46f00001c03ffd31620cc1701ffffc7f8
  | 0, 12 => 0xfffffc40000e01f33effeffe081083f05cbfe6791e03fff8ff1fffc7f8
  | 0, 13 => 0xfffffc47ffa1c23fff8f11ffec788ccf23c07ffffe2333e8fe181f7ef7
  | 0, 14 => 0xf000bfffff1fe3ffffff19944580ffa4284787ffa1ffff8ff00003877
  | 0, 15 => 0x77
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 29 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 29 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 121 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 121 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 121 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 121 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 3 => 1
  | 4 => 116
  | 5 => 351
  | 6 => 199
  | 7 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x53a3c14e
  | 4, 0 => 0x7825999c76d193b8762aa9aa75fb4922758b59e871ebba137010459a6cb84a0b6856c29b62284d1c6131a6815be844ae5b7855745a128b7f5970a04b585fef1657c449425509ac685131301e4edb8bd84eac46094eab256f4da8ee4f4abb688f4a2aa22c48911815480051b24528cfe145174e91412fdf694038f59e3f0a85e53e16998b3cc8f3583af6fce33aec918e3a5bcb2b3693ff7731bac6bd30532eef2e0c3a322c4e860b2be1e9b826a9b31323cceb75222cf19c1edb323a1ea9ff841e3d63311de120a81cb0e1c01897fa2417ad1d84129bf2961192b8d010c1703f0f75f0ae0edb28830d515e910b270e17086cae81058b8bb803ce1c3400ff4847
  | 4, 1 => 0xfd63c7f9fc5c2097fa765b29f99e54e4f85205f6f7ea48a2f6af7b80f528e977f112dd1aeb9bb479e9825c59d92b4f73d60f6fa9d3077f94d0e4738ccc303307ca32c9c6ca05e28dc147e8d1bf1c600cbd732001bc615c06b441c1aeb178764eb01fc552ade399dfad6b1b9daaacca36a2af1cfaa0eebd5a9efb70b09bc78df49a3bfdff9921e7fc98431f6994efc6ff9492ad20939ee9f09156ea29909d319f8f64e9b18f5f179b8eb090e88a234a0e877177ae86ee053c85ca202384f91217808722847c3ef81a7c3b51907973a718
  | 5, 0 => 0x228c2b522247f7f72101f2ca20a33c031fd6d2a31fa59fed1ec9d35b1e3d63311d1960e91c9f82e11c67ee0b1ba5707e1a3d9d9119d4c67b1931431118e1198a18ad9b6c17b655ee1600847c15b3981f14ef33fe1498939e14963494132b623c13171e1c117fa3d511331bc9112532ce1089b1ae0f81db0b0f0c5b390ed032c60daadb050da2fa620d969a490d8e50c80d43dbe40c99170a0c0b9dd50bd6997d0a97b53a0a68cc4e0a47a0500a0cba81095974a308ecf6bd089abb8e085be7ac0834215407e26a07069579fb064e98300430bd0503e57afb038ba2ac0321049d028ce58102012d3501bb2a81015cdef5015b3c49012bac3f00fd1b130005d9e3
  | 5, 1 => 0x452cefd9444b92d3435573b542cb423642756322414a981e413c8a6e41251d73411c347340f0d1263f18242f3e3348253da4873b3d61f2063aec918e3acc42ea3aba723f3a5bcb2b393beaff38d8b3e8385daa8237484a4336a9a0bf3682182c36753d5036152b5635e357eb33b2dcd9323528e831cca9f431c95a6231bac6bd316db36d314d5d72313efe71307ac72c300ad86e2fea00c92f205d7a2eab98122db4e5432db344b12d7c6f802c8ff2f92c874bb22b9a09402a7ab72f2a71f3672a6148d92a1beedf29c73b3029426f41293ed89f2914f3f428aff08b289078e82693736b255b1cb52517aabe2446d08623aa57a9233f3a9822fa16b422df8b4f
  | 5, 2 => 0x677061c266fa75096676e0246538d32264d0248f64124b1463ace84662947fc36262ac5861ad93cd61aa1c446199f66e60e3fb4560bbed41608aba8b5fb56d315fb335c95f7fcbca5f65741a5f0e35915e8c59f45e7365b95c62097a5c35da8b5b85dff95af7273a5a3d4c555a32991e598b53d7595b8f7f592b28a3590f47665824e3e7572b9e08563b4acf54df475e5457c9a254437413522c316251ef94dd51ed77735184d7a95137034b4ff65c5f4fb3757c4f3219984f0b7fbf4ebd82f34df9d3374da8ee4f4d15cd014cb7affd4c93db9b4ba93d464b25ceae4abed99b4a503dbe48ec748648560ce64825ed44482203a64671520145d8ec2f45526fa6
  | 5, 3 => 0x9a24da679a1683759a0f259e9921e7fc987a5e0a97600d2095b8c993954f099593379a4b9285087e90cf02869070b0a2905ab8048f4240e98e6c59458d8631e28d40e4298b2eb7e78a9e98e2885256af860aa84485f9061b85dfc16b85d3f3cd83c729ef82908e0c805e3d937e6759967dd1d49b7d6d0af97c75b0cc7b8c910179213a0578c91908786fa500783b3ae47652916276455486762096ab750af481745954d172f2c48672555f1e71ebba13719713a271482d8f7115790570ff444270e692937059918c6e8881cc6e6ace166e2f41126ca2938f6c7c81966b024c256af1de216ace96a36a97b2016a3826eb699fd79a68cfb528687d89986779efb1
  | 5, 4 => 0xd6701dc4d60b7d9ed601db27d530cd1bd2a5e1a0d0804a37cf445427ce5bb87ccd2bd370cc303307cb1e4d20ca05e28dc912438ec85d54a0c829fb68c6e7f314c6bd79d6c6330426c5677a23c32fbf93c102bf9bc00db739c00b1552bfa27588bd28825ebd04990fbcf0050fbc615c06bb80dfe2baffac59bada4895b9436c8db88e7d9fb801046ab4b7702cb448b408b3cfcccbb0998a1eaecbfc3bac6df98dac1fffb2ab768243aac26b7ea9ec5f66a9a85b4fa9732a4ea956a925a8672874a72ee421a50493a7a49fb60ba45511c0a400f5caa3475155a3157deaa166f9cea1374f70a00c0a8f9f5c9c509e7b792b9d4b957b9d0fbb2a9cf444ad9ae56ab0
  | 5, 5 => 0xfeb763a1fe2197f7fda2d6a1fd828790fd7504e3fae4853afab2e988fa4ec604f9419e2ef67ac247f4d1823cef332bb4ebacf163ea9f30f8e9d9d99de959a300e669fe78e43fadfee3bda764e18ea52de09fe514e04f2138dfc96f11de2de379dd42c407da9a1f75da545070da0d7f35d9d4b98ed7a932b2d69b2777
  | 6, 0 => 0x314d5d723121fa253086dc3c2f395cb82d8b32a72d4f1bbe2bcc83902bbf7ee42b3a08d42a0c74922a07af1529e206dc29a42bec2957f7c728d6cd9d27dd5e9b2495b66f244abdba22dd9ca4227bf986226651e721fd933320b8053b1fc573c41f7c0f2b1e19899d1dec13431c67ee0b1b5608241a3d9d911a38d81419b565d916d7fe5d167ceffa15437603133c174a12ad228511b6feb811331bc90fda308c0e40d0c90e1bb5fb0df60a700de22c090d603d620d4f12330d3c54130c99170a0b1203990ae763060a0c159808f072ce0838bf6e07ebfddd06c62254057bc36f05271e1804ef2b3004e11b64040787cf02587f5e0247aafc02274ca80043396a
  | 6, 1 => 0x85d3f3cd84dfda7982b6317d8176b9757db42a847da2dc027c4ebb707b4d420b7aa9ae6b78007311725c78907139adce6f018e5f6e83bc4f6e1a51bd6db4f8616d738d916cd73de568e5567068a0cdff680feab667f615726735fba7661d735d61ad93cd616ad6cd5f87fa5d5f32b75e5e5d17965dce554d5c4358d9586bdc58572b9e0856dcb0f551db45435134d6174eef1ea54ebd82f34e0866dc4d61069f4ce1e6e64cb9d3a64bb708f84ad47ae34a8681084a759e844a5d770a492a593548e9f6c248839509462e950145093d40445e367d4217d4dc41c788de41453e963ee011903db5c4253a8166bd389af75a364db4603430462c33f562683330c951
  | 6, 2 => 0xef945754ed2bffb1ea4e3e79e96adfeae959a300e7659ee1e14ac1a1e106bd8adaa5b390d88a11b3d69b2777d6177c6fd5a49964d0804a37cd2bd370ccad6bd0c974ce88c872f5e8c62e3ea9c28d1a22c0914c90be66fc16bcda4e93b9436c8db6ae9b28b4cb6d34b29a675cb26930b2b1e1d748b0c2758fafb786ceaf93ea70ad39bea2ad35c20eac1b3a35a962e3a7a8e9e0c9a82a848aa5170262a403bdbda400f5caa306559ca2130047a1bc92ada02e17639f91547c9ec973069ec082bf9eb9aac29e0b5b9399ffdb2c99f2e1fe988dc7ea97600d209564aadd9560467f915cd8778f4fdf338d99ad0a8b03fdee8a016f898973a60386b9d330861b12ef
  | 6, 3 => 0xfafa2682f939b6ebf89ee378f70f6671f4d7710ff438b0cef34d38ee
  | 7, 0 => 0xf438b0cee96adfeaa2130047616ad6cd4a759e842957f7c720b8053b1a38d81412ad2285
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x8100000000210000000c910000000081020000000000000000a100000000410000000c5100000008410000000000020000085101003048420000210c0200004048420000340842000021002200003008420000040842000032448200000008010200048842000034484200002100e20000420c520000410c9200000000a10100000061010000041101000000000100000021010020448200d504084300
  | 1 => 0x6100000000e1000000048100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 40 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x38c3430c630210a1440cb10a0c61492071860c3105103081
  | 4, 1 => 0x2441891834102420d00864c84872872c30c410515124440f
  | 4, 2 => 0x5092c30864092824032cf14318a40308b30930a2491c1183
  | 4, 3 => 0x38c2860c92ca40a0d255038918930a
  | 5, 0 => 0x6c670311b2436860c40d62033050c35c40860d91440d85d6
  | 5, 1 => 0x2065c30c35c30d76c46c31035c25c62821860965dd4970d8
  | 5, 2 => 0xd73031433060d75df2830cc2061820c311b6171c36de283
  | 5, 3 => 0x5c21830db1175e071b74c0c20c37030443100da41811a183
  | 5, 4 => 0x1035864030d75826c90d52030c30c359b0861030c58430c2
  | 5, 5 => 0xc45c614429a40311d0d55c30c51821031431040d72c519f
  | 5, 6 => 0x1831170c56027823430c35430d77495d70831830c31a1303
  | 5, 7 => 0x18c0d71830e18044de15b8435db0d72c25c32860c20d7257
  | 5, 8 => 0x1890c25c30c57835d76d80cc1054035da40c0c63162d75d7
  | 5, 9 => 0x1868615d73060d77171216852e10d03055832447830d7143
  | 5, 10 => 0x1719e0c38463032947835c36c41427825cc5c90c329758c
  | 6, 0 => 0x7430de6c35c30c36c385b11b1430c48431581030db0d50db
  | 6, 1 => 0x5e06c30e15830db1066d66850db6db0d76c359b89b59b0c3
  | 6, 2 => 0xc30db6c31a00c30d65830c30dd61b5975830c30c3583083
  | 6, 3 => 0xc30d66c30c25830db6c30c369b6c30c30d80db0db0d66d6
  | 6, 4 => 0xc30860c31835d60c28430c30c30da0c36c66d65820d679e
  | 6, 5 => 0x59b5836c35db69b0db7570e10db19b6db6c36d778311b143
  | 6, 6 => 0x1b11615b6de
  | 7, 0 => 0x1b0c36c30db0db
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_54 roots_54 6 s ws hint
  | 1 => checkCutEntry dom_42 roots_42 5 s ws hint
  | 2 => checkCutEntry dom_60 roots_60 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_62 == dom_62) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 80 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_80 : ∀ i, 80 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_96 : ∀ i, 96 ≤ i → i < 100 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 96 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 100 → Z 4 i = true := (range_split (range_split z4_0 (range_split z4_16 z4_32)) (range_split (range_split z4_48 z4_64) (range_split z4_80 z4_96)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : ∀ i, 112 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_160 : ∀ i, 160 ≤ i → i < 176 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_176 : ∀ i, 176 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 208 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_208 : ∀ i, 208 ≤ i → i < 224 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_224 : ∀ i, 224 ≤ i → i < 240 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_240 : ∀ i, 240 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_256 : ∀ i, 256 ≤ i → i < 260 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 256 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 260 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112))) (range_split (range_split (range_split z5_128 z5_144) (range_split z5_160 z5_176)) (range_split (range_split z5_192 z5_208) (range_split z5_224 (range_split z5_240 z5_256)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 137 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 128 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 137 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 18 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 18 → Z 7 i = true := (range_split z7_0 z7_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_62 goal_62 := by
    have h0 : isConstB dom_62 goal_62 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_62

theorem low_62 : Lower dom_62 roots_62 goal_62 9 := S_62.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(1, 0), (2, 0), (8, 0), (32, 0), (1, 3), (1, 9), (2, 3), (2, 34), (5, 4), (6, 4), (12, 4), (36, 4), (5, 7), (5, 13), (6, 7), (6, 22), (6, 38), (8, 9), (41, 9), (10, 11), (43, 11), (12, 13), (12, 28), (45, 13), (14, 15), (14, 30), (47, 15), (17, 16), (18, 16), (24, 16), (48, 16), (17, 19), (17, 25), (18, 19), (18, 22), (18, 50), (21, 20), (52, 20), (21, 23), (21, 29), (24, 25), (24, 28), (57, 25), (26, 27), (26, 30), (59, 27), (60, 28), (61, 29), (62, 30), (63, 31), (32, 34), (33, 35), (42, 34), (43, 35), (36, 38), (37, 39), (46, 38), (47, 39), (48, 50), (49, 51), (58, 50), (59, 51), (52, 54), (53, 55), (62, 54), (63, 55)]
def r1sG : List Nat := [1, 2, 8, 32, 1, 1, 2, 2, 5, 6, 12, 36, 5, 5, 6, 6, 6, 8, 41, 10, 43, 12, 12, 45, 14, 14, 47, 17, 18, 24, 48, 17, 17, 18, 18, 18, 21, 52, 21, 21, 24, 24, 57, 26, 26, 59, 60, 61, 62, 63, 32, 33, 42, 43, 36, 37, 46, 47, 48, 49, 58, 59, 52, 53, 62, 63]
def r2sG : List Nat := [0, 0, 0, 0, 3, 9, 3, 34, 4, 4, 4, 4, 7, 13, 7, 22, 38, 9, 9, 11, 11, 13, 28, 13, 15, 30, 15, 16, 16, 16, 16, 19, 25, 19, 22, 50, 20, 20, 23, 29, 25, 28, 25, 27, 30, 27, 28, 29, 30, 31, 34, 35, 34, 35, 38, 39, 38, 39, 50, 51, 50, 51, 54, 55, 54, 55]
def mpG : Nat := 0x3ffffffffffffffff
def pool6G : List Nat := [69540872454144]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 6
  | 4 => 32
  | 5 => 96
  | 6 => 165
  | 7 => 131
  | 8 => 57
  | 9 => 13
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xba4e9d899fff230e99a181508343247d2f5afb6b09830244
  | 4, 0 => 0xfd6f7836ef96d4e3eeb2b85fee011a8deb21a97fe5eb69e0db898ba8ced8ad07ce2cf1a1b8d434ceb69c62eab0ca600ca3453b489f7e53a48a48559a852ed9298302d29c7f1ebe00792c6cf6715112856f250bf862f6e76244e710eb38d6004931d0b4e13121f53a2e944a67216003541b1f11aa0bcf4d8307dda81005829969
  | 5, 0 => 0xa617c20fa54326d49f9160959e51717e9d524d1799df288496a96466963c1146960e794d94100ab9938431e788c277f885691b7c84d2d09d84bd601682fd96ac813bb6507f55faf67de699e8775b9e9c727735306fc5924a6f64a3436d611e6b696a90b4695182bd63ce1a93638399b05fcf274a5ee11a135c414dd7585d1667560ec21955df9f8f5454c21353c289374cc067674ad73a7c4885fecb483c5bae48269d7d42bd817740d8c40f3c2718d43bbf479e39d8c486399341112d18ce1e262577dd25b258e22187cb762099525020100c331fc907ee1dbeca651d9d016119f95c5e17cd55d117006afc169f31ea075af3890509fb2902ddf49c004ec7c5
  | 5, 1 => 0xfb777f60f79998a9f76883f5ef961415ed0d5e2bec86b1d2eae1579ee7590306e6cbca89e38c4f6ee2ecb4e6de180d93d9ca3f13d92f9787d7f071c9d75d3594d70390fad5312f07d330d0a8cf59b100ce11fc03cd2daa73ca084d2dc41a0206c031f98abe4ae43bb8cd23d2b6281373b4705c5dafa3f4feaef83998a7917b22
  | 6, 0 => 0x4ecebf6d4e75eb344e732a7a4b6950a24afb07884ad73a7c4a799f9c48c424f548ab33ef484d990f45fa96f045caaba6444ee1a744017fd64373fdf54365cc0e42d865d43fac620a3ee45b1f3cb854923bf03cf23b0f55aa3a5c51ae39a1e8a4398ffff7393fc5e737acbdf935e6696b35501e8c35200a0a3477085d323da41727fe44cf2629693d255f2d132136b331212e10571fe1f1321fa9fccd1ee64bb71d5ba87f1b0ef75e1b0b800a1a1408251571888814d4646f145d6e071238652311f9cc9611dec73d11c9e14c11812d020fea10d50fa6b5a30f5526750cfe09410cbe9bc60c9cdbcb0ae530880aa39026058d48e30350d5dc0210a8b501056040
  | 6, 1 => 0xb8801533b7d84178b6df363ab4b32fadb2404ec1b20e25e2b0144834afa11dbcacfea175ab2c7b33aaa1c488aa0ec92da6831e7ea604613ba3172047a2b19f38a0fd41819e7f99ea9d655a08999f7cc598d931fb97d650f59749187894a87c089217b27e8e7e5e5f8c4a62838c0f936b8b94febf89c13f1d82cf89c781d7e1608098bba27fabdad37e8f49f27bd91a817b45359f7876c5b676c267ff753f905e7517a67074bdfd7e72e60d71728872916daed7776ca3e03c6b139d916a558bee6a08df8968da4363682d4cc767dcd8fc66f32e146601463a659eb26b63969b746363d698602142ed59d7f4e158868b1a53e2bb8c527d243051d4704d50511da3
  | 6, 2 => 0xff418679feb70bf2fe87e968fe1a9648fcfd0becfc6ad310fbee8fbbf9d9325af84cd585f6360569f409fedcf3e0efeef24257a9ee6d9293eae5815de500b391e446b10fe3b23e64e30b88e6deee092fd6a2c5ccd203ee82d104ca1bcbfb2be7cbd71b4fc9419c29c8ba736cc8b8560cc5f72918c44c0b2bc3954a43c2957c91bf477bc3bc334715bac5da0fba11aa76ba0bd78d
  | 7, 0 => 0x64db90ee61e7977b60808b515f9d1eca5eb1e1df591885565793f5055669e97754ce90a05298c8bb4f2b68574b59e9114a1ccab449a58b5a4727e3c3471b1a834437fce8435932a74286434041817bd440df309040ac5f47407e9ace3ff162513e560d2a3a1793e938e34f1d3775e2173652889634f2ac5c34b7dd4434626cb732f4037d326988f6318a72ef3018f5cb2dcaa17d2d8baf5e2d299e852b77d3a02ab117852a1f7baa273793cb23332686211f0f8f1f6ab1d81eea59fb1e1bc9701dbff0491b2fa1f219fd236616e6d5671388504e130f04900fa7d18f0dbe0a480da2053a0c3ee54d0a32627409345a5d08c98cc6074f996d0659c2840074f4b8
  | 7, 1 => 0xf7770946f647f995ee36b6b1eca9c9afe633321de3b79f83e2d4ad04e1e80fc0de8eb344ddf86865ddc853e3d8bffb3ad1f0768cced1b316ce91f173ce0776eccd51f9c9c88a3b0bc85246a6c68e6cdfc603f258c5f72918c55bee53c47edee2c3cb228bbee3558ab9af999db91cd535b68206cbb566e59fb38d7a61b34bd9ffb1c9e8a7b02d7c2eaf6a41daaeee92e8ae3592bcab436d15aab8f28ea8ca2374a7e9d052a6c2e021a496d9949b27864998d931fb9716539c932401b58a1e5bf6895e70458795389085b26a0b7f4b0fa57e1d950e79ad13f4749f8904747f65287162bd457155f4056f29ed786b3dc66a6b27c2096ac68ef2687e748668298561
  | 7, 2 => 0xffe4a228ff899853fc8b0565
  | 8, 0 => 0xff123350fd76da79f2c5148dece046c1e9877a69e6fe5703e18b98f6defad26fdb9c4d56d6fd65ddd2c7c583cbdb705fc3d7ebcbc2a56d3fb4593578b1d01212a88cec01a831e22ca392fab39ef0436e9e310d9896ad2b6e92645ee3816845137a98c065773a3b4c6f36b6b86e04382c6cc11cc2696e22696257e37661b0bb995f2a50a45a72328053ebb6ee51726d4d4d6e000846c18194456a7b7443cfd022420bf65b41817bd43bcc4b8e37f8e3ca32c6a5cf303d82692b9e9af026e602c326c5dee71e608bcd108d2ef00ea18b310b5eff1509aaf7d808b0633601c0cf2f01a77344
  | 9, 0 => 0xf61649e1ee12c54deab44034c708d5a6c0e804f0b749d50ab40748eeb158ad0f5d017f515a785beb55d9747246d957713f557547
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0005055555fff3ff33f0f30033ffffffffffeeffeeffccffccfac8aa88ff00ff0000000000fffffffffafaaaaaffffffffaaaaaaaaff33ff3300330033
  | 0, 1 => 0xffffffff00000000aaaaaaaaaaaaaaaaffffff33ffff0033f0f0f0f0f0f0f0f0f0f00000f0f000000000000055555555f0f30033f0f30033ffccffccffccffcc
  | 0, 2 => 0xffffffffffffaaaaff00ff0055555555ffffffffeeeeeeeeff00ff00ff00ff00ffccffccaa88aa88f0f3f0f3f0f3f0f3ffff0000ffff0000ff00ff0005050505
  | 0, 3 => 0x3333333333333333ff00ff00ff55ff550000000005055555cccccccccccccccc00110011051555550033003300330033fffcffccfaf8aa88ffffffff05055555
  | 0, 4 => 0xffffffff05050505ffff0033ffff0033ffff0033f0f000300000000011111111fffffffff0f3003300ff00ff00ff00ffffffffffffaaffaaffeeffeefaeaaaaa
  | 0, 5 => 0xffffffff11111111fffcfffcfaf8faf8ffccffccfac8fac80000000000550055fffffffffafafafaffff0000ffff0505000000000f0cffcc000000000f0fffff
  | 0, 6 => 0xccccccccdddddddd000000000505050500000000ffffffffffccffccf0c00000f0f00000f0f30033ffffffff00330033ff00ff0000005555ffffffff00005555
  | 0, 7 => 0xfffffffff0f00000fffffffff0f0f0f0ffff0000ffff03030000000000005555000000000f0f0f0fffffffffffff0033000000000000ffccffffffffffccffcc
  | 0, 8 => 0xffffffffcccccccc00000000003300330000000003033333f0f0f0f0f0f0f0ffffffffffffff0000ffff0000ffff0033ffccffccf0c0f0c0f0f0f0f0f0f0f5f5
  | 0, 9 => 0xfffffffffffcfffcfffffffffffaffaafffffffffefeeeeefffffffffffcffccfffffffffff0ff00fffffffffcfccccc00000000000f00ff000000000f0c0f0c
  | 0, 10 => 0xfffffffffffafffafffffffffcfcfcfcffffffffff00ff00ffffffffffffcccc000000000000333300cc00cc00cc00ccfffffffffefefefe00000000000000ff
  | 0, 11 => 0xfff0fff0f0f0f0f0ffccffccccccccccffaaffaaaaaaaaaafff0ff00f0f00000ffffffffffffff00ffccffccffcc0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xb146040093022039810c00c284066080803
  | 4, 0, 0 => 0x2201894025039c41e20a1b4020059a4022000b4220060a402644034026041442e0400c40220b0b42a3c21440a4c18b402440124024441041e0048e4023400c4
  | 4, 0, 1 => 0x105858a40260e224040419a4000400b31e1800e40a3c21444260a1c40a08403402202034042018a41e80a1a40260a1f4043c41e4062cd0a4022019d4020c49a4
  | 5, 0, 0 => 0x43ce2214a04799287140a72220a2951e4ca0b51e20f0b14a3d2941c6940a6100c628f4a20a0e5024400c34a0488800314b810630d281285859c5043ca1c48a8c7941c69518f10507281220c91a5
  | 5, 0, 1 => 0x1e5059a14a0078016390088062cd2811e20f0b52eac08806a3ca091c6940a75450e28f10507295220c61a14a04c143875408f1050ea8f1c7d1285023ca0934a3ca0e34a1408f10504aa31e50e0e5
  | 5, 0, 2 => 0x25188c38a14088062d5591100c5281605061f51e50e0e52a04a033875410f1050528f1a0060e502bca0b38a044031629408f2824e28122b840351e8041438a048885a0d410f2871628f167d10a5
  | 5, 0, 3 => 0x2220b0c14a0808f286947b42838d282280ce0a5002018b1483c4146639400122006201645059a52a3ca1c3aa05908282d50821e50fa821e78a1c50a0878828a08a8f3889408f1010a28f220090e5
  | 5, 0, 4 => 0x1e2000b1ca3c4091c894001062cd2141238d355045478828a20a091cd54291260c628f28cce0e5022098316a059141671408f287cea816030e225003d0082881410f2871408f0850e282023cfa25
  | 5, 0, 5 => 0x23cc8828a0479c44754a093839aa812871a9d51e0c48e34a00101100d0788062472821e50f8a5043ca3738a8479438754a161670528122201b65024441618a3c00b1c69428f26505a8f123911a5
  | 6, 0, 0 => 0x244403182980b02830e3c6420808f28719d0f283071a61e44a0e34ed8b8f2830f8a6743c4141839879418707396023ca0b38b1808f2250fb66023c4141669800f167110a51e78a0b38298bab023c4146703ca0b1c698791187d10a6
  | 6, 0, 1 => 0xa048880631990f282ce0e6003c58e44695f0f4c50e0e6023ca4038f1808f105058a6002c71f44d5403f1e50e0a5005058e34d55f0f7a50e0e6000808f287d408f22b84146023c8885a518017022018c5560479438f187911c7d13b6
  | 6, 0, 2 => 0x1e460941c69808f22b4a1c602c8894186980b22220a0c600fc78e3e89400f062c71a52e047948071803f1e5071a5743ca0c3839808f3c5059c6003c4141ca142811e20a0b62a0478b3889808f282ce1a6563c88828298bab025019c6
  | 6, 0, 3 => 0x25018b382981011e20a1c62e3c61c4429808f2271136686ac7943829800f282471a5225090e34d587886850e0e6003c4141239488828487356004440318294021043ca1c5023c8ae287190811e5059f61f08414183980912871ab66
  | 6, 0, 4 => 0x1e98a121c698091104c18c61e441921c6987a6105090e602c889418718791100c90e604047943829879416dce0a65644a03382982811e5059c6000808f38894bab2a3ca1c6003c41416294791243911a6000809438d5479110487226
  | 6, 0, 5 => 0xa3c89328318791100060e62a04788282d8001220c61a52eac08f287d8788282c7466023c413282d9f8f287074562a3ca0b3829a18f2910e0e6003ca0938394894247073561f08a0c383995811e44fa260004794387555811e44a1a6
  | 6, 0, 6 => 0x23c994167184141638d356003c434283940021e50e0a5003ca0b1c69408f282cf8a6023ca0b6e71808f2220a3661e98a1238398791105074868e3ca0b1c6980011e2cfa252250b0c382980011e5059a5005018b38294791003071a6
  | 6, 0, 7 => 0x96fc7941c7d808f282ce246023c8942469808f2220a126863ca121c698bab0250e356863c4142439800f2838fa8504047943875a1811e50e36694fc79c1c899f8f287074961e2058e44698ba1563ca1c6000808f1051479416707466
  | 6, 0, 8 => 0x809406714000022018b41e20a091c69800f282cf8a52a3c89328318a0b3838d3561e4441e18298791284871a6045408f28718091280ce366423ca0b38298091285861c61e2018b1c699f8f105071a62eac08f3889a63f1e20a0e6
  | 6, 0, 9 => 0x23c8883c31990f105058e62eac794382980022a3ca1c51e5049c1c6987882824e0e694fc7882839a702023ca1c6003ce0e44a15f811e50e0a67e3ca1c1c69a63f1e50e0e69a0808f2871878828707286023c8942471808f167110a6
  | 6, 0, 10 => 0x788282ce0a61e44a0c3429800f220060e5643ca0b1c698091100c61a6
  | 7, 0, 0 => 0x2a3c894187053800020a0b1cd5400f105058e34c015812250e35656047911050e380863ca0c3829a8ab023c89438e00791105073b6003d3141870730f22506373829e18f2830e0ea0e00bbe023ca1c60a047912830e3cf7c3c8882839df011e44a1c14ef8791287071a7
  | 7, 0, 1 => 0x4788282ce300023c8941869a7be1e44a1c1ce0218f1838fa26010c7941838d3002eac08f287180001e5058ea4a008940630e0a6560479128705380703ca0b38398a811e4441418e0000f102c72251e44414183a33811e444132831c02b023c89c44c0253f1e50e0e6
  | 7, 0, 2 => 0x3ca0b3838d3002e04794187daa431e20a0c1ce00791283071a6011c78b383913001e444412839808f225061f14e047912831b9c7000008f1671129742047941871c0001e2018b1ca0003f1e20a0e500000941671aac71e44a0c1c69c0011e4461f44d0c79418707537
  | 7, 0, 3 => 0x1e444031838d380003ca1c1ca1408f225061c48eac08f2250e36700ac79128705300aa3ca0b1c7dab3e1e44e0e44e007941638fa260002a831670728000fc08f28714791103072234e3c894187074670004794167053011e449941871c888283071a6ae3c888284871a7
  | 7, 0, 4 => 0x565408f2250e3800004788282d400f225071f76c04791187110a7000079416705280000488806316cc31e5060e3ee007912830f8a6225061c1c69ab8f225091c1c69c791105091c1ce847912830e0a71e22c141870738096fc7943839abab023c89438e015811e444146
  | 7, 0, 5 => 0x7db282ce280003ed14383940007e3ca0e3eb0c788283071a71e44f14187053b81e20a0b3839dc0f225060e34e00a811e5059c61e44414187053b21e44a0c1c69d90f2220a0c1ce0000f1638fa2500007941638d280560489406718000282c71f6aa0238f105058e6
  | 7, 0, 6 => 0x1011e50e2811e444141829c0111838fa26ac00414167073560044a0c1c69ab001e44a121c698788282ce0e34e00791383913b6003c88828487300023c89438d980001e2c722a4a3c888287073b70000094062ce2811e44a0c38b1c08f2220a0c34e00791187110a6
  | 7, 0, 7 => 0x244a03187053804204794167180007e3ce0e44a8408f225061f70001f943839aa801e4418c1c69803f1e20a1c1cc047913c5061c70a0479110506395023c88c3889c08f225061c34e0000fb85058e5000059c1c89aab21e44a0c3839c00f102ce0e44c00791183911a6
  | 7, 0, 8 => 0x703c41416398000023ca0b3ea00791105060a6
  | 8, 0, 0 => 0x791283071a600008941838fb560000791287073b6011c791105060e7000008f2220a0c6000218f105060e6016618f2830e0e700007912830e0a60000794062ce0e60000791ba50e0e6000000f282c71f50002a8f282ce0e60001f0f227072260000794167072260154791283071f70001f1128707356
  | 8, 0, 1 => 0x3c888187072270044414187073571e44414187071a8015218f2830e0e700021be1e50e0e6000079118391526000003f1e50e0e50000091280c61c60000791b65061c6703c8882830e0e8005408f225061c7000000f1670722500021811e5061c600000141670735500007911838fa260000788282ce0e6
  | 8, 0, 2 => 0x10c7882830e0e700e07912830e0e7000079110307226000088828307356003c888283071a7000238f282ce0e600000011e5059c500e0791105060e7000008f225061f6000218f283071f6008408f225061c7000079416707356000000f105058e500015811e44a1c60000791b85060e6000088c38391356
  | 8, 0, 3 => 0x3c8941838fa270002a910630e0e600047912830e0a7003c894187071a7011c79118707227000008f2230e2260000791100c60e600000912830e3560004791105061c7
  | 9, 0, 0 => 0x791187072260044a0c3839ab0f2220a0c3839c791280c61c1ce0000f282ce0e5003c8941838fb551e44a0c3839c7912830e0e44f1c7912830e0e700047912830e300863ca0c383987912830e0e6ae00791105060e6
  | 10, 0, 0 => 0x7912830e0e6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 53
  | 8 => 60
  | 9 => 53
  | 10 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xccccffc38dfff1b1bffffe4f1cc943939fffffffffffffffff3333e40004940000ccccf900012500003ffffe4f1cc943939fffff93c73250e4e7ffffe4f1cc943939
  | 0, 1 => 0xfffff908112502022aaaaa4d18c943131ffffffffff250e4e7c3c3c0f007e1ff00f000f03c00000000000001b0e336bc6c6f333f03c72000e4e73333ff0e37ffc6c6
  | 0, 2 => 0xffffffffff250e4e73333ff0e37ffc6c6ffffff3ff7e77efef3333ff0027fe0404ccccf900012500003cfcfc0f1cfe1ff39ff00fffffe00000033333ff0e349e00c6
  | 0, 3 => 0x333331fc7a398f4f73333ff0e37ffc6c6000006c38cdaf1b1b3333380e1719c2c2111106cb9cdaf3b38cccc00f1c8003939fcccf93c012500003ffffff2e77ffcece
  | 0, 4 => 0xffffffcb9d278233bfccffffff8003939ff33f93c10000e4200000030020620404fffff93c73250e4e4cccc00ffd801fbfbfffffffc7bff8f4f7bbbbe4d18c943131
  | 0, 5 => 0xfffff9c8193d83033f3f3e4f007f5ff00ccccf90001fd718000000000e1001c2c2fffff93c73fd7fce7fc03fffff80a00c6000006c38cdaf1b1800001b0fbb6bf7f7
  | 0, 6 => 0xcccccec38ddef1b1800001b0e300a00c6000006f7eedafdfdf3333e40004940000f000f03c62000c4c7ffffe4f1cc943939ccccf90001fff1b1bffffe42047ffcece
  | 0, 7 => 0xfffff93c112502023ffffe4f047f5ff08ff00fffffe00800d400000000036bc6c6000006c3ee02803dffffffffffc9439390000000000daf1b1bffffff2e77ffcece
  | 0, 8 => 0xffffff0b95e772b28000000d188003131000000c06a188d4d7c3c3c0f007e1fff3ffffffffff2502023fc03fffff8003131ccccf90001fd71803c3c3c0f007ebffc6
  | 0, 9 => 0xffffffff9dfffff3bfffffff1effe3d3dffffff3ff7e77efeffffffffe77ffcecefffffffc19ff83033fffffcfe579dcaca00000003e6007cfcc00001b0e300a00c6
  | 0, 10 => 0xfffffffc7bffffcf7fffffcfe57fdffcaffffffc819ff83033ffffffffff9dcaca0000000000188d4d40000000e1001c2c2ffffff3ff7ff7ffec000000000001f3f3
  | 0, 11 => 0xfcfcf93c01fd7fc033333fc0e179dc2c2eeeef93463250c4c7f333e4f004940000ffffffffffff830333333ff0e34940000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1e0003c3fc003d2f47a408f0ffffffff3e1fffc3c3ffffffcf87fff0f000000000000000003ffffffff87fff0f0ffffab72e16fdc3c00000003078000f0f
  | 0, 1 => 0xffff0002000040202aaaaadc385be7070ff00fffffe9023c3fc3c3d2f407e1ff00f000f4bd009020000000152347a408f0ff000f4bd1e9023c3fffffffcf87fff0f0
  | 0, 2 => 0xfffffffffffffc3c0000152347a408f0fffffef73e1effc3c00003ff8107fe2020ffffab72e16fdc3c3c3c3d2f47fe1ff0fff00fffffe9020000000000007800000f
  | 0, 3 => 0x31ec5e398bcbc0003ffb57ffeaf2f000000001e0003c3fffff384e8719d0d00000000c1e0003c3c0000003078000f0fffffffffe1fffc3c3fffc000878010f8f
  | 0, 4 => 0xffff00021e004023ffc03fffffa408f0fff00f4bf009023c000000423078400f0ffffff4bf1e9063e3ffffc007ef801dfdffffffff2e1ffdc3c3ffffffcf87fff0f0
  | 0, 5 => 0xffff108e1e1043e3fffffffff87fffff0fffffff3e1fffc3c00000003478008f0fffffffffe1fffffc3fc03fffffa40800f00000b40e16f9c1c000002d03fdbe7f7f
  | 0, 6 => 0xffffde9fbfd677f7c000000007800000f0000fffdffffbfdffffffd2cc02418080f000f4bd1e9023c3ffffc003878010f8f00000000000003c3ffffc000800010f8f
  | 0, 7 => 0xfffff4bf009060203ffffd2fc07e1ff80ff00fffffe91a00bc0000000000000f0f00000b40fe07801fffffffffffa418f8f00000000016f9c1c3ffffffcf87fff0f0
  | 0, 8 => 0xffffce13a1c6743400000003078000f0f000001405e298bcbfc3c3d2f407e1ff5ffffffffffe9060203fc03fffffa408f0ffffff4b301f87c203c3c3d2f407e1ff0f
  | 0, 9 => 0xffffffffe1fffffc3ffffffff87fff0f0ffffffffe1fffc3c3ffffffff87fff0f0ffffffff41ffe8283fffffafe8759d0d000000000be0017d7c00002d03801e0070
  | 0, 10 => 0xffffffffe1fffffc3fffffafe87f9ffd0ffffffe241ffc8283ffffffffff59d0d00000000000298bcbffffc004e8001d0d0ffffffffe1fffffc00000000000005f5f
  | 0, 11 => 0xf0f0f4bd01f87fc03ffff384e8719d0d0aaaaab70e16f9c1c3c003d2f402408000ffffffffffffe8283ffffffcf82418080
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 66 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 66 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 94 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 94 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 94 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 94 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 3 => 8
  | 4 => 50
  | 5 => 388
  | 6 => 1468
  | 7 => 1672
  | 8 => 495
  | 9 => 26
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xf7cd821ff4d3b926acd2fe90853d794417dc427015b22ded14ceb490017d58cc
  | 4, 0 => 0xfae1e408fa083692f6a85638ec86b1d2e5028c13dcfd383ada621613d330d0a8d104ca1bc9184311c5036077c29b4671c27647e6b181b0eab03fff65a71eb4a9a5c8a46ea39c9de1a1ff03b39d7c02ff9d524d1792503b408c97c4557fbac7727e715a087d90b2ef7d7e5c5f6608c13b5fac07215cb23e2856a6800c5444ba4b5046ebd84bd109b64b79a16a493c9b4d47acf845479fd8ce46c7acb140f657753bcde7b938f2d2e12fe6ba232aa14f012877735518daf2ec18b5091717818d8e12ba2bc201539c3c
  | 5, 0 => 0x2878403c2856abeb279996cb272810112597ce98255f2d1323c5504c239840702333268622d5faa821e7d08c1fe6d6911fbd74c31f98e9ee1f1ef9a81f1d27991e21f3491e1fce651d6ce3611d5ba87f1b8fd2241b2fa1f21b11ca801b0b800a1ad058de196035ec180caec818024f3a17469ef1170cd8e916473a35161a827214879cc313875a4b12efcdff122862ab121c975f10b1ec64109209ef0fd1051c0fcba9510f5584df0efa22030e6398160e4f00670e43b5a10da729700cf9ba9a0c6e6d6b0b9ae9df0b9a9ed30b7b22e30b50b4960b296cf309b08d9908b23b5807ee751407359cc5063e7528055a88010395ecd5031ab9ca01a86ee2013a4dda
  | 5, 1 => 0x4e921b6f4d1d35c64d1040734c2cc7164af91bf54ac4a8184a7ca05f4a095f694a00c08948b1180448ab33ef47d7dae347a7bce3475b102d4739d74f46ce75c246065bc645fa96f045caaba6454d43f64532b6fe450cbbdf44dbbd3c4429428241fd3bf5412a7d7e3f9b7db73f3159243f1e846b3eedafc23ee3bcf73e560d2a3de4252f3b0f55aa39e10a0339a1e8a439747066393be98338e34f1d380bcaa13775e2173761208d365d1f22348ed84e34239440340ecad433dbbb4c3254a38631953503318e88d02f9d1b5f2f2b94a52ef53fd72eb9d7fd2dbab3962d1d157e2cd978c22cd84a142bf762cc2bf139612a89f5c62a54cce829eb55202894cb1b
  | 5, 2 => 0x72f0091772e60d71729639fb7286d90c7227097a7215010571c08cea7196a233711b5b817076ebb17061a9da705ad27f6ff49ede6f6c1f4c6d9ae16d6d181df26d1130956c9fd1f86b7105c16b43904a6a462f3b692601f7681efeb1675ef9cb66d06dda66447404645774016310d9cb62c0690a61e7977b618e1b5360d2e3745e89e99a5daf231e5c5912e35c1d9dc95aaf2c285a7be7c85a3897bb5a2d0c5659d7f4e1599798d7597b665a58ea5cc95894b045588f722856a7ebeb564098e755b3be2e5414925a52de6fc15298c8bb5263d2215253cf2251d4704d5174d3e1510a806f50f04e1150e525e75073b6dd505991d3500ce15e4fbc7e4e4ec44784
  | 5, 3 => 0xa4cdd885a42968b5a368c23ba3172047a2b0806ba2a5998da0892adea07993009f8df68e9ed75e139bd17bb59b92fa889b2786499aa78011999f7cc598d931fb9879a1c497e57cbf97c53f2596b1670596ad2b6e9410bb22938da6af932401b5910b475c8f8784e18f2606aa8e88f3258e7333d68e4d672a8e33041d8d1889ea8ca564868bc394d48b333a7389c13f1d87e9fca08795389086064c268578df5784a4656b8467e5d88462cd2e83bc2ae4837a13d5830a5fec82cf89c782ca4baa8190245780261cbf7f7e9c457e8f9b957e1d950e7ccf4c097cbd460b7bd91a817b93ceec7b5255d27acdb4367a58517079ad13f476e529bb7624a70673c2a8c0
  | 5, 4 => 0xd34998dad250a6bed203ee82d1f0768cd1be2263d0891008cf45778ccd51f9c9cab46c82ca7fc8c3ca4d222ac7fedb7dc6e61db7c627e3bcc6198e76c5cdd40ac432b911c42a8be9c32f4205c2a62f85c283e817c09f93b2c08a455bc07a28f8c072b376c04a4159bf91cc2ebe245f28bcba4400bc93acddbc459550bc2f347dbc233f4dbbd76befbbd4b6fabbae961aba45588fb9a0d540b93237fab870fa56b860fa56b7a5a125b753636cb6a96e00b68917b4b68206cbb45b19b2b3c0a6cbb3af8eb8b358266cb2558cd3b172527dafe7d058af6a41daae47f92cab6c46cfaab02024aa809d27aa794442a9e1a397a8188321a7c91500a6f951e2a4fbddaf
  | 5, 5 => 0xfdc1a65afcfeca3efa989abbfa20dc85f980510ef926fbbef8b5dd7bf84cd585f7e9e1ddf7dd08edf7cd2922f7bcc643f618df3bf537334ff4ab7235f479538ff46bac3ff421eb43f3882eaff2c213f9f2c185e9f21d57f1f0957f5ceffddbd3efb94b07ef6ff68aee7d33daee36b6b1edd1d546ec432aabe9dbe4cce714458de6b35d86e6adc9f7e4c5f13fe481c36ae39a4d5ce239b946e191a724e1543deee11a61bae070c080e068b6a4df857342df559fb5df4ce3b7de5a6b65dc848900dbd80c53dad131adda5da8c0da3634b2d9e2e1a8d8ac7674d88f03fcd8653210d7c81e8bd5b2d365d578781fd54e70ead4e13a7cd3fcf6cdd386ccd8d3834d74
  | 5, 6 => 0xff899853ff6c0889ff5d9679fe3245c7
  | 6, 0 => 0x9b109ba09b08d9909aaf7d80989e6ae096e984609233dff08fd666608e2db5008de489108d5415a08c81b9308be731d08b9f73308b063360810032107d9896007d3dbdb07c9c92a07a87810079aeee407466ed706cb5ce106a81e020676cee605d71b33058e23200587e000052d2a6804e284c304dc5b5804daa53d04a77ba904a7689604a33295049c36580472a38604632752043b8d0c040014dc03fe10b503f6221103c7f616037517bd032ffb1002a00b92028c50ef023edfcc0202f80d0202eb1401eb4df701a6f843017a53e10161fe310155168d013cfa1e013ae88d011b3bf00112891b00e4ce9d0099cdde008f0730007c2f2e00710e9a001521f3
  | 6, 1 => 0x12b71d2612a4ea5212797f591270eb90122997691212da8d11ca53da11c06f7111a91cd311a04af610e9e77b10c9063010c7488a106d46e5105ad63a105661a4102deb61101fb35c101387b50f426f840f03d6920efd143c0efd00f80ea18b310ea0d27a0e9b932d0e34da7a0e1713c20e0506460de64f160ddacad40dc533670da6030b0da4fe8f0d9af9740d9a4ac60d716b090d2a9a5b0cfab3df0cf4ab2a0ce2c8b70cd4c4340caebfee0cab1c420ca1f6ae0c54feda0c3791890c17af140b732acf0b6825a40b5eff150b337fa40b29ac780b1a007b0ae8182d0a75f0210a72a72d0a5fa9100a4264600a34e08f0a06aab209d90ddf09d419f909c437d4
  | 6, 2 => 0x1c26f77d1c16976c1bc033cf1b9f15d21b87f7011b17ee781b0788cc1ab17dba1aa86d211a7d03ed1a66dd341a5a78b11a4daf711a3eec0c1a01777319fd236619eabef119c3a55a19a58ee3194320e41927633e1909f3b318f9ac5a18d5653b18ae7135187c6031187490dd18493f081821a8e4180551d717e9817617df234517c8f3ee17c0f94917b75e8a176351e916cfd0ae16a7c57716a4570e16685ae416514d8816432b46162c57c515f3118915b97a6e15a0e002156e0eb9151a580f14beeabf14b2448214a3ca211474ef7b1458836e1447f3201420e54d141b33a813c8d199137f1892136baa3813514a14134475aa1337f046132f7b2a1305d692
  | 6, 3 => 0x26c8b2ba26c5dee726b5ea1326a3b287269b814826962afd26488bb9263e7a232587ef7d24fc0984249afb74246aec7223c98af823bf8ec2239c4eb4236bc80b2361d5402336f55f2305140b22fc700422cb5eb422a7c8fb22a785ef225dfd4521ee438521a5b1f32186467f2150f21b210102ed20c79cdb20b8116220a9f41b20885980200aa6191ff28cf71fed07a11fed060a1fe96d3b1f8d73941f69d7381f5e46b31f2496ee1f0c12531eb5f1b21eb2ae9f1e851ff11e7822ad1e777e411e6e32981e52a5521e4efb6d1e11aba71e06914d1dfcc1e31df90cf51df611d51d8404721cf56d201ca8ccff1c6af2991c6093361c4c1c201c4b77b41c3a86b7
  | 6, 4 => 0x300db1c52fe1d1632fc99a192f6ad9c42f6803ea2f5894552eb591be2dfb90632de6cd212dda34c82dcaa17d2d8baf5e2d4c99f82d299e852d1b6dea2d183bb92cff8e182cf584f02c9767382c79b94e2c547fa52c225dae2b9e9af02b77d3a02b7046f82b6e08372b2b98e92b0d08942af765912ae9884e2ae7129f2ad4a7602aca80a62ab708b02a732ef22a626d192a2372e82a08ac0529d610fe29cb5c3f29c532d429a2185b29a213cf29904012296139af291bd2cf29196a5128cb5f0428bfe496289656cc28749246286b20c5285def39284d80ff2828c65b281e360127df0d8827ab49162795b588275d4113273aabb32737e56e270f96e726da2ac7
  | 6, 5 => 0x38f378ed3866c6fb38123900380e25dc37f8e3ca37ce508337a89f1537a5f836376e5e58375162bb374869d9371b7daf36ea848c36db4df636ce84b636a946ed3687bd1f364c5f2b36388217360f0aba35e6728235a572f9359d2ea1357e821835476d3734b0c9a334aff2b234afc17634a206ff34a17025347d3de2343b5ac9342fc19b33fb9c1233ecb85e33ebe33c33e208f533db844c3375b2553369a775334db48033302dca33221f5a32edda1232d00c9a329a7276326988f63262d1c1321abb0d31e2c44731d5c86631c73db231946c693175965531516d99313c911330dc705830c0787730b77d15308e334530876ba93041e4c8303d82693021ba95
  | 6, 6 => 0x441407de43da3efa43cfd02243ada3c2437dfa66434fc9ea4335d2fb432fa781430801e342fcd9ab42e0b55242afb6af428fc2fd425c826642245af8420bf65b41e2f0be41ae36c6419e2b6b41817bd441749c37415f4f7441520b59412986154121eb9d410dff8c4108e6d84106729840cabd6940ad30e3408bb570406d88fe401fb1ec4005cee73fb302893f883e643f5a8b863f5575473f30a0233ef9c4413eee09203eafc8fd3e82cca23e68350f3e4fe3bf3e3210213dfc02803d6875123d4c24c63d38ee723ce2a0f43cc06b0f3cbfbf7e3cb377463ca55b373c5fd7bd3c30b6013bcc4b8e3bc8958f3bbf824e3b4d6be83b03dfb23ad38b083ad01578
  | 6, 7 => 0x4e04647a4de6e1ce4de42e9d4de0dad14dd3b4cd4dabfca64da3c7e04d76225e4d6e00084d41d57a4cd9760a4c6614e24c4ef2344be08b754bc728b64bc266524bbfeff04bbf82f94bb119e94b7890e04b6525b14b360dcb4b005e3f4ae439e64abf881e4aa129974a27df8c4a1ccab44a04bcb34a00927849cec6d54992da1d49712eab496dda954946ebd54901556648bff97348b209f148925d1e486f0b70480b276047b5b695477fe2ec4751f69946f8e82946c18194469c039246884cd046865136467041bc466fa5e64609f94345f3ed8845b07457456a7b74456a765d454f67e4451f2be944fe5c494495fa1d4479c58e4468116a445a4cab444b6da0
  | 6, 8 => 0x57eacdfc5777cd5057563f28574abd74573a679a5714524457078a9a56f0430556ede09e568872c05676cdf25669e977565bb8dc565a02f3560a314c55f671ac55f2fc1c55b3be2e5558c80354dab1e554b2563554adf5b35472ab0a5468d7de542787be538326e45368aa45531972b4531839455317af2b531467f752e213ce52d1304e52cfa49d52c30cb252955aa252929f505289ed705285fc595281ef2652423db7522aef0452146e1251d24b6951d08f0a5178ebdf51715f29514a70695136f68c50e8472450c0ccfa50a45e885083653b50387eee50225e1e4ffe8de84fe749684fc36beb4f840ab24f36e3064ec70b664ec447844e91e2884e4a8071
  | 6, 9 => 0x6264fc5a6259591f62491f19623b7fd9623a82bb621490a161ff1acb61da81d361cdb89361c759ce61b5cb6961b0bb9960ec632b60d4afb160cf928260c88ad1609c10566094627d604deafe602a5c3f600b582e600b04d1600654245fa1b2065f4319d05f2a50a45ee00b685eb1e1df5e6a9b1d5e2930e35e039bf65deaba3e5de463f95dca7a0f5d9908f35d91a2fd5d8dde125d4271be5d021f305cfa4e745cf7e1d95c59c8585c57d8915c0070455bae9c145b9f86975b669db65affe8a95ac98a315ac90cc75aa516dd5a8e4a755a8980ed5a845f525a7850465a74197d5a687e195a2dc1cb59e3eca5599a01a058b4794d58901a31582d42945802127c
  | 6, 10 => 0x6ecc3c7e6ec71ae36e0bc3096dc898516d9ae16d6d3b8ae06d2c4f596cdb7a1a6ca686ea6c713c706c59dd306c33c7d36be910486be6f4616bd54fb16b7105c16b4e795e6b414c1a6b2d6eeb6afd6ad46aed36926addfb0b6a7d240b6a3a3a2369cae5d469904ec9698871936949d17f6944ff34692272d16918d2dc68efe7bf68c21a60689043f0683a1607681d9edc67e9871e67e5b127675723886726bbef6705c84366af91e56607208a65fb224d65a3596f659994b2659527916588456a6545f6526538064c650e648a64fbd8f564de413864d867a164b94b1364a05ba864972cde6489d42764838b586400ccdf63e7988763bc2f5363781cef62f80038
  | 6, 11 => 0x7914568c78fbbb7d78cd1e4478708ef1783d8c7a78110034780e8e4f77d901eb77d10c1d77a098aa7782f6d9775f4f047735e63c76d2f092769a772d768a25d07667aa1576223aa375a745f675a50590759fff3375023ebc74f1fccb74e3cc3074da413074af725e747599bf7471e7d0741fc599740b0c4b73f6341673ede40b73ea78f573d43b7473c75215732f399872b92d3572ae7dcc7248949b7222a13671fb8fb471cdde14719c81717196a233718ec596717ac0c4715284ca714d5613714056a9711761a670e72fe470b0772370a72556704da3b670188d777001a74e6fee764f6fe935bb6f8e67906f5aa81c6f3935cb6f14501c6f08f24f6eda269c
  | 6, 12 => 0x810d7be980e16c7380c998b680c34c4280c16c7380ad89be8098dd0d80850b8680601227804409218041110e7fe86fd57fc83b9e7fb6c1bd7fa213347f9cd7d37f79a5ba7f3e405d7f2b0de47edf15f77eab3c7f7e9405637e6b2ea97e1afcd77e1ae6dc7dc91e4d7db93c667da383c77d79e7507d760ca77d1ced507cf647b97cbcc8a87ca8d2db7ca540a67c7fa4007c7168567c65c8867c6395087c2cb1d47c2867647c1cda5b7bbbd31a7bab4ae47b6977807b62aada7b59fc887b43ce127b0669187af0e6c37aca70197a98c0657a8bf7257a666c3c7a3dddde7a1b9bbe79b8c802799030f9798df7d27988b1e3796d7ecc7960e5fb793159e1791cf361
  | 6, 13 => 0x8c4297358c1ee6e48c1d77368bb462ad8ba2ccd18b71a8f18b6c7da68b30d8868b2bf3908b2885a78b1d5ae28ad47f048ad42a648ab47faa8aa2256289fe8ee389fc87c789ea018789b0bea58977ba638911007d88b4a3618898d330882dbd1b882d3486882c496a878f0f25874b554b86fd7eaa86ad0c2086a11979864cb75b85f2a2ac85ed9c8b85e4201f85aecf43851efa1e850ad0b384ef2ba084825c46846cb82384689b4d846718ac84495e9d842bf14c840c0ed783dded3e83ceb1b7839f483d8368f912833043d68305f29982cdf4ad82700fae8268aa7f824180c581fb0a7581ee352781ecdc3c81d6358881c9619581c94e82817e46718157fa6a
  | 6, 14 => 0x97917b1497257db39710b03e96f8a24596ad2b6e96477078963688b1960c0a1395d8022d95c0813a959a876d959938989593117f95621f02954342c994ee68f494ce318394b5a552948560789483cc9f9431b47e940af72f93eac388937fd8b69360db799325a0b892645ee3924080cc91fd75be91f1832991cd09b09161a0229138e70d90ee0e6f9035fbcf90252560901ba35e8fd259028fca31a68fbc8f668f4ed9df8f1a7b1b8f191aba8f12f14f8ed206608ecb02bf8e98b6d18e8ed4c08e71490f8e33041d8e1afb1d8df8b59f8da73cd08d7684d68d6e3b188d6b7b3f8d32d9ba8d227eb28d0085918cb34a828c703cb78c6a9d408c4ce3318c472d49
  | 6, 15 => 0xa340e494a2e8c02da2c9265ea2a5998da29e3ff4a28816e1a27c167ba2287497a21ac5d7a2159ff1a1cf4597a152f568a1158950a10706c3a0c3ad99a0ad58d1a0524efca01630219ff1ce109fdfdf129f94ffa89f034bbf9ec129149ea1fd1b9e69f7af9e504ef29e0f8ea79dee37069ddf7d289d5101949d3a333b9d13f6189d0fc2e09cf39b089cf341fd9cb929e69cb5a25c9bd17bb59bbb31a39bb8025b9b501c519af3fffd9ac5a1ca9ac32da19ab8d88a9aa8df399a6127019a4405609a1a3d26997aa642995abf4c994f299e9946782399408e549938d04798e5249098d4fa7e98ac7125988cd1fd9874d953986194e09815005c980371d397e3dcf1
  | 6, 16 => 0xaff42df7afdae468af9a57f9af464bf0aea1f22eae4d8ff0ae0e3d28adf87679add6ed33adb5c7b4ad9d7addad9be0d5ad81aaacad7c182dad3ff845ad20ca25aceb8005acba3611ac9666c2ac5e91a0ac1bf29fac0d332aabbb0472ab421443ab3e8a02aae86340aae239d5aad4f685aad3ffd1aac4c44aaa9b0271aa97a6bfaa7ee2a3aa794442aa6f23d6aa50b8bba9b1bb64a9aff5c1a99499c3a985fe5aa97919dfa96cb024a96ae944a945cd5ca92f500aa87cff34a869e623a831e22ca7b59d0aa6c0735da6b225fea5cea86ea5c77e09a585e30fa53b192fa5088db8a4bf30e0a478b760a4408e35a3c4e110a39eacb6a392fab3a3919570a353a0e5
  | 6, 17 => 0xbb437026bb2a32bebaf4e18fbad51515ba509c95ba35ec57ba308184ba265b4ab9af999db93a53c8b9008a24b8c3fab8b8c3bfaeb8a8c51ab8a55756b884eee7b8794ef5b85344c2b84736b4b8195202b80fff05b802b996b7fdceb8b7cabc4fb7965c76b7767a01b7251ebcb706316db6ebff7ab6a576c2b665c816b611e989b60903e2b5d3b2e1b5ac8273b59f6569b588ace7b56ecddab566ec04b5437cd9b5341eecb50f5886b4cd6333b49f5d0db49b6c4fb499eb56b4593578b44333b8b442e8acb39807b9b2c4753bb29ee9eab258d772b24d1801b24b9708b22f1325b1d01212b1cf6f56b1ac1509b1847a1bb15cca42b0c8048bb096beedb0114f98
  | 6, 18 => 0xc9843634c9803c74c931c02ac92b564fc90eb5bac8dca6e7c8948f33c862dee9c83056adc8161748c7a0338ac76e0dcac6bb6b29c67d52c7c66a4af7c6167b86c603f258c5f60b25c5e5f354c5cdd40ac5718311c561a714c5496200c4eed8c9c45527a6c3fbdd2fc3d7ebcbc3cb228bc3bcd093c3ba1459c315d374c2f86623c2d899a9c2d883aec2c7ab7fc295895ac1ab2947c188ac84c12e3b96c0c32a51c08a455bc057e18ac01292b4c00898f2bf79fe95bf601e58bf39f4d8beef840ebee6715cbe9a5dfabe7a763abe6c8e00be06075abdb11336bda9289ebd770889bd65c5a1bd60b08fbcbf2e5bbc5e357cbc03a39abbf8589bbbeda932bb9c79a4
  | 6, 19 => 0xd53687b7d52a272cd50a3addd4a6519ad49faca5d499833ad3bcba26d3740f37d34c7192d33c38a6d30bfe7cd2dd198bd2d76c06d274b3c7d20c32b5d1d8c312d1be2263d18e6163d14c888fd1037e98d0bdf800d07b36d4d066637dd05ad471d0453709d0439685d03b5575d02a6ac7d000c52ccf921bd6cf756168cf5d96d6ceca92f8ce9f4138ce59fd15ce401871ce0776eccdf2552ecdc7d6ddcd51f9c9cd08b74bccd19e6fcc5d37a1cc559f59cc3cf5b2cc37c49bcc312bc2cc309a36cc0d2013cbdb705fcba7477ccb7fbf59cb08c7bacb0879e8cae83253cabaf3a3ca922741ca5d3457c9e55822c9d5bdc4c9d53e7ec9a8085cc9a130f8c99fe13b
  | 6, 20 => 0xe66a0dffe61b7ea3e59e806ee57fc000e50dbf6de40cf966e3dbaec2e3b79f83e35f268fe3502c20e2e37e7ae299eab2e28953dce27fb9bae2542b84e20b0486e20595d1e1c54704e1a7e739e18b98f6e160acfde13e3142e0a19041e07cc942e00e8c63e00db2b9df994077df4b834bdf1ec3d3deae2b39de826e2fde7589b4de675919de331a2bddc19caeddaa7467dd9afbdadd372227dd02767bdcd2a0fbdc63d091dc58d2d9dba12dc2db961bebdaec5ffbdac76722da3d7edcda37ca04d9ac05c6d97afc07d8d3f9dad8bffb3ad85e5905d80a2e25d7d178e9d778e5fcd71b3f3fd7108fd6d7000f0bd6d7af99d6c06ff2d662fd6fd5af681dd581c29b
  | 6, 21 => 0xf5683a0ff5503a70f537ef96f4980dd9f45b715bf3b0ebe9f36bc961f311bf75f30b2cc2f309967af2fbd42ef2dd78e2f2533329f2326047f20ffb81f18523a0f18490bcf177d2e3f15961ddf15545bef0cdf146f0ccaf4af004dedbeff224a4eff15164ef610ae6ef490576ef325c2cef0fd1d3eebed2d8ee8508c3ee3f803feda534efed43a689ec89d6aaec36f037ec167406ebea93d9eaa84a31ea64f95cea0e891aea042ab8e9e60bcbe990db0ee990846ae98d657ee941b5d6e91b2173e9132985e8bc2713e87c43a4e8776400e7d9a2fde7c6ce44e7b369a3e77eb4fae74f07dfe74eba0de6fe5703e6fa07dde6f36188e6dee6f3e68c6f08e66e2097
  | 6, 22 => 0xffe4a228ffe41834ffa5972aff8e9716ff836ee8ff3da31cff2e6795fee8e2c0fee12b1cfede90cffec7d84dfe734a52fe4a6511fe2e2ffffe1f5f10fde7026ffdd87fe2fdb9bcc3fcbcdc33fcba1f91fc8139fcfc40e2ccfb8af132fb4ea905faf9ee4efaacacebfaa47653fa989abbfa231271fa1d1dbaf9e13bfff9a554d3f9a189ecf99897eaf9987058f99246edf98a3fbdf988a834f980510ef95e799df928d42bf901dbacf8b52b37f8a00d26f86d0aaff84fb4f7f7f5da74f7f4d5f8f7c9bb72f7c4dfcff76c915df74c8a0af732a020f6f4f31af683a9b5f651b8d8f64304d3f62aab6bf5bddb50f5bbeb1b
  | 7, 0 => 0x7f4b52307b89345078855410786afdb07609fd40703832f06fdfb1d0699a469067dc38c0672c3e8062730cb05eabb9705aa6909059ffcd005717a680563ee9c055fec73052c6333051087e70502b1c90488b77604775043045ae7d1041c8a42040ee78f040b6e0603fe5f7803f8197003db2f1f03b5808703b000b70336944e0331cac6032ca92b03199a140311c4490301412202d02f2d02c8dec702c3490602c2fb3402b0dc86028c367e02736505024507a702253f140214de4a0212bbb901f8c22801c8b46401a6f84301a4342d018fbfca01753c12016b260701517efe010b819000fe5a1500fd20bf00d58c6d009c839a008d7bba00604a62005701db
  | 7, 1 => 0xdee402b0de27b1a0de050250db6ae630da6030b0d868b110d84a8420d8449550d80b17a0d6773300d5b5e310d4180e80d3e877b0d0f7bc70d06365d0cfdf2310cdf040e0cd4c4340cba933c0c9c4e4a0c6f8ca00c325fc90c18bdf80be9eca30bcf84040ba04a110b9ce2960b992cda0b9552ba0b7228210b6e44390b0d46330ad3b3c10a82b9610a5db90d0a488c3b0a38ebc80a3643350a3159330a27eba90a0ce86109bde61609b08d9909a6a62f09a5801e099a7b4409503ad5093dc931093c1f1708eb11d108e904bb08e7a39808d2a61808cdc9ff08bd47b108b0633608ad809208aa557f08a2329b088b9c3708866957085a866f0809a08b07fe17d1
  | 7, 2 => 0x15e3d4b915665d4415557d26154ed0c31541ec721502270914f979f214d5d10514a0fd24149fd2de148f3e3a1474d26e141ffaf21410bf6b13c3f61e1395806b137cb4c9133723d7133590ff131d0f0413185e1512f3ed4312dc1a0212b71d2612add8ca12a6e14712863df5128628ed1255bc831251d1ed1230bb6c12238fbb121e9cbe11d1bc5511c64d4811b8c78311ae63401189938f116a64391169b11a113fa3ab10ee9665108dfb0010633f90105b8436103f504510332ece1010f3ce0fcf05c80f85e8b50f4898ef0f4650ca0f4449ac0f42a8300f426f840f0dc3320eccc9520ec6d3220eb02e2c0ea36c260e7ba3c10e41de8b0e3d32890e0b2c01
  | 7, 3 => 0x1d57bc371d1a31a91d06ffd41cf2098d1ce0dc011cc80f721cc5a6891cbe09f11cb356241cad87701c9e7def1c99991f1c92c2ce1c86a8121c7c854d1c520f931c2140b91b9f47941b19d8511af0de741aa595521a700ee01a67d55c1a5aa7f61a3eec0c1a397fb21a370f6f1a2c2ae619f8581619bfab7f19b0a856198dc9d619729319196d35ae1958c0fc1946fa5f19213aaf18f5ed8f18c7802e18917f94184c4d3b183a2585182e7224182e60b8182bf8cf18211f01180d886517fc1a5217e17fa417e00e7117ce0fe5177e800b1778dcfb176f44841747ce401718532a16fbf39816e3f63b16d04de616cda5cd16c4ecbb166f10fc165c3e8716432b46
  | 7, 4 => 0x24420973240a8a3c23dff6a623aeb2f12399309c2398fe892372b9f22371f15e22c3e59722a0432c228cf76122739374226111db22471aec222faf7a2229578b2224493c2222c8432220e1c121adf2b12159134e214b5c5a212fcc9c2118d8ca210f1440210080a220d26cd220b6d8282083dc5820814bc4206584ed2050c7b8204d52282031f6b8202b40b21ff3395b1fde30151fd3febc1faef51e1f99e3a81f8912981f8534131f82049f1f72c9181f6480461f54ff031f35095a1f0fcb781ee958e41eca847c1ec8b1a91ec8714f1e835d671e6835c61e4f8fcf1e3cd31f1df5c4f81dd3c32a1daa88951d9a46a41d90ac321d8c16091d828b091d6b4868
  | 7, 5 => 0x2a967f002a71ab6e2a71985b2a5a95a02a3e98622a0b30c929ff93fd29c9709829b9d96a2980a0f1297400f82955d397294536e4293af780292d555f291b343529196a512902b1cf28ec52fa28e0f0ec28bd81c128ae23d42890b9ae287085772869098128587a74284c9da52836668c2830cf20281da14c281571372813f03e280ef3e627a2d64a2792734427872db9273c4f3c271e4bdc2717c44226efcc4226d0844c26cf480926c330b526bc137e26acabb02686e1fb26716826264057b32622312925fec84525e714cb25c5372925a5a00525a42cb62589f49d25651281254f9ebb250bdee124fe27d524d1642224d0b13d24b6ec1e2494566b245394bd
  | 7, 6 => 0x33dbbb6233c4c030338b1457337cc8dd335e17813331534333227d1a3316c1f93310127532c69f343283bae932469e98321462e2320eb55d31e3519231d5c86631a872a23174dd9f31411d093123b9bd311134f8310636633104273d30da7f2230b1a868309ff53f306e9bf630617696304163eb303758fe303247ff2ff39f242ff0c8502fd4ace72f7c7bea2ef501342ec4ef602eb036902e57191c2e56b2672e024cd92daff13f2da924992d6b904b2d0f62852d0b08af2d098b292cf0e5322cd20c9d2cb458b02c98e8d32c8637172c6407552c60eef42c4b8f102c3dc4962b8ff00f2b763e862b6a14522b1859872b133d652aec352c2ab708b02aa3544e
  | 7, 7 => 0x3a89b0d13a7ab0ba3a32b21c39da1da939965848398b1c6a396fe223395709693947e4c238de45a838dbabfc38cd6f393899c69c387cf532387aa2db38727b7f3834164a3823bc0b37f723b837d2f0da37c6110237c1649337bb3b28376573dd37566bfd374100aa371992e836db4df636b4333c36aa662236a0ff78368fd85c36726b0b36529e91364f86a9364dec41363882173613c51835e21f4f35db239335d192ad35a8cf6a3592f584357d26e3356f14df356d580f3532e67c351b3eba3512e719350e8d43350161a034ef772234d5913134c730bd348ccb0b34678be93464738834418434342e87c034185e5d3413a168340f1f383406eec433f8bf98
  | 7, 8 => 0x429048cf423aaae6422c7e0b422b182b4222f01b4203092541eec1fc41db438241a79db3418d6e694182cc344136cd1a40bd4a3540b27edc407895ba404ba3574016a68b40019c023fd9d2c23fa0ec1e3f68f8713f5575473f52cc373f3348e73f039af83ef9c4413eef14d83eded28a3ed033b73ec5d5df3e9595b03e935cf03e82cca23e7905223e76efb93e5170d53e4778cd3e4182713e3b5b583e2fd1db3e2a98cc3dde00c23ddd187d3dbb92f63d9bc36d3d967a183d680aac3d38ae153ce8b24c3ce213743cdd25d03cad289d3cabc5123c9096053c3a6aab3c026b2a3bf553763bcdea913b901c303b8227003b2447893b1abda83aa5bf973a99cd02
  | 7, 9 => 0x4e09e58e4de363084d9ef2534d677ab94d2efb144d09a7604cf75ca14cb89f0f4c89d65c4c50efaf4c270de14bfbeabe4bd85ded4bc120014bb202934b73764d4b3060ba4b2460544b15ceed4af2eae44ac30fb04a3f14194a07ce4749c58c3f496bf77248ebab6c488f3d8b486b9cc547de67bc4788396f4745281e4712418846f898cb46ee141f46bb582946b72b11468651364686036446698bcb4658d755465170ee46119f2d45f94b6d45e866bc45bd00e6459be4e14552c7fa4510fffd450622cc44f3d80d449462734479c58e44692be244637b7c4421a80f43f8662a43e0686543cb7e79436f8449435129124313e19942d94c2d42b58d4942b037e1
  | 7, 10 => 0x56d3c25556ca92c356a69e96567f370c566bc19956683642565e118d564561c3563d1d975629f485562462065617558855fdf99d55d9747255c913fe55b1c4995593c9de556919ed55627fea555432e2553eb09b5521ec2155204f8054fd044d54c43c7854b57d035495c43a54862eff54664d4e540efd8e53e76061539ce4735390ad19538a83ae5387b7a1537c49aa53756e9b536bd2a95368b9a9533ff09853275d5b53272c7c53183343529f7484529353f6527125855251e9bc520b52db51cd60d2516b48d7514eb28851122ffc5092c21f505de6e3500f45e54fd6e6984fbcfe8d4f9070714f68bd364f5a6fd74ef1c5a04ea1091f4e2e2ce84e0ed7be
  | 7, 11 => 0x5ff2de265fcd68955fc955df5fae7b465f4dc09b5edce0815eba33625eb4f0e25eb14dbb5e7bfcba5e7b8a525e46b5315e22f81d5e186b815e1717b35e153f845e017e315ddefe445dd873ed5dd1b5005db7a25f5da929e45d888e025d75ad0c5d5cf8dc5d42352f5d017f515cdf52f15cbbbabe5c8b99535c59c8585c4051925c37bd3f5c1d9dc95c1651845bf168e85bc170ea5ba069075b7fdc615b7e5b685b78f32f5b2e811c5b0b99cb5b0429155af3e0e15ac90cc75a9e7d135a7f7b6c5a785beb5a562f8b5a2cc3f459f31a5b59792ea25967b5a558ac7648588647da58832e4158558d365842a1d2584201bc57c7df8f5786fe4e574a3c075737fc86
  | 7, 12 => 0x69904ec9698f8f7768d785f268c1300568badc8d68b1f47e68adb5396822486e67ea980167c6d94a67a62199678ebb35678d93eb677c92b96742a7d36722c01366eac70966e1e60e66e0651566ae51336673126166595d0f6628ea13662841e6661f5262660e0f7a6608fa6865cd381165ba3c9e659b56586588456a6562e06e650e648a650aeefa64e3b5496457662d64320d6e63d45e74638360f5636976346319f45762f4f55762efd3bc62d8cb5d62c41b6f62ac611462a78538628673976277f1be62680ec26257e376623567bb61c7627361b0bb9961a60c306183d9d5616c44916144815f60e23c4860ab036f609540dd6049e43c601ec3da600f794c
  | 7, 13 => 0x72417a1a720220a571fcf25a71d45e0771d3a02871c312f171b1e3f771a834e7713cd90c7133c1ab70e3dc6970c6591f70c4434f70c0eff970be612170a6a0957045122f7035d6a86fad678b6f9230596f7f83196f77fa1b6f4a1c966f35c5cb6f2eb18f6f17de3c6ef4f7136ecf3bf56ebfcb176e9e54fe6e98553f6e8e3d2d6e7696f56e6696b76e09f0ed6e05b5cd6df1abd96dc26fc26db16abc6d9722a26d70ac7d6d65d35d6d28ae196d1b8ed46d02ad1c6cfd717f6c7abb5a6c7197d26c2842a76c1a120e6b984c416b80cd876b6edae06b615ccf6b43c05a6ae738c96a96de526a38ec4f6a30f65d6a30433e69ff98f669f96dc669cae70769bd09bb
  | 7, 14 => 0x7b325ff07b2320a67b1f98357b1675487acabd817ab47c8e7a946ebc7a810ceb7a666c3c7a4561c979f0d3ce79abc87179717365796641d9795d2f277952a44e7933898c792c17117901e4e87901098278ebe05e78d2b4a078c9ddb378a2dd687854aa25783a65af7805e0af7772dcd177663b7377478b117741783f77323623770af8d1770246ee76e84fff76c34fab769bd9d3769264df767020b67615951575b1012475a6ff4a7579e84875797e767550a86f751f13687510691074fde93274f1fccb74dc031974d9759b74b569ec749675cf73f6341673b1119373b0c3c17366f93673057e3072f2bd0a72d3f55872b32c5e727e079d727d885772505235
  | 7, 15 => 0x843e65c4843ad12d841ec62783d4db2283c05fee8394a9d4838d8c9d836fb0fb832a835982e0877682e013dd82d1c2ed82ca47d082b78d998297f350829002bc8281cf3482771924826fddef81c943f3819118aa817c43b38174b5f8817341b08168451381353f0b80eb2bb580dc035b80db4ead8079bf3680586b1e8055cab9804b00818040c324800cebb77fc142107fb49baf7f4922517eed2fb77eae40457ea3b1607e7211e27e12ba607dded1907dd271057dbc69487daac9397d9c64a27d5e01fc7d5312c77d4e9b737d1566bc7d13eda47cf70da37cdd5c3a7cbbb4407c55ed5f7c1c37837c0522ec7bb448557b8b084e7b71d00e7b4de0c37b3dbdea
  | 7, 16 => 0x8d3803708d32d9ba8d145d498cfeaa498ce1112b8cb5433f8c83f89b8c82f0808bf875f98be93fc38b8bc8538b7cb0118b42348b8b4063448b3969178b2f3d918adaf5068aaa1a038aa269bd8a85a9318a7a9db88a34c2ec8a0f033c89d454a189af8da28976c6448949da1a89372b89891ae4ea891721cd88c0ffa388b6d63c88b0363988a823d78888791d8856635b88524db08833b008882c496a87d2885687d0b87887b82043879cb30c87909c3b87567512871dd38d871d2c28870fa2f286d5a57e86759676866d3a0f8669e687865dfe88864345b385d58f6b85936cd1857aead48578a9188564d4d4850c1a6a84d3f22284bf38d48463ec638449779b
  | 7, 17 => 0x9621cde395ebf06295d8022d957aadff95716aa79568486d9517d5a3950fa57494d611aa94d1b7d494bebddf9492ddb2947b07d5940e413b93ecc45793cf4f1c9384ab0193670af2935d97ed9350940a934c8d399332c22592e3dc2092c348ca928e55a492646ea392645ee3923924e79238ce4392384780921287d091c36b4c91b1205b91a23e2091992f4f91903a99916c6bec916470ec914d955991387bb991248d7d911fadd990631b68905bb37c902c0601902625e89022d1e78fe175998fc57c9c8fa3c7cc8f566a808f543ef18f191aba8f166a708f11d6738e89dfda8e7a064a8e46ca478e2272098df708d58de722d38dd613028db609468d3bd321
  | 7, 18 => 0xa09d1fd1a0799300a072054b9f9d3cf39f847d389f3d183e9f2bf38e9f26eedb9f0c24059efa02b19eea4be09ed2f5449ea1fd1b9e7bfcdb9e310d989e2552779dda743d9dc2659f9da1d2b89d93a21d9d6f55689d4057b29d132a089c9628549c836e1d9c5935c29c14133a9bba094e9bb3769b9ba41e079b882f959adaaa209ac0b9899ab8455a9a899bcf9a67f3379a201cbc99ba5c9b9974f92399709f4d996ff0809937a33b9924e9049901f46598f9eacd98c6cc9598a17039989a6e7d98999b3d981d3ae398199ee9980954bf97fd494497f16bd397e4fa2d97daa60597ba4e49979cddd897671cb197495ec6972d529c965c9589964d7ec89648d2c6
  | 7, 19 => 0xabbf154fab5346daab48556baae86340aae729a5aae686e5aa7b9ca6aa6547cdaa64c118aa229dbaa97919dfa9375109a9247907a902b10ca88cec01a836e0efa82bb8c1a7f742caa7d16140a78974f5a740a997a7358e90a722d04ea6f2aeeaa6e3ac5da6d679d8a6c7a8e9a6542de1a5d51e3aa57e9260a576e8a5a548cca2a546fa14a541429aa53f8738a4e92ca5a499ace8a486f2b1a473baa0a4567540a43a0871a4333b0ba428183ba3f6f2dea3cb0a7ba3a23827a39bbf7da340e494a2e30251a2cb5c4aa2b382dfa28a2a41a2613c84a240ba31a23a90c6a2328996a1c633b6a1933ae9a14856ffa11d0016a101dc92a0ca5129a0bf5b35a0a47db2
  | 7, 20 => 0xb7491c53b727a8aab7211efcb6f7f7c7b66d64e5b66361b7b64d4868b643434db60e6fd5b5e1844eb5d76da8b5c273b9b59cf503b57d0e0db556f46fb4e4a8ddb4bff8edb43d8100b40748eeb3e51c8eb3c24a54b2eaae39b2aef48bb2680e08b258d772b244fabcb216e21fb20837f8b1cb87d8b1a8468ab18b2529b170656cb16bb96ab1596eabb158ad0fb13680afb10a5595b082b3d7b081d339b07c25b4b070e220b0606a72b0211174b01f907bb01ef9a1af1d9a68ae5ea530add3e914adc571b9ad9522c4ad91ec5ead8ace9cad84a531ad7186a6ad4fc582ad4fb26fad4c5136ad1aed5facfef7e7ace3d6e5acd17df3ac6fef8dac27b5beac0f0be6
  | 7, 21 => 0xc4454f72c43040dac3e495c9c3c03851c3afd2a5c3653885c359c793c2a56d3fc29d6816c29ab1cac25a0174c1a1f633c1438dfbc124aa0ac0e804f0c0ad9bb0c099cf49c091cb4fc0871512c06606e6c053e838bfa87832bf5c2514bf4ca0e7bf3b24e9bf294276bf10eb2cbef99761bed4a19ebebae01abe7a6327be5e3ecebe4929dbbde508e2bda1e474bd943759bd607a3abd5a7903bd055fc0bcf03cf9bcc92f26bcc37d81bcad8935bc7b5a4ebbe03a1fbbccaad0bb5f66ffbb37ea1ebb37d70bbb12305eba567ce0ba4894cfba2574d8ba00561eb8f0068bb8c9ae42b8893b2cb8249608b81703f0b7eab95db7e21652b7a54ad1b7a372a5b749d50a
  | 7, 22 => 0xd3477cacd290d1ebd273a618d26d7cadd24a5da8d23889ebd2136e84d2098388d130e37ad0818bb2cfe2360cce9afe59ce3963c3ce0385d5cdfe643acdd4be9fcdcb9a85cd43454dcd406ec8ccf8c959cc67d89bcc1411e4cc0a1f19cbdf3f38cbd71eb6cba4b9ddcb7c1764cb5012d4cb43f818cab46c82ca4dfbccca2e9058c9fdd849c96fe6b4c932f3b6c930a359c89ad6d0c895517ac8954fe3c8398b48c81312a9c8122111c806908cc7e572ffc7bad76cc7752a6bc71fc81ac705d264c70024dfc6e6a946c6e2af2dc66cede4c656544ac63d119ac62c4e4bc5e220f8c59db6f9c58aef69c56023b4c5444e52c4f3c18dc4c47551c46e2e25c4475fab
  | 7, 23 => 0xe016a831dff1a824df7e565bdef4a904dee0cbf0de7589b4de50c2b5de4dbcd2de45787adde285d6dd7303acdd7212a8dd63c825dd580b4fdd4a50d8dd2587bbdce3a4a2dc69eca7dc34631ddc0a48d8db97a3c4db9623ebdb3b1800db0b1b9adac467cddab52c46daa0c0d7da6f878bd984ba31d9812572d9752735d8d69c0bd8b20ce6d88efc25d8886972d884f3e2d871e3f2d813239dd8006828d7bbce97d77ad1c7d75e34bbd696985bd68847bdd6827ea1d5f4e3d1d5d51448d5d35e07d5d1e85ed5d0a012d5c3b7c3d5824664d5220327d4fcc97ed4af98dcd41c4caed41890d1d4060f80d3f50a7ad3d3e2c2d3b44c3bd39f475ad3743c24d35f5289
  | 7, 24 => 0xeffa4072ef2e9b0feef73570eeebd4f6eee86007eea2a775ee58be30ee12c54dedf098ededd8d84eedc61e17eda6a622ed51188bed3e43f6ed105b43ec4b3d25ec489991ebf40b96ebea93d9ebb04bbcebaa6e44eba52384eacca4d1eab44034ea9213d4ea8b3a97ea5fc173ea599808ea4107f8e9fa5532e9b130b1e9214adee8c7fbc5e8a807bde7ebecb8e7d1bbc0e79a1c4ee7851133e7647ddde72b167be6f82d98e6da59fae65a088ee62882b4e610beebe5f96bdee5bab4fce5925ea3e54da510e4c75afbe46134cce4421a0ae4135360e3ab6cafe37bd4e1e3633aa3e2542b84e19bc2c6e1974d04e1242593e0b58fc8e0a65441e04e420fe020ae87
  | 7, 25 => 0xfeca0541feb27b25fe9ebb85fd59f77efd563f8cfd46d7fefd1d0764fccfd197fc845bfdfc470c37fc2193befbc1bc8dfbbcb1d0fba99475fb8a5da7fb6b568bfb33ef6bfb2e4632fb2a38fffb0e3fb5faab5b9ffa2135b8f9df4065f9d5c01ef9987058f967a173f95b9546f8e0c8c7f7b0de04f76c915df68f2ba7f68c7876f68924aaf67bfea6f61649e1f5f41d81f581bfe3f54a0041f543536af488d54ef46ab02bf425b24bf3de57a4f3bb15f6f3a8a818f367d1f7f3424086f3223b3ff2d02965f2c5148df2ad068cf2a8dc51f2662babf24cdf0cf2448c8cf1e53391f1e4ce51f15a53caf11d88aff1175549f0749064f06554ddf061fbb4efffb46a
  | 7, 26 => 0xffea419fffc6e819ffbc9c1dff16990eff123350ff0402b5fee6828efed02f9d
  | 8, 0 => 0x140ddc3213ec0a331306c50f12d88d1712cd736511f546a6119f575f117fcfcb116979de111d5c611101c9f510af5719106971dc0f88aeee0f02347d0ed133ec0eb2ba8a0e532e160e43a0310de1f81f0db6ae630db3a33c0ce9f5680cda57470cc838990c9500f20c11c00d0c041eab0ba05b630b54aaed0b203b970b15b6280af04ea40a9f6c030a3f153309efeca509d69a7108b23b58088c92c208719fb8085dcf4707f0d02407852a5a0766c93f075d3abb06acc70d06940e5505b24c6805af3368058c8cb804be9b5d04b79f440499b2c10474ad560451cc9a0426a5410406a80e03e572760346c6ec0327c545020fff7e019bcd0d01737d88002f4827
  | 8, 1 => 0x2b7a0cc62b3933972b384c952a9b23e429ac8396295172902900b4f728a5bcb4280d857f27ed79092664b3212563fe192547379b24c4815c244d7067241a19e7240356ad23f62a9c23bebf212238b79e2205790021f40ce021d8aa1821d460ea21b44742214b274120c6561e20bd10b41eb180c41e21c84f1ddec6001da0f8bb1d9a46a41d3ebfa81c9e7def1c7f660e1c3bd1d81c1160c61c02e4e51b9b06e31b5f5bff1ab4d5741a9cd5361a51558f1a507ec01a2ecfee19959b0d196939d2194eea6e18ed5c0818b98c20186b8f5c1813b1d01800f79917c2485d17c02815179ba568161ad833155b070714c25be714b7efae147be17a14445611141724b9
  | 8, 2 => 0x48a30f48482cc71147e5621747aec13b479295b946d9577146cd9c50465f78f8452bb7f644aae8624433319843cc419643a4cbbe438a011542694ba641cd32dd41a234a6414c6349411da5b740f62fdf409f8ab4408d44063ff1a89f3f0ac68d3eca17bc3e22f7d83d41059b3cc117773c0f54cb3c05e1c63b8c25f93b6b92a33a9cdd1a3a7a29c73a4a87f93a4179283889bf72386dc6753860df7e37fc88ca37c1649337bf22d736aa6622368f6cac35db239335d7bc1835d4065c35895b04352b3a5934bd92e333833edf33227d1a327c9e7a3263f9b831c32ec3315f0dca30fa978930d47deb2fdad6522f1583e82d7c3bfb2d6782ad2cebb6082cc71000
  | 8, 3 => 0x6bf2d3266bee9c076bd02c766b3d020a69fc3c1a69904ec9690b0d3968b3dea467e36ec2679e3ab86722ad00664a2e4d6608c41365be917465508c2c6438425e6414f72b63e033f763e020e462a89ff76131850560f5b64260bf4dc96091d258608a602b604bbc7e5eec2d245e4e7aea5e471a635c0fa18f5be34c245a2dc1cb58c7da5458871ddb56cdce4e56a65876563d6c9d563a36375619d07f5514da2a53fb90b35390ad19538ed0be5310cae852f85b435287772751bfab7251529dc4509f8ca34fddd8694ef1c5a04def43ed4de98c734d90f8004d2f3c8a4cfebf194cae6cf64c50a0f34b8b4c2a4b0d46544a6cd03a494aa4fa4937a4af490e14d7
  | 8, 4 => 0x8ce73a968c53b6888c0b847c8b1d15ca8a3f96dd89cc6f6c895dd9a188c8f8608899f1fd8819d7c687a84624871dd38d868acfaf861b4d85861a5c81860042dd85db428985b3ccb18513d73f84a42b8b84689b4d836cb1a6836a9b7e83490ab083199136821d710e81a2fbbd813745fe8130b34b80e1781880803b458077f71980067e947fbb0c1d7e4db8a97e2a903d7dd7bdf57dc291237db0481d7d57e2b57a7938dc7a51c304795af53876e1ad9c76abcfae76a6ae13768bc9317673e45e74e52aef73f742fa73e927a171e3fb2171a29ed371801e44718001a070c0dce66f4bd97f6ef402f46ee55b736ea16f056e05b5cd6d42739e6cf066cb6c8cdfa2
  | 8, 5 => 0xa888922ba84f9619a7787976a690c6e1a5ef21d7a5c5513da588ba45a4ef5610a4c9dd97a4803b4ba451de4ea42bad50a3d3d878a3ac4ce7a304b735a240ba31a203df1fa1232981a05927dda0506e979df24a1a9deb9d439da1d2b89d717a869cee05e09ccdfc249c4ff64e9bea8a5f9be30e699bca85189b0e75849b0132a19a8d182a99ba5c9b99661cd8991cda3d98a7fe4397a2ad8897941ecf9790a9e0966e67f095f9626495ed985c95a9b4629492ddb29452b81d93abfba093080b4c9301e1e192fc098792ecce009242763791e23aae91c994b79150519690943691902d5b0c900cc7b68f70f8468f0252678ea1b5b78d8425078d2aad3e8cea63e3
  | 8, 6 => 0xcfb1c227cf7791e2cf54f589cd79adfbcad7f953cacb121cc9d81675c90dcec6c8f91191c87c4895c82a4e78c7fd48dcc638f60bc5af49adc58557c3c4cca2acc3101f35c2d474bfc242cba7c2157f87c088584ac083ac48c0716189c026c9e4c02126d4bf942fc8bf75efa6bd4946fdbcc844cbbb5f66ffba7a062eba11faf3ba00561eb8b93da7b7f0e2c8b7eab95db6b375dab57d0e0db41a71fab3b19fc6b399a266b351fb4fb2e2fd59b258d772b227ef9eb20d61d8b1cb75bdb1914e94b158ad0fb14a7c74b1107f00afabcd08af8e44b8ae08364cadb8d1c0ad1f9a1cad052152acf2671bac584a90abae1b32aba98afbab7128a0aabb0592aa70fe3d
  | 8, 7 => 0xfe5a0e72fcf0cb2cfbcfa734f87f3071f8393dbcf6b22f67f46969daef2e9b0fef2e4d3dedfb11d3ed71f1d3eb5881bae95ac8b5e8f3ed30e8a9e5dbe8991850e76e1fb8e72b167be5856fa9e4386609e3cc9162e183f5d5e07b3ab3df5c7d15dee0cbf0de2570bcddb2f137dce9ce0ddc06615adbe0235adb2c04c2dabcacbbdab6ff36da70651bda5a69fdd982c8fbd916e5cfd7c1c93cd6d37c15d5d1e85ed45c4130d35f5289d2b37aa2d271ba71d1c37e0ed111535ad0bc3a17
  | 9, 0 => 0xc0a94172c02871debc1d1430ba47a138b03b1c5fa0e187959437159c8ff96af68302b3d677cbd18269904ec962a89ff74e31041e44efaef6448b58423ef2c9303e51fe3b3ba45360358f846f272ba4ae26bd9f66242a74e0196926bf1957081117a485a0167ebc1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x6201440a000000000000800001900310300000000000010032a8098860a00000c8008818006090a6418100085304c830240a106202480f953048532100b286090a642010000040406201ca990091828040032016404c05826402442a010015030485302000006400c403c1560c542101382c422a62202c05153100a4050032a809906020042016314c10008a10a6098100141410c8306ca9900910a80485320123050080000022621040000021002203002026400c602000000e204802b042982642010000020406200
  | 1 => 0x1900918260400204c4048c1c000002464103001013100a305623280101480e00000123048080000210011023100a05881407000008219040c000000a0388080000000010848000a048c1302ec9880b10280ec40688104901c00001820310100000048852020002c4281c6040015412304c08008c9880918380000059012010000c0918260400000163148123a6200405203c20c40588140700000000000151d3101620501c00002928090080000044c8206408348a98880e00000c4028820006402442981000d004885302
  | 2 => 0x2a003014604000008503880800a898242981000000000000b002326201460a0021412304c08000018205101001953100a305001880502460bd94201620501c00001820710100000010c8206000008299040c00000c4008820000000000004800060280e30200000849824040031415420c1000ac18a84182000c405901305001880502460e000000532081800c422a62182800c10180a302000000301c4040030412214c08000000000000000c400812307050348a98880e0002812214c08000d22a6218280000404c8201
  | 3 => 0x6890a4040000101310814006202c4098380195420c4307000000019020c0000105320808000010a6410100000414c12020018a840046080040515028c14006a8244298100000055082040018a0b21060800000c1320808000d22a6218380000000c41080002c6890a60400424c4028c1400001a04290100108310123070022a6201460a00000853048080000024621040000000085109620040502480e020691531101c0000108071018008142012307ce1028a98880e0046081310c1c004a82460981000d104885302
  | 4 => 0x8400c40800424c4008c1c000000004883000003140920400000628144040002816414c1c000020a6410080181420c43050000000210208000014d404814000000000003000c40080a307000006202440a0000050028808000022a6410080195420c43050000042814404000000003441800409880518380081420c43070021a0101460e0042508310c1c000028a809028000041412207000006480c4040020515310c1c00000000488200000310122070021a0b10260e0000000038408000018a42901000143100a307
  | 5 => 0x40502460e000000001841800001aa05102800004200e20400000000142120006881048c1c0000228409038000000812207000000502440e000000021041800c4a2a6218280059058813070000000004208000001643481400001926410100119204c4307003280101460e00404c4028c1c00ac102829838000031508204002326202460a0045481310c1c000029a80900800000000000c00000000042100000000008418000000c0510100000420c42070000000190202000000004441000000000708300101420c4305
  | 6 => 0x1a2100000000310418000102c8698380000000c1102002024098860e000000001840400c4a2a621838000000000005000000019020400000c1214808008402c409838000002812205003028418860e000000001842400000000508300000454c4205000004082440e00464c4028c1c000021a829038000000000003001020b21a60e00464c4008c1c00620280518380109420c4305000008682440e00001013208080000190091008010131012305000140b10260e0000000028420000000080880800001540a205
  | 7 => 0xb21040800000c50288100000188011038000031402204000008a98840e000001641481c0000024629010000005905205002b040a1a60e0041402028c1c0000000050828010505881307003028a98860e0036416204c1c0000000030840000000000008000000b20240a0000012324808000000000003800004040a205000008681440a00001143148100000212051028000042012207000000000a21000001150288140000290869028000205905307001020b20a60e000010931081400000004208180101454c4305
  | 8 => 0x82a1a40a000000004840400000008088280000000121050000082a1a40e0000145420814000000062882000000010d101000008681440e000010502881c0000202409038000020508207000000021a20a000010d20481c00002126210380000404c4207000000b21a40e000014d42081c0000000090838000020505207000000018a20400000003104140000202829028000000000004000000000c208000000021440800000040510380000000061020000040a1a40e00000c402881c000020a0510280189404c4305
  | 9 => 0x8480440e000000000841c000021a01103800004040a2070000080a1040a0000101048814000028284102800004341220500000a2a1040e000000042041c00002128410380000414812070000080a1a40a000014141481c000020a011038000050508207000004081440e000014143481c000000084882800000010d107000008a90240e000010831081400000000508100000000c910200000a6a1040a000001402881c0000000070820000000105105000000020a20e000008131081c0000292869038000005881207
  | 10 => 0x21020a000000031041c0000000808838000000109107000000010220e000000002841c00000000508200000414122050000084a1040a000014941481c0000292809028000052505205
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0xc0401000000000
  | 4, 0 => 0xa85024130901c1007088400e0f070001a0c0182c0206050201208018100e02030140800
  | 4, 1 => 0x2212050600c11050282e040304806000b0182211
  | 5, 0 => 0x160ac3206150a44428120484e261287442241187444210c8803e1e0d0783a1c0306c3419
  | 5, 1 => 0x80b4482f1e0ec74391c0506e36028cc3235168d0661d120c834311801c3c2f170b43a1b
  | 5, 2 => 0xd03c941d089245027118e8900a239188a342210c48422082c803f1f088140f0e83c6e3d
  | 5, 3 => 0xe94c844217060161621148665119940563a0d8b09e4e038bc422f1789c9a1d2606c5a4b
  | 5, 4 => 0x59688c3a1e8e830462c960a624090409e571d95cac2d048d0aa3c030744e1b220888e54
  | 5, 5 => 0x1b0c05a5b31848ac6222184965b300e8762409148be2c12178a45a2e970b6271090c4e06
  | 5, 6 => 0x304c801d2d0f8683716918cc58328a824102c094302225814302a2d060462432068561d
  | 5, 7 => 0x221845a6a160c0d230029a0c45a338485a322a0141e110f8648c672e98c9636018dcae24
  | 5, 8 => 0x389cd058178f8ae68379b80a29369b04c483583c6e4625998501a208fcb61d0902c3627
  | 5, 9 => 0x2b090e4670f948b4710f0fc487026074483a1e8b4863c08960be3c11100141d1d140165e
  | 5, 10 => 0xc9606458258e0d01d2386c34121e890486705064443239944283e2f0ccb61b0c9306641
  | 5, 11 => 0x1981478381d0f83278140b47a303b87c3476338505666180c86075260a806433a9d01667
  | 5, 12 => 0x221605a3f
  | 6, 0 => 0x4506ce47d1a9c112304421d0c854220c7c8240a00be1a2c9a8587f3f1f4f85d0d1ecf479
  | 6, 1 => 0x3f87d34863da64da98182452e964aa508e9346a49225a4823d1c8d2d8e8b26d46231167b
  | 6, 2 => 0x3e23140302897856944fa105e4f180f90c7b1b0bd3c9d1b250f230112711a472026c3c4f
  | 6, 3 => 0xf8c556aa54aa1007145130a06a53a00b247262994aa4381414644380bcf09a2aa894230
  | 6, 4 => 0x122cd0e5a182c8f6b1582bd589e162b95a2456108607f46a4ce07b278e884884a1014431
  | 6, 5 => 0x46218dabc4b9f8e0975d96c32ba5a2e4a27d2aae0fc7f3fadcfa9a5b24c74b55a28c7c6d
  | 6, 6 => 0x518d9187e468e94c1f25248bc785f2197a1f38945007b602749e34461c17ebe492f43ebc
  | 6, 7 => 0x18add8cb30c9b460a52d9783e1b183144a7e4228c74c43d92cc2c32c9ed1a1f612290cc1
  | 6, 8 => 0x3a12cda216523074ac5189d928a64084e2305b178603a3d955462d0cb1cfe1b18b091e7a
  | 6, 9 => 0x23a5d14c436a74747b38a797ccd3832546be47ad8743e56331962c5e1c928271807ce05d
  | 6, 10 => 0x431c4e07f23b04f036350c0bca32394d7cac159a874225b349462e25b4542d0509c99ece
  | 6, 11 => 0x522c514d54d2dd10401e09c321416b5180711fa5da66a1391118a5470c12e1f1f0d91aa4
  | 6, 12 => 0x4f2452ed963b61042d671fc8896519edae7b55a58e2d63ca8c44d04aafcf4c02d3583e8f
  | 6, 13 => 0x51a617ec23f8b0b4dd20110bc793c2d07c3e258c0b4ba18af8e03a66371b67f180acf6da
  | 6, 14 => 0x18154bc36551f5407e6f91c741d6db1d00714a3598e974528c963a1d0b560c95cab874de
  | 6, 15 => 0x18321c270561e862b825918fc7b6f1c068ac0fa95c03a2f28d288f49b591a84501c0aa70
  | 6, 16 => 0x2f1443e244baf8887d5f275ba593f87cb28f51a1858c70f280744447090745e6b1ecf23a
  | 6, 17 => 0x47371c69747a1152d56f8c08e94079843e3c2c9f4d2922f1f53a5e711451e9e409e0f61f
  | 6, 18 => 0x5883c74555525d3e6d738c1ccda3db95084141329ac444a07cf6e41d0c146d6182dc3e94
  | 6, 19 => 0x49a959e303938dd4d4600c074711686ce4a7229e5d270438c0f8c0653a1b68855338aa7e
  | 6, 20 => 0x3da6c549b2e110e094683acb27b12a7cb23a519103e72561f536e734295d65734340bcc5
  | 6, 21 => 0x65341b87f3ea514a25519c5784f180f9a03076079ac513e8c1623f773b5925e183b0f2ce
  | 6, 22 => 0x469f522793d8d9263f788e86c7b293854a8f183886840781f8745118251de7b580c03236
  | 6, 23 => 0x233198e222abcd58e27928ce0d726349e2c92207478f22f28d92a369ab0624b3807c7c68
  | 6, 24 => 0x3e979deb11839ce07c421f5ecac65120e2923807cf6bf603d5583e20358e4977a2194e3a
  | 6, 25 => 0x67a490e307c1f8f8226b874b27d4a1ec601d1a24474e06825128a53da90748f3e8c03ef7
  | 6, 26 => 0x519411ec923ab0f8682a878f644651c148c6178f9a0f03d8744e7c0eb24f61f3d92d9425
  | 6, 27 => 0x5bb158c92213591a3a4e9f1f21f18369467d5f380d019530b5a62c5517d46933c9f1b28a
  | 6, 28 => 0x1d1f844402f25cf6bf0fac508972892c3ed064a4c743e6da5d74c425a943e9f2c9ed2840
  | 6, 29 => 0x63850f6221f1f03e2d57865a6a33eb186c913e24c32fb3fb29021e0f235f45e7107c74d6
  | 6, 30 => 0x4b9c1921f181c1c49d1f0e974a55a290f6d13925096304526882e279b2968307787c3cc6
  | 6, 31 => 0x762c58630381c1c4d7562499e214b964807b38064f4f253341f8eb0fb259c517a9305cbf
  | 6, 32 => 0x11341b2a6700f5f082673d122903d9c918b83db84963a202292e7169ab120c64bb75a08d
  | 6, 33 => 0x7f21140d63807c8a810f8885a82699c1261f25900883d4634dec312abf530c9699e8e87b
  | 6, 34 => 0x4b87dacbb1b131a21f2587c44f7612515cbe611f94a716c2f8fa8642204f6a340b454c97
  | 6, 35 => 0x1d0ac5a475f338f65a40308827b4da5c327b6ab1c5a5e4032458d6551c0fc935f1ecf6e2
  | 6, 36 => 0x529ed6831472b05a0518064883a3dbfc3ebe3f15c3a1e380f8827b5634d607b699ecbcd6
  | 6, 37 => 0xfb599c221832834c43c250a2d0189c036dc5f388343a7d889327e451ed74b422a9896ce
  | 6, 38 => 0x3f21080ec579ec34fb8007c8eac0f0e92e723db0c3ebc2b8f8e07a4bab1a60f6225dd67c
  | 6, 39 => 0x262b0f6b015368e101681551aab670b0f63c0f8c5244c0f9e0785e0c92d0e1f1507c5a40
  | 6, 40 => 0x519c958f3380a9009f3eb283a390eb85707d563190870478f9a0ce4b954fe7d27b05accf
  | 6, 41 => 0x413803ad92007d08da18075303e6638d04556b0c044d54911c1e600fa3460ab3d9f8bc8d
  | 6, 42 => 0x560f99c3a581101e8f2ca00f6573e8d94a981fa301e1f5f3bd46902da196eb0183214c22
  | 6, 43 => 0x4007d1eac491f926a30f8e8e0f32434c8893189ed4eca391ec8c1f1f210f68d3d1f5905e
  | 6, 44 => 0x3dbb0e0551b2fa04a32007c7455402e1840f39341468d571ed987b0e9c0fc0f478f9184f
  | 6, 45 => 0x583185ac53820124d4581a0bc3e20234807052ab9a8d06b28d089f200f5467e
  | 7, 0 => 0x82bd4bc595217a150186418390b423bda50a6b87c60a484c214a9583c1a0af58241206c7
  | 7, 1 => 0x3c8c22b146340a271241369830883b5a0855888c620c74ab8a1f0e8687a10fa6e358e0b8
  | 7, 2 => 0x47979a902630da1d1b7d0c214cd8d13c61062f178fd197831905028c359461e6345c6116
  | 7, 3 => 0xe07170f551c66430c9016504b13947e2e9b87211f4822f450e43089c7a3b066bc2a0d1c
  | 7, 4 => 0x4925e090b84bed2a8447a3d71256bc0e14a382a912e9223c9146784148d2a951b41e0922
  | 7, 5 => 0x82c21e01c41494609d384a59f289141a4920939fdb882873e862a381af91ea53407a4c4f
  | 7, 6 => 0x3fc09831b834764905669459f243fcb18c7a95a5d2a84952094ad7900c253228e1e8f320
  | 7, 7 => 0x8cade45267abc0e50e7ac619efa97a5641286e4b9111c411792f134ab714e842f4b5d655
  | 7, 8 => 0x94cbde09277a12170b9449a0529991c262f0862f9aef567a3dd8823fb703926380726104
  | 7, 9 => 0x28c2162f06c0792b3567cd1648f60b5a04894ac0a66950f404e0c20f358bd083ccb5081f
  | 7, 10 => 0x1d144aa3682cad1e79821c12adc914be6cbb9022112f52ac2a6320913c2191186c4c6319
  | 7, 11 => 0x932556ed752a126e7b6e42c6d1d85ac5852228a09e0518521241058140e0c791d4d5e0fd
  | 7, 12 => 0x58b18f535181e24c7a8b3ecb2954a97a06962f3c0613667c72501e6e255e2be63a54f6be
  | 7, 13 => 0x843ec60d8384898f1794296152449c08f63a6b4e260d77c4a60d0281079492949871371c
  | 7, 14 => 0x7dc122a8251cea28b79cbd4ab0a4ac6d6e554aa3c74c147c78e52f7a9ee307940b5e0c1e
  | 7, 15 => 0x9da5611068e964750f63b08e0c18211e10951b1e5eaa45bc361082413d64d1c51a099e84
  | 7, 16 => 0x49b5a172982072411b23cf104f0949651c31893c222a17d94505302acbdfb1b8520a5af5
  | 7, 17 => 0x3c9665cdc82ade6a1e834b65d206c211b90a4707e66c294b3db8953d25d04f547c8a6102
  | 7, 18 => 0x9349211080fc8a14d77db5ddf0652bc0fd0341178ff088dcb562cf3f4f5b936908ea0ce2
  | 7, 19 => 0x4242103301d4a51e9641359b92f8340a110878361acfb8ca088ec6608c504878d1fe0cd8
  | 7, 20 => 0x9f4e645302f4f60a9551c214534894f62ea59abe9251494a552b11183c198b79ea566b1b
  | 7, 21 => 0x184a5acf582439850340cc1e13f4443deb2a5ba0983295c1c062dc8a4c21672822c6271c
  | 7, 22 => 0x94b72230a1d3d5e12247c4d081c9034254a376c20385994409af1d76872769641429e0d7
  | 7, 23 => 0x8c4743f1c4aa125b10843d562f05f439de518b419b81e6c3c1b8f04141679088213c611d
  | 7, 24 => 0xfca66edc8821d2a846bcf6269587488f31f71371ea475c07904824acdd1f2639371e106
  | 7, 25 => 0x768d947225c4198c9518372351da0481a8be4aa5604f05c33d467f4ac66603195a107482
  | 7, 26 => 0x82c6585370e41a111d1d1ca1e82854d5aed7901c26295914a6205183296328428a0a0b06
  | 7, 27 => 0x83372530f611fe0d2253441365e859ee0a97422090b3d34371f0d62f290e41e9d4b4aaa6
  | 7, 28 => 0x82305acec2c9e54c95a0cf5eb2a6b4a5051951b7210953d9eda8cf8c46509132f36a7508
  | 7, 29 => 0x6e3ec3ca393a558eec7ac1a44ef40bd6143a8ca11b87f5bbd51f029eb61831d94c36188f
  | 7, 30 => 0x940c164d12a9e83c954133e66ef8cc8a85291d42e56fa948d98e938928cb32f859ee4472
  | 7, 31 => 0x59878e0dc1d2fa08cc8ec6e40846b44e2e970f11da2827d435085e0e2752b07630c220f0
  | 7, 32 => 0x7d4183887424f46122831643d068ecbe2a1c6b4be211985bc1ce7283cc49f203807c8ebe
  | 7, 33 => 0x6b1ed6326523d5da7b5f1567289678e92a8249b5ca28252b1cbca33fa3db4828846124f5
  | 7, 34 => 0xe25d4928a2451af080e3d4fe1c41419707b851e909104bb09f0953caf8a2d0521558343
  | 7, 35 => 0x4233e40e2a2b71af084ac1a56b8780c0b2dc414892eda6bca615224a91e46d49045d1f39
  | 7, 36 => 0xfae20ca54ac3d2ad680b5a14d08811e10f5679e0610d0f428f72f89c424093a1a963306
  | 7, 37 => 0x97c1a78f051a8e3a7952b692ecf898c1090299a562f1871420385549c76381c6c4225330
  | 7, 38 => 0x3d9c16e1c2c87c3884843b505076e305f71d4ba55b8cc4451838c163c4db4c61b2963e51
  | 7, 39 => 0x894421a7e67a8c60b18b330f6a64aa4a571e78488f52b8638936c10f4bd830b394420d44
  | 7, 40 => 0x6e35a0a956320a392f950e92b2294b1e2e827aa5d27148a4292b3580bb58cf08431cf730
  | 7, 41 => 0x783c22f06188ea293b9417a527282c358e924a87a7f0882cbd82fb6c115e03a0e43a7308
  | 7, 42 => 0x9e23e44928145e7b1c782554a82608e9ea7b88ac504ef8dbf524d08125655368807108b8
  | 7, 43 => 0x18c21471d781fe1120184a253201b471081c6e33e3f376bc950e958125de0ed8cc21fb06
  | 7, 44 => 0x944d52a1c8a4765f113d3d598f06bc4deb388bc220cf56e42a2882784083cd67ac188b25
  | 7, 45 => 0x4aca2321c934d4bd431b4f65231523f61519883d685288f4761a1c81ce9fab7840792b2f
  | 7, 46 => 0x9ba8c3f299ace8f47849c45ae309fbc06d0493308389367c66050a92c18f5051d42e70b7
  | 7, 47 => 0x763883f089828cfeb88a42a2302943d59f2f9b3ed050b0f0714919814a5fac25bb70f6a5
  | 7, 48 => 0x9fa5d08fa9742a44b80e2562282661ec74d778418747090c09eafd414d9467b7ec118311
  | 7, 49 => 0x5f416507b4244438b78435a152b8149a788294c08e0c1852e19ecf782dd48a42f3c22a7e
  | 7, 50 => 0xe4656e958ea4d08f08428c38dc82c71faa497c3676f088c911efd914803d1d5235d0311
  | 7, 51 => 0x18bd5d92890409092d889ecf73f4aa5deaf50f2e2405594bd439023d91d493b4ba5686cc
  | 7, 52 => 0x6e3f5db0682b6a4470
  | 8, 0 => 0x91ca1b90b82079b8f5a44a61adca487a512ca341a912c6c20a534786ca5b01ca335e1ad8
  | 8, 1 => 0x86bb6590d834fa941ca3c1a51474ad183c1ca44a61b047ab5e494985ca5db469f51e5b0b
  | 8, 2 => 0xe2552b294151a530d9b3621682a3d25ae95844361a1e6e4283d36a487a8ef08320a0947
  | 8, 3 => 0x8687a112c8307a92826bcb28f1c8307252956bd1c391c6c412590d9b51a49469452e46d7
  | 8, 4 => 0x944b211364ab61b1498448d05364ac743d364aa0a39080e362930676cb1b949783d43cf0
  | 8, 5 => 0x948703906844368d298e209052d9420a1ad8a4c19eb2941256394786b620d29a3c21b147
  | 8, 6 => 0xa387a96d784361b082a4c7439298507a1729a3cb6261c78419eb0d94c121082a33c10528
  | 8, 7 => 0xa320a0d0ba3bb652dc76b627ceda341a8f040f256913ea34a29728a4c343c1e94b5db906
  | 8, 8 => 0xa441a0d1c8e52905466c361af369f361b9498235e173e944343d4a964a5b1480e2083c1c
  | 8, 9 => 0xa551a7d290e2567d489687a921c6c5228d067aca650d70f51a173e412566c1c6c372590b
  | 8, 10 => 0xa39450536a441a110d6c51a0d4a783628f369b5283cd883476110d6c51d05484aa0a26f0
  | 8, 11 => 0x83419e12ca343694954a87a114a4142e52959b37210958e4352a82410720d3ea54d9da82
  | 8, 12 => 0x85072101ca3c35b12985c203cd80f5283d1da3071b94685d22932d6e44e10829b361b0f5
  | 8, 13 => 0xf3c28f48a3519e10d7ac368cf07851e09298443651468407a0d0da5ca68ef0a3872110d
  | 8, 14 => 0xf51e39489f361e1360e071b1044a87104d88e51a514aa33b652d76c4192b0d4ad1e8d3e
  | 8, 15 => 0x52e0c1ca442a1b467ad1e3ad796c35b0f5
  | 9, 0 => 0x1b01e0f3b43cd876879da1e76b61dad876879daed76879daed768783c1e
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_35 roots_35 5 s ws hint
  | 1 => checkCutEntry dom_55 roots_55 7 s ws hint
  | 2 => checkCutEntry dom_43 roots_43 8 s ws hint
  | 3 => checkCutEntry dom_54 roots_54 6 s ws hint
  | 4 => checkCutEntry dom_31 roots_31 7 s ws hint
  | 5 => checkCutEntry dom_61 roots_61 8 s ws hint
  | 6 => checkCutEntry dom_23 roots_23 6 s ws hint
  | 7 => checkCutEntry dom_62 roots_62 9 s ws hint
  | 8 => checkCutEntry dom_29 roots_29 6 s ws hint
  | 9 => checkCutEntry dom_11 roots_11 5 s ws hint
  | 10 => checkCutEntry dom_42 roots_42 5 s ws hint
  | 11 => checkCutEntry dom_41 roots_41 5 s ws hint
  | 12 => checkCutEntry dom_60 roots_60 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 32 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 96 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_160 : ∀ i, 160 ≤ i → i < 165 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 160 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 165 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 80 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_80 : ∀ i, 80 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_112 : ∀ i, 112 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_128 : ∀ i, 128 ≤ i → i < 131 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 128 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 131 → Z 7 i = true := (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 48 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_48 : ∀ i, 48 ≤ i → i < 57 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 9 48 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 57 → Z 8 i = true := (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 13 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 13 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 10) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
  · exact fun i hi => z9 i (Nat.zero_le i) hi
  · exact fun i hi => z10 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_63

theorem low_63 : Lower dom_63 roots_63 goal_63 11 := S_63.noCircuit

def target (x : Fin 6 → Bool) : Bool := (57421775630871193 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.or, [5, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [12, 11]⟩, ⟨.not, [13]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [14, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_63.testBit r.val = true →
    roots_63.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_63.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = goal_63 &&& dom_63 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_63.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_63 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = goal_63 &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hncT : ¬ IsConst dom_63 goal_63 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hwsD
  have hL := low_63 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_126588__k11_aux

theorem PEqualNP.Outside.V_meta_126588__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (57421775630871193 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (57421775630871193 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126588__k11_aux.upper, PEqualNP.Outside.V_meta_126588__k11_aux.lower⟩
