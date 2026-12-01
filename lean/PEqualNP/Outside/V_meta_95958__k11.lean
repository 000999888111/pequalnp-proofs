import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_95958__k11_aux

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

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x557777ffffffffff557777ffffffffff557777ffffffffff557777ffffffffff
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x577777f7f7f7f7f0577777f7f7f7f7f0577777f7f7f7f7f0577777f7f7f7f7f
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x577777f0f7f7f7f0577777f7f7f7f7f0577777f0f7f7f7f0577777f7f7f7f7f
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_59
def pairsG : List (Nat × Nat) := [(43, 11), (51, 19), (57, 25), (59, 27), (43, 35), (51, 35), (43, 41), (57, 41), (43, 42), (51, 49), (57, 49), (51, 50), (57, 56), (59, 58)]
def r1sG : List Nat := [43, 51, 57, 59, 43, 51, 43, 57, 43, 51, 57, 51, 57, 59]
def r2sG : List Nat := [11, 19, 25, 27, 35, 35, 41, 41, 42, 49, 49, 50, 56, 58]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [65125579688715]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 3 => 1
  | 4 => 9
  | 5 => 8
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x24da104b
  | 4, 0 => 0xc55bddd099baf6769626aaf58bb7f6aa536cf9c634aa3d9c19c65e1315038f7c120929a2
  | 5, 0 => 0xd55e7994c55bddd09cc8eb9081e50c077e50c0866ecbae435bafac8c0f0260ba
  | 6, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x50505050f0f0f0ff0f00000f0f0000f000f000f000f00a0a0a0a00000000303030303030303c0c0c0c0c0c0c0ca0a000000000000a000a0000000000
  | 0, 1 => 0xf0f0f0ff0f0f0f00000000f000f0000000000a000a000a000a00808080800000000f0f000000000000c0c0c0c00000000a0a0a0a0a0a0a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0x652446d984ad284624c4654b4a5244a59846527465434
  | 5, 0, 0 => 0xe628c5065244e65245e65985ea52856528f5e65835e65285
  | 6, 0, 0 => 0xe65285
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3eaed777fff5212b7bfabb5dd
  | 0, 1 => 0x3fffd7775ddadefeaeadeffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe43fe0ec7346f05b1293b18000c0
  | 0, 1 => 0x3fff0c7000cd00c3e00a4c06ff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 16 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 16 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 16 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 16 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_59 == dom_59) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_59 goal_59 := by
    have h0 : isConstB dom_59 goal_59 = false := by decide +kernel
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

end S_59

theorem low_59 : Lower dom_59 roots_59 goal_59 7 := S_59.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(7, 3), (7, 5), (7, 6), (15, 11), (43, 11), (15, 13), (15, 14), (23, 19), (51, 19), (23, 21), (23, 22), (57, 25), (31, 27), (59, 27), (60, 28), (31, 29), (61, 29), (31, 30), (62, 30), (39, 35), (43, 35), (51, 35), (39, 37), (39, 38), (43, 41), (57, 41), (43, 42), (60, 44), (47, 45), (61, 45), (47, 46), (62, 46), (51, 49), (57, 49), (51, 50), (60, 52), (55, 53), (61, 53), (55, 54), (62, 54), (57, 56), (60, 56), (59, 58), (62, 58)]
def r1sG : List Nat := [7, 7, 7, 15, 43, 15, 15, 23, 51, 23, 23, 57, 31, 59, 60, 31, 61, 31, 62, 39, 43, 51, 39, 39, 43, 57, 43, 60, 47, 61, 47, 62, 51, 57, 51, 60, 55, 61, 55, 62, 57, 60, 59, 62]
def r2sG : List Nat := [3, 5, 6, 11, 11, 13, 14, 19, 19, 21, 22, 25, 27, 27, 28, 29, 29, 30, 30, 35, 35, 35, 37, 38, 41, 41, 42, 44, 45, 45, 46, 46, 49, 49, 50, 52, 53, 53, 54, 54, 56, 56, 58, 58]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [34218524738307]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 6
  | 5 => 188
  | 6 => 755
  | 7 => 459
  | 8 => 30
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb4a42d169f000397780982cb668ce10e53b12aee0ff8bdd9
  | 5, 0 => 0x35a8c53b354c798534541fc8340224c432dec133319ac67e314efaf62f5fd6e02e99f1402df2c94c2c89628a2c72b4b22c1f386a2a9a62482a91768e299a68be2751141227161fbe23846cc323346ccd21183c78208c611b202215df1ff89ca41f7736021efe2f911e58833d1e25b0de1cd4ee0818b74c00189e81511826810a15c6355d1281fb991207cb06111e96f610862995102279b40fce16a20fb199d70f9fa10e0e82c61e0e36e1190d213aee0d14260d0c12bb050c0d58820adde11d0a4199630a0e28f709f9d8d6097748b208c3d43607f858400710978f06f786ca05438e0003cf71c40351d1ce02faf4c30106634b00f7d40500e0e7dc004ff8d6
  | 5, 1 => 0x823dc4c481bbab058185076980086e5e7f79ea2c7e0089aa7a8a00ba79738b4c77e638e8770326cb729254027127449170c5ecc16d270d7f6a7a74f36a0153b269ce130366f139bb66c13a256456e106639e635062dbc36561eb26a96137050a601f170e5c3527565bfefb7a5aba85d058b4d59656cfe38755afca635590720c5572a84654a56f3654890b3653f218a350f21a735098e16e4e8efcdb4d79b8ee4d0bc2944bfa4dfb4a857cc44a7aed8f4a3c801f4a279e1449691a8c493dd1a248db952c45392f1844802a754285aa964244380b4129ae35403633733e08ee0d3d3683273c9d3e1b3beee1263a268c773a0330ec39031d17377d550c37285d9f
  | 5, 2 => 0xfeb7a653fc82f9defa3f696af50e150df4c5884ff16a8c5feefc9787e503117de4a6e4d9e40947cee22d262adf155fb8dd4eb7d5dd1a5b1cdb03e027da29b72ed35eb637d1fe520dd144a950cef6e3c8cccf4daccbc78cc4c0be7fd9bf317020b84701f9b73f52c2b5a82bdcb4e6b7f5b434601db2b73a54b14b182faf37233eac882e07ac5dcb1ea82065a9a802a38fa7fed1d9a2df53fba1bf62559eac5c9a99bd0b2a9986faa798b825679722a0cd96c97040968316db9372a18c91ff8ab391cff0b2919610d490b80e3f8f9531948f4176b68ef7a4be8aa95f9a896db04688f7a4fc86c7b13284eb354f83cdaab5
  | 6, 0 => 0xce919930c86d19d0c76b2fc0c5be1980c578e490c4da04d0bedfa2d0bc672780b8dbacc0abe7c970a4b7ec00a1979980a0aa76c0a03f97509fa73fd09b64c79097f425508eb11d108eab20d08c0717608a714d3088b9c3708404645081616210784074c078288e8073fa10a067c5815064b88fa0644bf3305ecc2ee05a60b0805810d2f057ee34d0573298d0567fa510545f51c05429e0d0524aa2c05205a4f04c81f0d04b67d2b0462e13504547ac404240405040900e903fe10b503fc81e403e84179038f3a560330b3530306fda9024acd7f02290f6a0215f50401766d81012ab45b0115eb39010b5c0400f8abef00ccee9400b4d15a0012918d000f7f4d
  | 6, 1 => 0x1cb356241bed304a1bdc203c1b56339f1b30be7f1b086a1c1af080381a81704b1a795ca61a2ed1c519ed57ac19b9c86819af0e9618c0d66d18a1f77718917f9418667dc9185ae1601807907d17b900e1178f9dc81783d36c173fcca6170095b51654102915f55eeb15eebda8158108c2150ff87a14887efa1487069a147c436a147b4687145b12dd1411bdaa13e23a6c13b98fff13af3af6126c23b3123e6d5d11b9d10d1182c6e910ee9665108dfb0010886d16106d9edf1049dbe5102460760fb57c4d0f9371700f8e04b50f47b66e0eccb7400eb666580e86e90d0e615dc80e2e75540dc576640da2053a0d8bd0660d8687440d6051fc0d4e781b0d00ff8f
  | 6, 2 => 0x2afc2a3f2aef28452ae33e892abb494c2a7a04d92a0b41e22a0b3b74298caa2529676491294cfc672944f1c328f16330285367de283a5cab27e1f9eb27bf8f0327a719b827a4e3042769f9a4273890aa269ebefc2675e936262906692604eab225eb7b9e25d4d52b25b2886d25999f7324ba553824af1e4c2468d0af2363ffac22fc893722e80b9822b457a2227e10c3226f94e2226f084f21d6d258210ae36820f66ce220d3d93220c3fe2c2090380e2014b8841fe205301fc9a22f1f601c511f21d40d1f118f3c1ed2190f1ea7e76f1e3297741e240a131de8e6291de8a87b1dc63eb81daf03d91da213231d7550671d62fcac1d51a89a1d3ed48e1d015e9d
  | 6, 3 => 0x395f96ae394fcac638d4e1af38650d4238583ed0384c197a3827a0bb380a9f613795ded7378eaa333788490e371fff313715f14536ed2d8536948cac367f0fb335bd9f703582312934bd92e33459aef9340c055d340224c433d432aa33bf6f823385f8263376f89932dfd22e32a33c3532998b1f32637ebb324ee81d31be3162317b765031539f6f30d6f4ba30b17a1b30a0a8cf3094ea7b305bb5122fd598a62fcfd9b52f79b7492f4894ad2f3c153e2ebaae9c2ea6c05d2e41a82b2e2ecac82e07df032d9395402d91cead2d7eac952d6929782d1957f72d1319052cfd4cb22cb0be4c2c934f022c9221e72c25485b2c1f386a2c05dd8b2bac739c2ba9181b
  | 6, 4 => 0x4a4de9fd4a3c801f49b1cb3f499ed9b24940b5f648e063b14899c9b0488ff928484cd72847a379854798997147623978472b80d84707029b46f9f40346f6bd9d46c1b2c845c4616d45b7ad3445701e224515a4e944ec3dd54487986f444b582443cfd02243a4ce57433fa33f42d567a8423201b4421efd334197cdb141814761417c5d4240d19f5740cb32384009dd6b3f99636b3f88e7723eed8b843ed16c793ebf5c103eabcb533ea34f7a3e78c6e63e51fe3b3d7b1e3a3d4adaaa3d3e0b653d3209773d2718ad3ceab6a73cc117773bcc4b8e3bc2caa43bb62d4c3b7a7d2d3b62b1043b3a508c3aa16f493a7dbf433a728eb639dddae239d4ef2839a255f5
  | 6, 5 => 0x59f58567596fc270596d1b56592a4abf58814a3c5857a88558510594584fd0ca57d8b51657856266577b13e35773bdf356a139b25697767c559b0952558acbc455815198557784d655498c02553ccb0f54fb50f6547db453547ca7b253b9ba09539bec87538712ff537d8d87534069a652ad480b528f64a052552df251b439c4517c944b512aa5c450fcb6f250c083ea507c18da506d52fe5051ca7b50042a014f8a3cb44f4893dc4f2cf1304efc5add4ed591294ec90ea64eb232304e592bae4df4aba64de1bf624d59deb54d3a4c4d4cad02654c8a17334c6f5f184bf0c2b24be0b6b54b3259c04b3060ba4ad794c24ad4adef4ab096b74a8192c14a7bc579
  | 6, 6 => 0x6b723a556b4274146a4717b66a2477dd69fdfe6a69b71774697ea81568a4a5e5689eda766892f23a687c5bf36871203b67db86a467a812d067a1484c676ecbc267321d63672d31b46684d1f3665fbe6d6602341965c791b3650679ec65033ab064ef0a7e64dc587464b620e06459d16f6452eb0d63e8e7d06365f14963354586632c349262ef45bf62d8cb5d62c6999c62b51302628562b16243eff76242053b61c65e35617feb5d6130f73c60916d86604db8a7602bb2d35fdc05e05f8a69be5f71edf25f6ba4035f3c4a0f5e9312045e4de8975dd275755dcecf725da62f275d9e8de65d87a9b75cab236d5c0a40625b3dc6955b15954e5a96cceb5a2cc3f4
  | 6, 7 => 0x827719248257fb39819b4b088038e4a07f9e142e7f7faf457e6b005c7dd1079b7da6eb497d9e80da7d937e807d775f757c8d51b07acc2fde7a4277477976ef16796125a878e56e1d78dcf48278b94480784a37a47846c68b779a8f9a776a2b5377188e51766cb66a760b20f27603a2dd75d13e9275482a5075346f6c7452eaad736c3eab734eb67d723ff34271c71b6c715da11470a04b25703bd3726ff442ca6fcecbca6f35a1f76f2e2d7c6f2dc9df6f1509bd6e89ca106e722d2e6e6a04f06e47ee0d6e13b8366dee3cc76db1357f6d55df3e6d3049b76d19a2926d175cc66cd020406c6f73a86c5e9d666c5d56036c11f35b6ba2e3c56b7905a66b77266a
  | 6, 8 => 0x985f075a94d62c79946f1f6a9372a18c934f2dc492d67fed92b50c7c92a6a1889262d8289237841891d7069f919e0efb9183317891813d5e902d5b0c8f9531948f8431c68f1475508f114e3f8ebd62c68e4e66158d7ea7078d52e9ac8cee6c4a8ce6acb38cc8b6e88ca711c58c848aed8c207cae8c0b847c8b3305c98b157a418b047cde8a7a9db88a7a9a9d8a2f0bc18a0a5427897d0b8e896373ce890959e2888a45368882796088593baf87d517c58779fbe08729b182868e67f086709f75862eae4f85bc688585a4a12685757351854f65188534d0798533d5f584fccbd184e5ca8e8498e7e784689b4d84075be383db047683a89c88838f56228341e6cc
  | 6, 9 => 0xb2a179deb2a00218b2295fe2b0740a5db03b1c5fafd73875af4f6175af3e8a8faeb15c5cae7ab136acd99b96ac5bd1d4ab94a992ab42051eab3a3f82ab2c5995aa9730b5aa939139aa6cb6deaa439b41aa32904ba90f5829a8bc4e7ca87daad0a76b4f4da7680edfa726a197a67f9b7aa6768364a66877f9a5cc4276a4acb5aba4a14780a3e292d5a3c61089a3aa8a42a3a81e18a37f1985a332494ca3031243a2dae39ea2cb4a5fa2b61a26a24016ada22d274ca20703daa183d521a0c6eead9f67cab99f2d34259ed629319d14d1f69c7f14889c72a3fe9c224ca49bded6e69b6f6d719b5bb1f19b37534e9b27dcd09b1a9d6d9a77817f992c8d55989287db
  | 6, 10 => 0xd69581d4d636b048d4283aa2d3ce8f10d35eb637d144a950d017c456d000bef7cfeb0639cf6ae6fbcf48f710cf1b67c7ce766a17cccc8a9ecb73869ccb5b9707cb1a2b04ca469822ca2828fbc9ccce99c949a14ac8897092c8822f84c802f5cdc76e4c2ec74f6e12c6efaa1ec6d99631c4c74f8ec484c5f5c463bb14c430c904c41bd9efc417532cc3a85e1ec3a49482c2d474bfc1438dfbc0eb8503c0c5fa01bff3c3d8bfb9dd08bf7c8317be06c3acbd575833bd15572dbc5e719abb61a7a0ba39020eba0e68efb9695cedb792a617b788427ab749d50ab71d1ff5b7163a6cb6b16a36b69770f3b63ed77ab533f09fb4990a5db4081b57b312af53b2b1414c
  | 6, 11 => 0xff0cdf9efef0c093fd03f230fc82f9defc697111fc02cecffba0428cfad792e2fad3ffe0f8614f4cf794c018f6b5bc52f59b4b0cf522c1a9f49b75c0f3aba215f31a1c8cf270b34bf1dfc445f12bd3c4f0ffaaaef0b6faeceff42a66efde0dcbeec03ae2eea6ee61ee12c54debb11d6be85bc3b8e83db656e83107c0e68f2b45e65553bee6527f1ce4db98e8e47e070fe3a1f31de319d0ffe2ef9b28e123af33de3480bcde028f63dd580b4fdcc9e4eedca5f6b4dc240b61d9cc0286d898749dd854acfdd7c8ad1bd77e0357
  | 7, 0 => 0x161ad833159b56a6158f019415303b8814c25be7147387c814352eb4141f8fdd1418182c140ddc3213ec0a3313b478a2131d3b5411f546a6108bef30106602d20f52f7e70ecd7e060eccb7400e62c7b30de1f81f0dbed9ef0db6ae630db3a33c0d31a8270c56f7340c11c00d0c0c577e0bc672780b8bbf6b0ae68dfb0a5133e10a4a18090a2c5afc0a1781740a0dfbfc09c8d28f09ab8b68093db6800801277907f908f707852a5a07540f080626d89105a02dba058c8cb80545f51c0544cdf604dec3a60499b2c10451cc9a0402104d03d6c52b03cabac20346c6ec0306fda902f5fddb02c7e1c601dd076b01c0cf2f00f8abef00f26ece00ccee94002f4827
  | 7, 1 => 0x2f6254932f1086872ee5f83b2d6782ad2cfda1512cf45da32ceb381e2cc710002c9d909e2c4612372b5379482aa9504828f2496d28f185fd28ca102528a5bcb425b2886d257200952563fe1925029ba324f1d90e24c4815c242a74e0241a19e723bebf212358f6eb22f2b39021f40ce021da3c20212bd53220c3fe2c1f601c511f51e26a1eb180c41e08fcca1dbf2e791dbda0291db36f6a1daf03d91d0c61251c91f0b51c4478291c1160c61c02e4e51b9b06e31b96e8611b9118e71ae554351a507ec019c2d80519728323196939d2196926bf19570811194d07b418c0d66d18bc18ae189246be186b8f5c17a485a016ed244d169ad4dc168319a4167ebc1d
  | 7, 2 => 0x4514c0b444aae862448b58424488eff64433319843cfd02243a4ce574317ab4442d860fb42b0eb23419260b7417604ab4125de8a409718094027bccd400015073fd89f2f3f99636b3f1911403ef2c9303eed8b843eca17bc3e51fe3b3e22f7d83d99f5103d7b1e3a3cf2ea2c3cc117773c5cd0913c05e1c63bcc4b8e3b8c25f93b62b1043aefec363a9cdd1a3a2919be38d4e1af3889bf72386dc675384956683795ded7376a4f69375c328c36b623fe3661bf2535db2393358f846f35895b043578c84e352ef43834d1c21a34bd92e3343759be33ac494933513a6031c32ec331c1895d31b30d7c315f0dca30b17a1b30a941483092a0e2301873802f75dc92
  | 7, 3 => 0x644d15206438425e62ec404962c6999c62a89ff7625e958d62125aeb61d2dd3a61b0ce8d61279f2a608a602b602edf6e6013f4555faaa4325e5337df5e4f53365e4e7aea5db7a25f5d017f515c8776aa5bcd8fcd5a910ab559bf3e13596d1b56595bb8d458bcfd2357c46348563a363755e7a0d6555e780a55498c0253c6b36c538ed0be537f76e652e2f8d752b23514526f455b51b439c451529dc450c1bb7d509f8ca34f85907a4f2308104e31041e4e14e5134cfebf194cae6cf64c8d80f44c2e2f414b8b4c2a4b550f7149d837ae49370ffd4905654b48f3469d48a30f48479295b9477294e64740c42c46e757da46d95771465969df461afaa9452bb7f6
  | 7, 4 => 0x8b3625d88b3305c98a7a9a9d88c8f8608875e2ba87d517c5861a5c8185cf5b4385a3bc0f8533d5f585276cea84fccbd184689b4d84135e9583490ab08302b3d682e694cb824f20f6824ebd7680b185228077f7197f2d59fd7f129df97dcd42aa7db0481d7d937e807c3a52057b7c8fb07ac3e10879ff8fe979fc07f678e4f5a2773a3b4c770ed37276abcfae767595fd75a3370771e3fb216f7a8d556f36b6b86f1f7e7a6f014b916ee55b736e13b8366dee3cc76dad8e6a6d7b8cdc6d5d4dc16bee9c076afb3f026ad542766a75398c69da45856986998d687c5bf36874221a686021f6679b211f6722ad006671e414664a2e4d6608c413655e0be1652bc2fb
  | 7, 5 => 0xafd73875af359018aee5b794acd99b96ab7128a0aabb0592aa6baa8ba9536d8da90f5829a8fc3611a8aceb64a888922ba77db8c7a768100ea6ea9da8a68498dba5937c4ea4234630a3dc3944a3ac4ce7a32c9765a304b735a2b61a26a0e18795a0c6aa12a039bc45a022680c9deb9d439cee05e09ca6bdbc9c31e4e49c26fc249bea8a5f9bca85189a594c81992c8d5598a6ec6897e4107297b41da896f519d9967edfc8956af0e495546bd094ffe11f94dbd1b494acc9529492ddb2935864a69244de8392427637919e0efb91869cbe90943691905c70fb902d5b0c8f6f46a38f46e2be8f0950aa8ed4acb68e6a85208e0e71cc8d8425078c9dbddd8c0b847c
  | 7, 6 => 0xee12c54dec663512ec4ae460eb5f51f7ea5d0618ea57a2c0e9e3dfc4e9a376e3e8f3ed30e7311744e72b167be6527f1ce5f93c5de4386609e4107bb6e3a3877ae183f5d5e173acfede355179dd44ebefdb4ac3addabcacbbd7bf7eb3d5f72ec6d4b5a9d7d3ce8f10d3bf84bcd2b37aa2d24ac501d07dc621cdef810bcdc8ba32cd52d7cdca94fea2c9d81675c90dcec6c87c4895c7abb727c3827a75c3101f35c2d474bfc169a7a0c0a94172c08ae272bf27a43abe620e8cbd15572dbb5f66ffbab4727aba47a138ba2b822dba11faf3b8db3bf4b8b4dfccb7f96484b7794bf6b749d50ab6e02c80b4659c05b40748eeb29ef262b275c1e6b1838f47b03b1c5f
  | 7, 7 => 0xff33d146ff0cdf9efd1304b1fc82f9def75ba0adf3c7c120f1dccc71f071128befb5a3deeee8ad45ee9b0dd6
  | 8, 0 => 0xf92dd199ee12c54de5f2c308d43a869fc0a94172ba47a138b749d50ab40748eeb03b1c5fa4234630a0e18795992c8d558f8b65ae8302b3d677cbd18269904ec962a89ff75d017f514e31041e46d95771448b58423ef2c9303e51fe3b358f846f242a74e0196926bf1957081117a485a0167ebc1d0bc67278
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfa00fa0000000000ff00ff0000000000f0f0f0f0f0f0f0f0aa88888888888888ffff000000000000ff00ff00ff00ff00faf0faf0f0f0f0f08888888888888888
  | 0, 1 => 0xffff0000ffff0000cccccccccccccccc5555555555555555c8c8c8c8c8c8c8c8aaaaaaaaaaaaaaaafafa000000000000fafaf0f0f0f0f0f0fafa0000f0f00000
  | 0, 2 => 0xaaaaaaaaa0a0a0a0ffaa0000ff000000ffffffff00000000ff00aa00ff00aa00f0f0a0a0f0f0a0a0aaaa0000aaaa0000ff00ff00ff000000cc88cc88cc88cc88
  | 0, 3 => 0xfefe0000fefe0000ffffff000000000000ffffff00ffffff0000ffffffffffff00ff00ffffffffffff00ff00f000f00055555555aaaaaaaaccccccccc0c0c0c0
  | 0, 4 => 0xaaaa888888888888f0f0f0f0c0c0c0c0cccccccc00000000aaaaaaaa88888888cccc3333cccc3333eeeeeeee00000000f0f0c0c0f0f0c0c0ffff000055550000
  | 0, 5 => 0xaaaa8888aaaa8888ff00ff00aa00aa00aaaaaaaa000000002222222222222222f0f0a0a0a0a0a0a0ff00ff00cc000000f0a0f0a0f0a0f0a0aa00aa00aa00aa00
  | 0, 6 => 0xaa88aa88aa88aa883333333333333333ff88ff88000000007777777777777777f0f0f0f0a0a0a0a00000ffff0000ffffffffcccc00000000cccc0000cccc0000
  | 0, 7 => 0xffffaaaa00000000cccc8888cccc8888ff00ff00cc00cc0055555555ffffffffff0000ffff0000ff00ff00ff00ff00ffffccccccccccccccaa00aa0000000000
  | 0, 8 => 0xfa00fa00fa00fa000000ffffffff0000f0f0f0f080808080fefefefe00000000555555555f5f5f5fffcc0000ff0000008888888880808080fafafafa00000000
  | 0, 9 => 0x5050505ffffffffffff0000cccc00000f0f0f0f0f0f0f0ffafafafaf0f0f0f00000ffff0f0fffffaaaaaaaaaa00aa0033333333ccccccccaa88aa8888888888
  | 0, 10 => 0xcccccccc88888888ffff0000aa000000ff00ff0033003300ccccccccccccc0c0333333333f3f3f3fff00000000000000cc88cc8888888888ff88ff0000000000
  | 0, 11 => 0xf0a0f0a0a0a0a0a0f0f08080f0f08080ffccffcccccccccccc00cc0000000000aaaaaaaaaaaaa0a0ff000000ff000000ccccccc0ccccccc03333cccc3333cccc
  | 0, 12 => 0xaaaa5555aaaa555505ff05ff05ff05ffddddddddddddddddffffcc0000000000c8c8c8c8c0c0c0c0ffaa0000ffaa0000ff00cc000000000000ff00ff00ffffff
  | 0, 13 => 0xaaaaaaa0aaaaaaa0ffff000088880000ffff0000aaaa0000f0f0c0c0c0c0c0c0ff00ff00ff00f000fafafafafafafafaff00cc00ff00cc00ff008800ff008800
  | 0, 14 => 0xaaaaaaaa55555555ffaa000000000000ffcc0000ffcc0000f0c0f0c0c0c0c0c0ffff00000000ffffffccffcc00000000f0c0f0c0f0c0f0c0cc00cc00cc00cc00
  | 0, 15 => 0xffffffff55aa55aa55aa55aa9999999999999999ffaaff0000000000ffaaffaa00000000aaaa00000000000000ffff0000ffff00eeeeeeeeeeeeeeee
  | 1, 0 => 0xffffaaaaaaaaaaaa000000ffffffffffaaaaaa00aaaaaa00cccccccc333333336666666666666666f2f2f2f2f2f2f2f2fafa0000fafa0000fffffff000000000
  | 1, 1 => 0xaaaaffffaaaaffff0000ffff0000ccccfffffffff0f0f0f00000ffcc0000ffcccdcdcdcdcdcdcdcdffaaaaaa00000000ffffffcc000000000000ffff00000000
  | 1, 2 => 0xffccff0000000000ffffaaaaffff0000ffffff00ffffff00ffaaffaaffaaffaaff00ff00ffffffff5500550055005500aaa8aaa8aaa8aaa8ff00aa00ff000000
  | 1, 3 => 0xff00ff00f000f0fff0fff0fff0fff0eeeeaaaaeeeeaaaacccc000000000000cccccc88cccccc8800ff00aa00ff00aaffff0000ffcc0000ffffffffcccc0000
  | 1, 4 => 0xffff0000ffffffffffccffccffccffcc33ff33ff33ff33ff8888888800000000fffc0000fffc000000000000ff00ff00fff0fff0f0f0f0f000ff00ff00000000
  | 1, 5 => 0xffff000033330000ffffcc00ffffcc0000ff55ff00ff55ffff00ff0088008800aaaaaaaaafafafafffaaffaaaaaaaaaaffffffff88888888ffff0033ffff0033
  | 1, 6 => 0xff00ff00ff00ffff0000555500005555eeee0000eeee0000ffffaaaaffffaaaaffffffffffff000000000000ffccffccffffffffaaaaaaaaffffffff00ff00ff
  | 1, 7 => 0xaaaaaaaaffffffffffffffffccccccccd0d0d0d0d0d0d0d0ff00ff00ee00ee0000005555ffffffff0000ffff5555ffffffff0000ff0000005555ffff5555ffff
  | 1, 8 => 0x5555555500000000ff00fa00ff00fa008888cccc8888cccc00000000fafafafa5555444455554444ddddddddccccccccff00ee00ff00ee00ff88ff88ff88ff88
  | 1, 9 => 0xccc8ccc8ccc8ccc8ffffccccffffcccc3333333330303030ff880000ff880000ffff0000f0f00000ffcc0000cccc0000cccccccccccc8888ffffffff55555555
  | 1, 10 => 0xaaffaaffaaffaaffffffffffff00ff003377337733773377fe00fe00fe00fe00ffffffffaaaa0000ff00ff00ffccffccffffff00ffff0000ffffffffff000000
  | 1, 11 => 0xaaaaaaaaffff0000ffffff00ff00ff00ff55ff550000ffff0000aaaaffffccccccccccccfafaf0f0fafaf0f0ffff8888000000005555555577777777
  | 1, 12 => 0xaa00aa00aa00aaffff0000fafa0000eeeecccceeeeccccffffffff00550055cccccccccccc0000323232323232323233333333ffffffffddccddccddccddcc
  | 1, 13 => 0x8800880088008800aabbaabbaabbaabbffffffff33333333ffff8888ffff8888ffff5555ffff5555555500005555000000000000ccccccccfffffff0fffffff0
  | 1, 14 => 0xf0f0f0f0f3f3f3f3aaa0aaa0aaa0aaa0fffff0f0f0f0f0f0ffff000000ff0000ffccccccffcccccccccc888888888888ff00ff00ffaaffaaf0f5f0f5f0f5f0f5
  | 1, 15 => 0xfafa0000fafaaaaaaaaaaaaa000088cc88cc88cc88ccf0f0f0f0ffffffffffffff00ff00ff00fcfcfcfcf0f0f0f0ff00aa00aa00aa00ffff0000ffffcccc
  | 2, 0 => 0xcc00cc00cc00ccfa00fa00f000f000050505050505050588888888ccccccccfefefefefefefefeffff0000ffffaaaa0000000000ff00ff000000ff000000ff
  | 2, 1 => 0xff00ff0fff0fffffcc0000000000000f0f0a0a0f0f0a0afffff0f0000000003333333377777777f0f0f3f3f0f0f3f3ffaaaaaaffaaaaaaccffccffccffccff
  | 2, 2 => 0xff000000ff00ffaaff00ffaaff00ff00ff00ffffff00ffffffff000000ff3333333322222222ffff0000ffaa000000ff00ff00ff0000fffafffa00000000
  | 2, 3 => 0x5555555544444444aa888888aa888888ffff0000fff00000aaaaaaaaa8a8a8a8aaaaaaaaaaaa8888ffffffaa00000000ffffffff00330033ff00ffffff00ffff
  | 2, 4 => 0xfcfcfcfcfcfcfcfcff05ff05ff05ff05ffffccccffff00003322332233223322ffff8800ffff8800fcfcfcfc000000000f0f0f0f0a0a0a0a5555555550505050
  | 2, 5 => 0xf0f0f0f0f5f5f5f50f0f0c0c0f0f0c0cffaa0000aaaa0000cccccc00cccccc00000000000f0f0f0f0f0f0f0f0c0c0c0cffff3333ffff33333333000033330000
  | 2, 6 => 0xccccccccffffffff00000000ffffaaaaff00ff0055005500ffff0000ffff3333ccccccccddddddddeeeeeeeeaaaaaaaafffffcfc0000000000000000ffffff00
  | 2, 7 => 0x555577775555777700003333ffffffffffff0055ffff005555ff55ff55ff55fffffffffffffff0f0aaaaaaaabbbbbbbbccccccccc8c8c8c80000000055555555
  | 2, 8 => 0xaaaaaa88aaaaaa88ffff0000fcfc00000033ffff0033ffffcc888888cc888888ffffffff05050505ffff0000ffff0f0fcccccccccfcfcfcf00ff00ff33ff33ff
  | 2, 9 => 0x3737373737373737ffffeeee000000000033003300330033ff00aa0000000000ccccddddccccdddd4444444444444444bbbbbbbbbbbbbbbbf5f5f5f5f5f5f5f5
  | 2, 10 => 0xff55ff55ff55ff55ff00f000ff00f000000000003333333311111111111111113333333300000000aa000000aa000000ffcccccc00000000eeeeeeeecccccccc
  | 2, 11 => 0x3333ffff3333ffff3300330033003300ccccffffccccfffffffffafafffffafa00000000ffff0000faf0faf0faf0faf0fffffffffafafafafffff0f0fffff0f0
  | 2, 12 => 0xf0f00000f0fffffaa00ffffaa00ccc0ccc0ccc0ccc0fcfc0000fcfc00000000aaaa0000aaaaeeaaeeaaeeaaeeaa0000cccc0000ccccffccff00ffccff00
  | 2, 13 => 0xf0fff0fff0fff0ffffeeffeeffeeffeef0f0fffff0f0ffffffccffccff00ff00f8f8f8f8f8f8f8f8f3f3f3f3f3f3f3f3cccccccccc00cc00ffffffffffffff00
  | 2, 14 => 0xaaaaa0a0aaaaa0a0ffffffffffffcccc0000333300003333ffffffffffffaaaaeecceecceecceeccffffffffeeeeeeeeff33ff33ff33ff33ffffffaaffffffaa
  | 2, 15 => 0xa8a8a8a8a8a8a8a80055005500550055fffffffffcfcfcfcfffcfffcfffcfffcffffffff0000ffff0303030303030303fffffffffff0fff0fcf0fcf0fcf0fcf0
  | 3, 0 => 0xcc000000cc000000ffffffccffffffccfff0f0f0fff0f0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x501c0a0040181812004030200a0040181c0a004018180a0440180802004
  | 5, 0, 0 => 0xa80c04050228800c050703542a020f81400a1e02838161d5030141c0d0e283c0a180586d4061a028381aa0f010141c195018080a180ba8580c050702d42a140983824a030881416005018180a1005a83c0c090702d40606028001aa0303014180b5
  | 5, 0, 1 => 0x10cc1c2d1928c40405180bd406070283816a0f170145a005018180a0b16280c0c2b0702d4062a0283816a15078a450005018180a0e13a80c0c260702d41e060289448a1501014460b5078180a2200280c0c210702d42a0f0102400a1102838161c5
  | 5, 0, 2 => 0x18080a1806a8fc04051f04940c080283816a0f1e8144a245018440a0b1b280c0405000f142a3b0283816a03028b4003a5018e40c0505a80c0c05068d940602028e000a03030141c37507808662d1b283c6a051400140602198385aa030301416345
  | 5, 0, 3 => 0x18180a2d0028800c050702d42a0f2381468a0602838161c5010141c0b23283c0445070b541e022201400a03010141c4350a808100500283c042b070b5484060283816a03011000a005018180a0b00280c04050b9054061a0286016a022001400325
  | 5, 0, 4 => 0x78145a000da80c04050594d404050705c38a1e290141c0b5078180a5116a83ca0050702d41e02028009ea0308838164d5270084c2505a80c04050b80140606070349aa0f031300a005030141c0b25a83c0c052500141e020282c92a0f030144a485
  | 5, 0, 5 => 0x19840a0e05a80c0a0e0598141e062f8385aa150117824005078184c2505a80cba052e02d4060202838b6a152d014b20b50a8080a0b2c280c04052b8b54ac060283816a03030241c0b5018180a0b1b28fc041307049406550283816a0301014a80b5
  | 5, 0, 6 => 0xd0141c0b0e28541e050019940606029941aa1e2d0141c0d50301416000e2990b4050702d4061a0282c00a0f011145a0050501c0a0e05a83c0433070f1406020298c16a03010142e3650a9880a1014283c0c2d0013542a020501400a150180812005
  | 5, 0, 7 => 0x18180a5105a8180a0b1b071406023609416a030d01416365018080a2d1a283c042612891404400501400a03358141c0b5018080a0b20a80c0c6a0280142a69108c016a153401424005079400a0b00283c80470280140606028a000a15010141c675
  | 5, 0, 8 => 0x1818160026a854ea05380dd40602028b400a0303014ca0b50a80c8e0500280c0c740702d40a0e0586c38a1e2d0141c0b5398080a0e05a8548e05000c942a02108c05ea0f391c4e00b50a9680a0e37a9b80405168014da02198385aa153101450005
  | 5, 0, 9 => 0xa83c04053ea9f0b4050702d406061983816a03030141c1750a808263e09283cf6051400140611028381aa0303014f40050a8141c0b3ca80c0c130702d40606029e000a060702c9a1c5078080a0e3ba80c0a0e0b8e94ec060283816a032a81416365
  | 5, 0, 10 => 0xf1680a0b1b28541e0202a0d42a0f0120868a154091c0a005018440a0e05aa00b4050702d40606028381aa0f011000a3450791c0a003fa80c0c050709142a0f0101408a1e2d01416005368080a5716a83c04332b8b542a0f02838fca030302c6c4d5
  | 5, 0, 11 => 0x7808662d00280c0c050702d43c5a0702c9aa87030141c7a5018180a1805a9680a0e05a1942a0f0120800a030d0141c175018180a5705a854b4054280141e0202a1016a0302860163a5
  | 6, 0, 0 => 0xa83c04054582d82a0f0111c0a00607a2804050702d83c0f010141c0b6078181c0b1693581e5d030144a0b6078080a0b161fd9120f010141c0b60a80814050702d82a56010141c0b60a80c04090702d8620f010141c0b60a80c0405058d982a620101416006078084c0e059fd806020283816886
  | 6, 0, 1 => 0xa83c5c05070358060203014163660aa54b4050703582a94028385032607a4c0a0e059fd82a0f01014009260a83c04050724582a0f480141c0b60a83c0405090d182a0202a3c003260a8080a0e05a3982a0209838161264683c0c050703582a0f03014300b60a8080a0e05a3182a0f030141c486
  | 6, 0, 2 => 0x10141c0d191fd8ea0202838167f607808d4400280182a0f01015360b60a83c0a0e05a6982a99010141c0b60a80d2805070a182a0f13038163a60a9b404052b82d82a0f010984a0b64c00c04050702d82a0f010ccae0b64680c04050580181e97010141c0b64b00c04050702d82a0f10838163a6
  | 6, 0, 3 => 0xaa8c04050702d82a0f010841c2f60a83d2805140d981e930283816a26018080a0e069fd806a1030141c0b60a83c0a0b0028182a0f030141c0b60a83c0a0e05a7d8069e030141c0b60a83c04054e80182a0f0282c583a60a93804260702d81e0602839380b6078180a0e059e981e020282c687f6
  | 6, 0, 4 => 0x78080a0e1b9fd82a0f03014180b60a83d58050580182a0f010141cab60a83c04053c00182a0f550141c3865483c040505a9182a6902838600b6468080a0e0587187e0f010147c0b60aaa004050702d94e020282c007f60a83d4c0505a9582a0f010b4004d6018080a0e05a9180003010141c175
  | 6, 0, 5 => 0x18080a0e0586d82a03028381a3a60aab8b4050702d82a0f0283816ad60a8081c0b26a2180602028385a0d60a83c0a0e0599982a0f08814160060a83c0a0b1a0e982a0507034743260a9d40a0e058e981e02028346c7f61883c04210702d9520f010141c2d60a83c0c050802d82a0f03014000d6
  | 6, 0, 6 => 0xa83c28050703582a020283824b660a83c04055a80182a0f028386e3a60aad02805070499660301038164d6078080a0e05ac987e0f02838163a60a83c3405070358060602838162865883c04051680196003010141c0b60a83c04053d00182aaf010141c0b60a83c04050c05d82a0f3481416006
  | 6, 0, 7 => 0x5f03c0a25058e982a0f011957a0d60a83d78050702d82a0f030841c0b6078080a0e05aed82a020283816ba6079000a0e058e982ab901038164d60a8080a65068c982a020282c001c6078180a250580182ab4010141cb860a83d6e050702d82a0f0101424006079008e050702d82a0f028346c3a6
  | 6, 0, 8 => 0xa83c040505b1582a0f150141c0b60a9880405058d997c4e010144a0b60a8080a28000c98060507094163a6078080a0e05b1182a0f010141cc360a83c0c260702d81e020282c007f60a83c04056103582a0f608141c0b60a83d80053802d82a0301014ca0d60a83cba053802d82a0f010157e006
  | 6, 0, 9 => 0xa8141c0b500c982acc01014160060ab2c04050580180606350141c0b6018080c0e0593582aca030141c0b60aa980a70058c982a030101450006078080c050705d82a0f01015920b60a83c7a050702d82a0f531c4e00b66403c04050731d82a0f630141c0b60a83c0c05058b182a6d010141c0b6
  | 6, 0, 10 => 0xa93804050580191a0f03014300b60a83c0c05058d181e02028b4007f60a9d40c050702d82a0f01014ae0d6079f004050702d80440050141c0b65980c22050702d82a030283816a060a83c0a0b000e982a0f0101416cd6078180a0e058f182a0353014e00b64680c0405058d982a0f2381416006
  | 6, 0, 11 => 0xa83da4050702d82ad12d0141c0b66803c0c050702d82a023501400326188080a0e1802d82a0f0282c6ca060a80c0c050703582a0f010159e0b60a83d280e1413582a110283816326079ec04050580190e03030141c0b6079c804050703582a0f340141c0b60a83c0433070b582ace010c0164d6
  | 6, 0, 12 => 0xa83c04056b80182a03011a80a006010141c0b441fd81e02070349a7f60a83c0c05070dd99003010141c0d66b03c0c050580196202028385a3261f83c0c050702d82a0f010145e0060a83c040505b5582a03088141c0b60000c0c050580142a0f6a0141c0b66980c04050702d94e020282c6c7f6
  | 6, 0, 13 => 0xa83c04da028019a203030141c0b61f83c04130702d82a952d0141c0b60781880050702d8620f01014160060a83c2205058d996203010141c2d60a83c0405000f19b20f01014160060a9880a0e058a182a0f028b4003a60a83c72060282d82a0f010141cd860a83c0c05068d982aa7010141c0d6
  | 6, 0, 14 => 0xa83dba050702d82a0f070349a3a6010141c0b191fd9720202838167f65883c0405168d98000602838161c5018180a0e1282d82a020283816dc60a8080a3e058c981e0238838167f66d83c04051282d83c0f01014160060a83cd205058d997c0f030144a0b60000c34050702d42a0f010a41c0d6
  | 6, 0, 15 => 0x5980c0a0e058e982a0f0101416e260a83c04050709182ace34814600b6078180a0e05b8582a020282c6c1c60a83c04057003581e060289416366018080a0e059fd804050702c388860780c0c050703581e02028397edf64a80c0c050702d82a0f01014e03760a83c04050c03582ade010141c0b6
  | 6, 1, 0 => 0xab9804050702d82a0f01015ca006018080a0b0029182a050702c74326078080a0b1b1fd82a6201038164d60a83c04400280182a0f38838163a60a83c0c05058019c80f010141c0b60a83c045e058018060202839c60b60a91c0a0e058c982a0f010142e4160a83c34050c02d81e03088141c0b6
  | 6, 1, 1 => 0xa83c0a0e6bb9d82acb0101416366078180a0e0585d9520f010145a0060a80c0a0e058e982a0f0104c16006018080a0e058b580602028385a0065803c0a0e05a81806020283816a260a83c04050710d82a0f011941a4d60a83c04050703582ab4010141c1260a80c8e050702d82a0f028381a1b6
  | 6, 1, 2 => 0x4383c0405070b582a4e01014163660a8080a65058c99000f010141c0b60ab6c04054e02d82a0f030145a0060aba0b4050702d8060602838163a60a83c0a0b1b0e982a0f0a0141c0b607a500a0e141fd82a0f01014200d60a83c04280013582a0f01014180d6670080a30059fd82a0f2381416366
  | 6, 1, 3 => 0xa83c0405073b98000303014163650f0080a0e058c99da0f03014163660abb004050704982a0f01015840b6538081c0b269fd82a0301014ca0b6000541e47028014620202838163260abac0405073a981e7b01014163660a83c04655e82d81e0507094161b66b00c0c050702d806020283816e96
  | 6, 1, 4 => 0xa83c04330580182a0f010841c0d60a80c040b0013580606029e01c0b60a83c04f00702d83c03010141c0b60a83d800505bbd926050702c647f60a83c04050b80182a0f030381a4d66b03c0c05058d983c022d0141c0b60a83c04260709182a0f010145e3660a8081600268c986203010141c0b6
  | 6, 1, 5 => 0xabd004050702d82a0f031c41c0b65883c040e1693583c0f01014163660ab380405180bd82af301014600b60a83c04260703582a0f01015e40b60a83cd20e0593582a76010141c0b60a83de2050702d82a6d010141600607a50f605070a18069302838167f61883c0405058d982a03011b01c0b6
  | 6, 1, 6 => 0x78180a0e05b7d82a02029e0003260a80c0c050702d82a020702c9a1c6078181c250593599c3101014600b60a83c04050594d82a0f013dc1c0b6018180a0e3802d8060602839380b6018180a0e059e982a0f01015ec0067a83c0c050702d8000301014300b50a83c0405068b182a0f01014ae0b6
  | 6, 1, 7 => 0xa83c04051a03582a030104c1c0b60aa9c04050702d82a75010141c0d60a83c04052a02d99003010141c0b6078080a65069fd82a0301014f0006079ec0a0e058a182a0f010f8164d60a83c04054280182a0f7c8141c0b6078180a0e0c02d82a020983816326310080a0e059fd9f00202838167f6
  | 6, 1, 8 => 0x5f03c04051289182a0202848003261f83c04050703582a0301014f40060a83c04057f00182a0f010141c5b60a83c0a0b7e8e982a0f0104c163660a9880a0e058e980606290141c0b601809f8050702d81e02028a0007f60a83c04052b8b582afb290141c0b601809f4050702d9ac0f02838161b6
  | 6, 1, 9 => 0x780880050703582a02028382e326078180a0e05c0581e03030141c0b60a938040e0593582a5a02838170060a80c04050900182aaf01014163660a83c04050712182a0f010a4200b63d98804050702d82a022d014240060aa54b4050580182a020283816ff6018080a220702d81eb9030141c0b6
  | 6, 1, 10 => 0x18080a0b001fd8000303038164d5078080c050c02d80602028384a0d6078d404050702d82a03010141c1767d83c0c050702d82a0219838163265f03c04051283581e0202838168660a83cc2050702d8040505800647f6079ec040e0593582a0f02838166060a83c04057002d91a0302838163a6
  | 6, 1, 11 => 0xa83c04050041582a0f01014c60b60a80c7a050702d82a0f01014170460a83c04050b8d982a0f01194164d60a83c04051a0b182a0f0140c0a0060a8081636268c981e0235014007f60a83c0a0e0586d82a0f01014480060a80c04330702da040202838167f60a83c040e1793582a3d0283816326
  | 6, 1, 12 => 0xa83cd4470280182a0f01014200b60a83c04050003583c0f01038164d60a83c040505c2d82a0f014281c0b60a9b40405058d982ab401014240060ac2404050704982a0f010147c1260a83c0b0805c1d82a0505800743260a83c0433058d98620f01038164d60a83e0c050702d82a030102c6c4d6
  | 6, 1, 13 => 0x5883c0405070f182a62030141c0b60a83c040505c4d82b12010141c0b6078080a3e059fd82aa7498141c0b60a83c0a0e05c4581f10010141c0b60a83c0a0e05c3d82a030282c003a63943804050702d82a0f01038170d6010141c0b0e1fd806020282c5a0068603c0c050702d8e475010141c0b6
  | 6, 1, 14 => 0xa83c0a3e058e991a03030141c0b60abb0040509001a340f010141c0b60791c0a0e059fd82a0f348141c2f6658080a0e059fd82a2e02838163260a8141c0b1d071804050702c5a1c68c83c04050702d82b1802838171760ac58b4050702d81f1502838167f6079c80405070dda280f010141c0b6
  | 6, 1, 15 => 0x10141636191fd82a03010141c2465980c04050703582aca010141c0b60ab2c0a0e058e982a0202838483260aa54b405058d982a02028381a88601a980c050702d82a0f010141d1c60a83c0405058b182a0f01014002c6270080a0e059fd82a0f010141d1b60a80c5c050702d82a0f011e0004d6
  | 6, 2, 0 => 0x79ec0a0e058e980602910141c0b60aa048e050702d81e93030141c0b6018080a0b1b1fd82a0f01038172160a83c0405058d182a02028381a3260a80c0c050580182ab9010141c0d60a9d404050702d82a0f010141d2060a83c04050747d82a0f010141d1e6078080a65059fd82b1d010141c0b6
  | 6, 2, 1 => 0xa83e4c050702d82a05058d8743261f83c04050702da4a03010141c0b60a9b4040e0593582a0f028385e3a64680c04050705d82aa701014160060a83c040505c9181eaa030141c2d6078081600269fd82a03010141c0d60ac8c04050702d82a0f01014164160a83c0405120d982a0f012f41c0d6
  | 6, 2, 2 => 0xa9680a0e05a1582a0f01038172a60a83c0c051f02d82a0f010145a346078088005070018620f02838163a60a80c0a0b1b0e980602260141c0b60aca4040505ca182a0602838161c6018080a0b168d982a0f1c8080a0b60181a4e050702d82a0f010141a3660a83c0405070dd82a030d0141c0b6
  | 6, 2, 3 => 0xa8080a57058c982b2d030141c0b607808260e059fd80003010145a005078080a78001fd9520f010144a0b60a9680a0e9602d9b603030141c0b60780c0c050580181e0220014180b60ab3804051803580602028384a0b6018080a0e05cad82a0f03014a20b65f03c04051282d8001e2d0141c0b5
  | 6, 2, 4 => 0x1038164d191fd82a0f030141c2f69883c04050702d80672010141c0b6078080a0e05cc182a0f09838163a6589b40405070b581e7b030141c0b60a83c052f0702d82a952d038164d60a80c04052b82d82a0f01038172e65883c0433070b582a0f012081c0b60a83c04050580181e030d0141c0b6
  | 6, 2, 5 => 0xacd004050702d8da0202838167f60a83c0c5f0702d82a0f01016660b60a83c04059900182a0f01038484d67680c04050702d82a03030141636607808660e059fd81ecb030141c0b60a83c040516801806020702c9a7f65f03c04261282d9600302838163a6078080abf001fd81e02028382e7f6
  | 6, 2, 6 => 0x1818b4050702d82a9502838161d60a83c04050031d82a030702c9a3a607808660e058b582a0202838168860a83c04210580182a0202860163260a838164d1d0c981e02030145a0060aa9c0405058d982a03010a41c0b6078081636269fd82a6e010141c0b60ab2c04050705d82a0f9a8141c0d6
  | 6, 2, 7 => 0xa83c04059c82d81e02028385b3860a83d2829070a182a0f01114160060a8080a0e058c982ab9010141c0b60aa1c04050704982a4e1e8141c0b64680c34050702d82a0f01208162c65980c04050702d8060602838160d6078080b3705ba581e020283817366368080a0e058b582a0f0109816006
  | 6, 2, 8 => 0xa83c0a0e05d0182a0f010141d3f6078080a0e05cf982b3d010141c0b60a83c04090702d82a0f01014163665a00c0c050702d82b230101416006018180a0e0586d82a0f01014013c69d80c04050702d92a5a02838167f60a8080a00068c982a0202830163260a83c0405074e994e02028381a7f6
  | 6, 2, 9 => 0x18141c0b1d1fd82aa701038164d6a183c04050702d82a0f0101444006078080a0e069fd80a0e058e8647f60a83c04052c82d82ab4010147c1260a80c0c0e0593582b42010141c0b60780c0a0e0586d81e022001416006078080a0e121fd82ace01014600b60a83c04570593582a0f01016820b6
  | 6, 2, 10 => 0xab2c34050702d82a03498141c0b64a878b4050702d82a75011c41c0b60a83c0426058d982a0f238141c0d65880c0c050702d82b46010141c0b60aa4c0a0e058c982a4e010141c2460a83c28051f02d82a0f01084163660a83c04051289182a62010a41c0b60a8080a0e05d1582a0f01016880b6
  | 6, 2, 11 => 0x270080a0e1282d81e020295c167f60a9b404330702d82a0f01014ca0d60000c22050702d40003030141c0d50a83c046a028d182a0f01014cb4a60a83e6a050702d82a0f01016922c60a83c0548028018000f010cc1c2d55883c04052b8b582a4e010141c0d6018141c0b168e982a0f010141d476
  | 6, 2, 12 => 0x78180a0e0592982a95290141c0b60a90804050702d8000f011000a005018180a0e058b597c0f0101416e160abd00a0e058e982a0f029c0174d60780888050702d87e0fa60141c0b6078088005058d98060602838167f60a83c04000693582a0f01016960b60f03c040507035806060283816006
  | 6, 2, 13 => 0xa83c0405a800182a0f01014174f60a83c044c0280197c03030141c0b60a83c040b1a13583c03030141c0b6078080a0b821fd81e0202838167f6078080a0e0593d82a1e2d0141c0b60a83c040b1613582a0f01208163660a9b45c050702d81e0202860167f65883c0405070b5a9c0f010141c0b6
  | 6, 2, 14 => 0xc0c050702d42a0f010141c6f60a83c0405005519da0f01014175365f03c04250593582a0f01014f03460a83c0405a900182a0f23814180b60a83c040d1b13580606028381636653a4c0a0e059fd81f51010141c0b60a83c8e050700182a0f010cc1c0d6078080a00069fd81e0202830167f6
  | 6, 2, 15 => 0x2a0f01014ca0b60a83c04053280181e020289417556
  | 7, 0, 0 => 0xa83c0c050702c6ce15078080a0b1b54dc2a0f4f0141c0b1d38541e02ab0141c0b7000541e02058009ac15018080a780702dc2a0f010141c5c05b8003c0f010141c0b60a83c04050702d0aeb30a8080a0e058c9c2a0f010141c0b9c3b582a0f0101416367000c41e020283816c1501014f00e058c9c0015018080a0b1b33b42a0f0101416367
  | 7, 0, 1 => 0xac8541e020283816e15018080a0e3802dc2a03010141c9c05b854060202838167a70a83c04050702dfce15ac00c04050702dc2af5078080a0e05b8541e02029e0163670ad60045a0283816e0f010141c0b141fdc2a0202838e00b1938541e020283a580b75985406020283816e15531d404050702dc000f498141c0b3fb0541f57010141c0b7
  | 7, 0, 2 => 0xa83c04050702d10e154a83c040e05935c0015078080a780030541e02029c0163670ad601e020282c6ce15018080a0e05849c2a0f02838163a83b854040602838163270a83c04050706016e1507a980405070ddc2a0f010141c0b6fb854045a0283816127000541e060283816c15078081c2505935c2a02028381612193ac42a0f010141c0d7
  | 7, 0, 3 => 0xa83d72020283816e15078080a0e05d29d1a15078080a0b0038552c0f010141c0b70a83c04060282c6ce158c0080a0e058c9d7c15078f40a0e05b8541e02818141c0b70a80c04520283816e0f011a80a0e059fdc2a0f010141c0b1238559c0f010141c0d75983c06020283816e15078080a0b090d9c2a03010180a0e05b8541e94010141c0d7
  | 7, 0, 4 => 0xa83d4c020282c00e15079a88e050702dc2a0f010141c1005b8541e0202838170170a83c04050702c1ae150780c04050702dc2a0f010141c0006b8002a0f01014240060a83c04050703016e155a0080a0e05849c2a0f010141c0badb8541e022d0141c0b70a83c04050702e0ae150780ab4050702dd3015078080a0e05b8541e020283816327
  | 7, 0, 5 => 0xa83c040505801deed60a83c040e05935c1e03010180a0e05b8540405ae838163270005406020702c9acb10a83c04052b82dc000f0101416003fb056b80f010141c0b70a83c04050702d48e000a83c04050705d82a0f350141c0b1d38541e020702c9a3a70a83c040507034fee157d83c04050702dc2a0f508180a0e05b8002a020702c9a326
  | 7, 0, 6 => 0x541e050580074c1507d8004050702dc1e02028384a0b3fb856180f010141c0b70a83c04780702c9aeb00a83c04050702dc2ab4078080a0e05b8541e050702c74a070a83c04050702c36e156703c04051802dc2a0f010141c2d06b8002a0f0102c6c4d60a83c04050702ebee15078080a0e05d79c0015078f40a0e05b0002a6d010141c0b6
  | 7, 0, 7 => 0x2341e060283816c1507a5004290702dc2a0f01038161226b8541e0507094163a70a83c0405b103816e15078080a0e05d85c2a0f600080a0e05b8541e5d010141c0b74685404050702c64ebe0a83c040507091c2a0f01038e00b26b8541e02028381ac770a83c04050702c58e15078080a3005801c2a0f0149c0a0b003a541e0202838167f7
  | 7, 0, 8 => 0xa83c05640283816eb30a83c22050702dc2a0f010141c0bb1b80004050702c647f60a80d4c020283816e8d0a83c0405058d9c2a0f010141c0b8bbaf82a0f010141c0d70a83c0c6a0283816e15078080c0e05935c2aa6010141c0b1938002a952d0141c0b60aa541e050702c74e15078080a0e058d1c2a0f53008e20e05ba342a03010141c0b7
  | 7, 0, 9 => 0x541e060282c00cd30a83c04050702ded015078080a0e05b8541e020283817677000541e020283848cd6078080a0e059fdc2a0f530080a0b1b3856cc0f010141c0b70000c04050702cfec15078080a0e068d9c2a0f310080a0e05b8554e0202838167f70a83c04050759416e0f010141c0b1d1fdd6215078080a0e05b8541eaa010141c0b7
  | 7, 0, 10 => 0xa80a4e050702c64e000a80c0a0e058e996215078080a0e16b8559c0f010141c0b70000c04050702c5ac0f01014f00e059fdc0015078080a0e06b0541e020283ad20b74a8781e020283816e000aad004050704991a0f018080a0e05b8002a050702c74326640541e02028381ae1507a4c04050702dc000f0101416363fb2f81e02028384a0b7
  | 7, 0, 11 => 0x5a0fc1e020283816f58078080a0e059fdc2a0f010141c0b0038541e02b50141c0b75383c04050702cfee000a83c0a0b1b0e980015078500a0e05b0541e06028384a0b70a80c0405070c016e150180a4e050702dc0015078680a0e05b055d60f010141c0d70a808b405070c016e156883c0c050702dc2a0f4a0080a1005b8540405070c016327
  | 7, 0, 12 => 0xa83c04050580148e0f010180a0e059fdc2a0f015b40a0e05b8541f6c010141c0b70ab6c06020283816e15078080a0b00035c2a0f018080a0b003acc2a0f02838163a7078080b370702cfee150780ad6050702dc2a0f011680a0b0038541e0293814163670a83c04050702cfee154a83c0c050702dc2a0f01014160019383c0405071c0167f7
  | 7, 0, 13 => 0xa83c0c050702c74e1507c2404050702dc1e02030141c0b16b856e00f010141c0b70a83cf6020283816e000a83c04052b82d82a0fb78141c0b1d38541e050702c243a70a83edc020283816e150780a900507035c2a0f01016640e05b8541e0202838162d70a83c0405070b400e0f010141cbf059fdc2b58078141c0b1d38541e9e010141c0d7
  | 7, 0, 14 => 0xa83c9c020283816e1507dc404050702dd7c15078080a0e05b8541ec001014160070a8781e020283816e15078080a0e06ba9c2a31078080a0e05b8002aa7010141c0b60a83d96020283816e00078081c0b269fd82a0f010141c2806b8541e020283816e970a83c04050702d8ee1507a98040e05935c0015018180a0e05b055680f0101416007
  | 7, 0, 15 => 0xa83c046a028381ae15078080a0b1b0c9c2a03010141c0b06b8001e03030141c0b60a83c04050702c6ce15ac03c0c050702dc2a0f010141c0b9e38002a0f01014300b60a83c04810283816e1501808b4050702dee415078080a0e05b8541e020282c003470a8080a0e0583464ea90a83c04050702dd6615078180a0e05b854045a0283816327
  | 7, 1, 0 => 0xa83c04fc0283816f740a83c04050702dc2ab4010141c0b193a341e0202838167f70a83c04fa0283816e15078080a0e4782dc0015078141c0b0db0559c0202838600b70a83c0405b983816ec80a83c04050702dc2a0f01014160d1b38541e0602838161270a83c04050702c6ee15078141cd7058e9c2a0f011680a0b1b3ac42a0f0101416007
  | 7, 1, 1 => 0xa83d4c050702c74e150780ad60505801c2a0f0101416361638541e020282c007f70a83c0405070941ae155a03c0405058d9d1a15658080a0e05b83d4c0202838167f70a83c04051103816ebe0a83c04260702dc2a0f010141636af38002a0f01014200b6000541e02028001ac155a00c04050702dc2a0f010141c0bbab8002a0f01014180b6
  | 7, 1, 2 => 0xa83c0405070a000e154a0080a0e058c9c2a0f011681c0b26b8541e020283817777bb0541e020283816e15078080a6507035d6215018080a0e05b8541e020282c5a0070780a4e050702cfee000a83c0405058b196215010141c0b19385404050702c656370a83c05480283816e1507a500405070a1c2a020283816328bb8552a0f010141c0d7
  | 7, 1, 3 => 0xa8080a0e0580064e000a83c0405070dd8003f078080a0e05b3582a0f010141c0d70ab3806020283816e000a80c04050703582a0f010141c0d1d38541e020283816ea70a83cda020283816e000a83c0405058d182a034a0080a0e05b8002a02028381a32600054ea020283816c15078081c0b06935d6215078080a0b1b38541e020283816287
  | 7, 1, 4 => 0xa83c0405058006ce150780ad405058d9c0003010141c2505b0541e0202838161d7078080a0e059fdbee15018080a0e059fdc00be078080a2505b0541e02350141c007548541e020282c00e15078080a7807035c2ab4078081c0b26b8001e02200141c0b60a80c04050702c00e15010141c0b191fdd7c15078080a0b0038002a0f010141a366
  | 7, 1, 5 => 0xa83c0405058b46ce15078080c0507035c2a03010141c0b0e38002a0f0101416006468541e02028382ee15078080a0e05de9c2a03010141c0b16b8552a0f2d0141c0b70a83c04050752416e15078080a0e38035ef215078080a0e05b8541e02910141c0b70a8080a0e058b464e150780af0050702dc2a0f0101416363fb8541e0235014180b7
  | 7, 1, 6 => 0x78080c050709416e154a83c04050702dc2a0f010141c0ba93af82a0202838163270aa50c4020283816e15078141c0b1d0c9c0015078080a2d0030541e02028384a0b70a83c04050702e56eb10a83c040e05935c2a0f011a40a0e05b83c04050702c1a7f7078080a0e059feb6e15078080b500702dc2a0f011300a0e05b83c045a02838167f7
  | 7, 1, 7 => 0x5572020283816c15078081c0b00135c2a0f01014ca0b06b8016603010141c0b60a83ee2020282c6cebe0a83c0405058d9c2a0f01014ca0e05b85404050702c6c3270005404050702d10c000a83c040e069359680f010141c0b3fb8541f7c010141c0b70a83c04050702ea8e1507a78040505801ef615010141c0b193af82a03010141c0b7
  | 7, 1, 8 => 0x468541e02028381ae15078080a780702dc2a0f01014f00e003ac41e0202838167f70a83c040e058b49ae15078180a0e058c9c2ae8078080a0e05bdf42a0f010141c0b7000541e020282c6cc15078080a0e05d4dc1e02351000a0e05bb582a0f010141c0b70a83c0405058a000eed0a83c04050702dc2a0f01038164d3fb8002a020283816326
  | 7, 1, 9 => 0xa83c040e058d89ae1507808a4050702dc2a0f010141c0baab83c04050702c007f70a83c0405072fc16ebe0a83c040e05935c2a0f010156a0e05b8541e0202cdc1c0b70003c040507034fecb1078080a0e058b5c2a0f010141c7005b8541e0202838167a70a83c046a0282c00e15078080a0e05df9c0015670080a3005b0541e0202c201c0b7
  | 7, 1, 10 => 0x5f03c04050702cfeed00a83c04050702dd1a15078080a1805b8541e0235014163670a83c04050702c78e0f010141c0b3fba5c2a0f550180a0e05b8541e02028381700707a98e4020283816e000a83c04053283582a95078080a0b00383c04050702c5a7f70a83de6020283816e15078080a2505801c2a0f0149c0a0e06b8541f18010141c0b7
  | 7, 1, 11 => 0x3c04050702cfec1507808b40507035c2b81078080a0e05bac42a6d010141c0b70a83c04050703694eb10a83c04330702dc2a0f01014f00b0038541f80010141c0b75f0541e020289416e150780880050702dc1e020283816363fb801620f010141c2d60a83c04050702efee15078080b49058d9c001507808d4050033582a0f0101416007
  | 7, 1, 12 => 0x15078080a0ec102dc0015078080a6505b0541e0202838ae0b70000006060283816a15078080a0e0585dc00150791c0a0e05b0552a0f010141636707809f8050702cfee15078080a0e05bbdc2a0f010141c0b70b8541e020289416367
  | 8, 0, 0 => 0xa83d3c020283816e000a83c04050702d82a0f010141c0b1b3af82a0f010141c0b70a83c04050702c5ae15078080a0e059fdc2a0f010141c0b0038559c0f010141c0b7000541e02028381acb10a83c04050702dc2ab4078080a0e05b8541e0202838160d70a83c06020283816e1507808b4050702dc2a0f010141c0b1938002a0f030141c0b6
  | 8, 0, 1 => 0x2a0f0149c0a0e05b8001e0202838167f6468541e020283816e000a83c040e0593582a0f010141c7005b8541e02029e01c0b7000541e020282c6ccd60a83c04050702dc0015010141c0b1930552a0f010141c0b70a83c04050709416e000a83c04050580182a0f011a80a0e05b8541e020283816287
  | 9, 0, 0 => 0x2a0f010141c0b6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 67
  | 9 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfaaff156810faaff156810af8f8cfd6ef57777fbbffffffaa256900faaff17f878ffaffdffeff45555fab7ff
  | 0, 1 => 0xfffaa27ff80cd5d5feb7ffa8888044000cd5d5feb7ff57777fbbffffffaa256900ffffaefffeffffaa27ff80
  | 0, 2 => 0x57777fbbffffffaa27f900ffffffd6910faaff17f878af8f8cfd6ef5772223bf80faaff17f810cd5d5feb7ff
  | 0, 3 => 0xfffaa27ff80fffff35691005555f807ff00055da96ff05500ea97effaaff17f878a888806d6efcd5d5feb7ff
  | 0, 4 => 0x57777fbbfffaf8f8cfd6efcd5d5fc211057777fbbfffcd58026b780df7f7fd2910af8f8cfd6effffaa256900
  | 0, 5 => 0x57777fbbffffaaff17f87857777f9291012222010800af8f8cfd6effaaff17f810af8f8cfd6ef5227713b878
  | 0, 6 => 0x57777fbbfff32a2a014800ffffffd6910baaaa054800af8f8cfd6ef00055d8007fffffffd6910cd58026b780
  | 0, 7 => 0xffffffd6910cd5d5feb7fffaaff17f878a888806d6effaaaacff80705500e80787fffffffffff52277112810
  | 0, 8 => 0xfaaff17f87800055da9690af8f8cfd6efffffffd6910a8888044000fffaa27f90045555fab7ffffffffd6910
  | 0, 9 => 0x296effffaa27ff8050707302910fffffffffff00055d8007f57777fbb97832a2a03deef57777fbbfff
  | 0, 10 => 0xcd5d5feb7fffffaa27f900faaff156810cd5d5feb7ff32a2a014800faaaa056800cd5d5feb7fffffff356910
  | 0, 11 => 0xaf8f8cfd6efaf8f8cfd6effffffffffffc80d514201057777fbbffffaaaa07f800cd5d5feb7ff32a7fd9487f
  | 0, 12 => 0x5772223bf8005500e80787eddddfef7fffffff356910cd5d5feb7fffffaa27ff80faaff15681005500e807ef
  | 0, 13 => 0x57777fbbffffffaa27ff80fffaa27ff80af8f8cfd6effaaff17f878ffffffffffffaaff17f878faaff17f878
  | 0, 14 => 0x57777f92910fffaa256900fffaa27ff80af8f8cfd6effffaa25696fffffffd6910af8f8cfd6efc80d516b078
  | 0, 15 => 0x296efadd88ec478765d5dfaf7fffffff356910ffffffd691057722212900055553007f8df7f7ffbfff
  | 1, 0 => 0xfffffffffff00000ca96ef5777733bff8cd5d5fc21109a2a2050800bfafacfdeeffffaa27ff80ffffffd6910
  | 1, 1 => 0x57777fbbfff00055d8007ffffffffffff00055d8007fcd5d5feb7ffffffffd6910ffffffd691000055d80010
  | 1, 2 => 0xfffff356910fffffffff90fffff37fff8ffffffffffffaaff17feffa888804400057777fbbffffaaff17f810
  | 1, 3 => 0x5500e80787ffaffdffeffdf7f7ffbfffcd580242100cd5d5feb7ff05500e80787fffaa27ff80fffffffff90
  | 1, 4 => 0xfffaa27ffeffffffffffff37f2ae94f8745555f82110fffaa27ff8000000029068ffaffdffeff05500e80100
  | 1, 5 => 0xfffaa256900fffff37fff805500e80787faaff17f87857777fbbffffffffffffffffffffffffffffaa27ff80
  | 1, 6 => 0xfaaff17f87f00000000000df7a227bf80ffffffffffffffffffff90000000296effffffffffffffffffd6f97
  | 1, 7 => 0x57777fbbffffffffffffffad8d8ced6effaaff17f878000000296ef00055d8007ffffaa27f900a88dddc407f
  | 1, 8 => 0xa8888044000faaff17f87845555fab7ff000000296efa8888044000eddddfef7fffaaff17f878fffffffffff
  | 1, 9 => 0xcd5d5feb7fffffffffffff32a2a014800fffaa27ff80fffaa27ff80fffaa27ff80cd5d5feb7ffffffffd6910
  | 1, 10 => 0x57777fbbfffffffffff97832a2a014800faaff17f878fffffffff90faaff17fefffffff37ff90ffffffff910
  | 1, 11 => 0x296effffaa27ffe8faaff17f87800055d8007ffffffffffffffffaefffefffffffd6910a8888044000
  | 1, 12 => 0x5500e80787fffaa27ff80df7f7ffbfffffffffd6910cd5d5feb79032a2a01480032a2a03deefeddddfef7ff
  | 1, 13 => 0x4005512b07857777fbbfffffffffd6910ffffffffffffffaa27ff80a8888044000000000296effffffffffff
  | 1, 14 => 0xaf8f8cfd6ef57277dbbeffffffaefffeffffaa256f80fffffffffffcd5d5feb7fffaaff17feffaf8f8cfd6ef
  | 1, 15 => 0x55d8007f57777fbbf9045555fab7ffaf8f8cfd6effffff37f978efdfdfff7fffaaff17f878fffaa27ffef
  | 2, 0 => 0x5500e80787faaff17f8780000000000045555fab7ffffffffffffffffaa27ffef0000000068700000c80007
  | 2, 1 => 0x5500e80787fffaa25690050707302910ffffaed690032a2a014800af8f8cfd6effffffffffffcd5d5feb7ff
  | 2, 2 => 0x55100078fffff37fff8faaff17fef8ffffffd691732a2a014800fffaa27ff8005500e80780ffffffd6910
  | 2, 3 => 0xa888804400057777fbbffffffaa27ff8057777fbbfff57777fbbfffffffffd6910ffffffd6910faaffdff87f
  | 2, 4 => 0xefdfdfff7fffaaff17f878fffffffff9032a2a014800fffff37fff8efdfdfd611050707302910a8888044000
  | 2, 5 => 0xaf8f8cfd6ef50707302910fffaa27ff80cd5d536b7f80000000000050707302910fffaa27ff8032a2a014800
  | 2, 6 => 0xcd5d5feb7ff000000296effaaff156810fffaa27ff80cd5d5feb7ffdf7f7ffbfffffffffd6910000000296e8
  | 2, 7 => 0xa8888044000000000296effffaa27ff80add88ec4787fffffffffff57777fbbfffcd5d5feb7ff00000000000
  | 2, 8 => 0x57777fbbffffffaa27ff8000055d8007fcd5d5feb7ffffffffd6910fffaa27ff80cd5d5feb7ff05500e80787
  | 2, 9 => 0x32a2a014800ffffffd691000000000000faaff156810cd5d5feb7ff8808004000077f7ffbffffaf8f8cfd6ef
  | 2, 10 => 0xfaaff17f878faafa07f868000000000002080800400032a2a0148005222203b800ffffffd6910df7f7ffbfff
  | 2, 11 => 0x32a7fd9487f32a2a014800cd5d5feb7fffffffffffff00000029680ffaffdffefffffffffffffffffaefffef
  | 2, 12 => 0x5100010fffff37fff8cd0d5deb6ffefda827f78000055d8007fdf7f7ffbfff00055d8007ffffff37fff8
  | 2, 13 => 0xafdf8efd7effffffffffffaf8fddfd6ffffffffff978efdfdfff7ffbfafacfdeefcd5d5feb178ffffffffff8
  | 2, 14 => 0x57772ebbfeffffffffffff00000000000fffffffffffdf7f7ffbfffffffffffffffaaff17f878fffffffffff
  | 2, 15 => 0x47575fbb7ff00000000000ffffffffffffffffffffffffffffd697f10202000800fffffffffffef8fddff6ff
  | 3, 0 => 0xc808006b000fffffffffffffafacffeef
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfb000000f00ff0000000f8f8c7c66600000383199fff00000000f00ff07f8780f8fbc7c66600000383199
  | 0, 1 => 0xfff0007ff80cc4c4be35ddfcccc8644440c0c0be35dd0333379bbbb0fb000000000fbf8c7c6660fb0007c600
  | 0, 2 => 0x3333798222f330007f800ffffff80000f003307f8380f83047c6220330001bb80f00ff07f800c00c43e31d9
  | 0, 3 => 0xcff0007ff80fffff0000000fffff807ff000ffffffff0ff00fffffff00ff07c060fcccc81bbbbcc4c4be0444
  | 0, 4 => 0x33003831990f8f8c60444cc4c4b8000003333783199cc43b4635a2cf7f7f800000f8c087c644fff00064400
  | 0, 5 => 0x330039bb99f00ff01b8380333378000003333418a220f830418222f00ff063000030f847c2620003301b838
  | 0, 6 => 0x3339b9b933b3b41ca22f00ff380000fffffc7ce660f8f8c18222000fff8007ffffc4b80000cc400063580
  | 0, 7 => 0xfff33780000cc4003e3599f00ff063058fcccc87fffff0000fff8070ff00f80787fc4c4be35dd00033000000
  | 0, 8 => 0xfb07f878000ffffff800f8f8c00000cfffff80000fcccc867dddfc40007f800000003800000fbfbf80000
  | 0, 9 => 0xf040407fffffff00063580f07073839990fbfbffc666000fff839ff0333379b83833b3b4635dd00033383199
  | 0, 10 => 0xcc4c4b83199fff0001b800f00ff01c820cc4c4be35c433b3b41fbbbf0000000000c00c4383199f00ff000000
  | 0, 11 => 0x30f84182220f80007c600fc4ffbe35ddc00c40000000333379bba2f000007f800cc4c48635dc33bc4b9ca5d
  | 0, 12 => 0x33cc81bbc4fff04f80787fccccbe75ddfffc40000000c0c0be0444f330007fb80f00c40000000ff00f807ff
  | 0, 13 => 0x333341bbbafff00003180fff0001bb800f8c0860444f00ff07f8600fbfbfffffff00c407f858f000007f818
  | 0, 14 => 0x33337e4444f3300000000fc40007fd800c0f8860444fff0000007ffc4ffb800000c0f887c464c00c4063058
  | 0, 15 => 0x7fffff33cc7e43c330808387199f33ff000000f33ff780000033000000000ffff0007f8cf7f7ffbfff
  | 1, 0 => 0xfff3379bbbb00000ffffff0333301bbb8cc4c4b9ca22cf7f7c78e660fbfbc7ce660fb0007ff80fffffc00000
  | 1, 1 => 0x33fff9bbff000fff8005dfffffffc666000ffb8007dfc4c4be35ddf3333780000fffffb80000000fff80000
  | 1, 2 => 0xfc4ff000000fff337fff80fffff07fff8f33ff7ffbfbf00ff07fffff00cc0640400303379bbbbf003307f800
  | 1, 3 => 0xff00f80606ff8ffc7fe7ecf7337fbfbbcc400000000cc4c43e35d90ff00780783fff0007fd80ffffffe3580
  | 1, 4 => 0xfff0007fffffc4ffbffdfd3ff3bf9cfa700000380000ffc0007ff800000007f878ff8ffc7c6660ff00f80000
  | 1, 5 => 0xfff0001ca00fffc407ffd80ffccf807c7f00ff0030180333379bbbbf33ff79bbbbffffff83199fff0047ff82
  | 1, 6 => 0xf00ff07f87f000cc800044cf70007bf80fff337fffbbfffffffff800000007fdfdffffff9bbbbffffff80787
  | 1, 7 => 0x33337fffffffffffe35dd0c8c8864444f00ff07b878000cc87ffff000fffe447ffff0007f800fccfffe447f
  | 1, 8 => 0xfcccc800000f00fb07f878000c4b831dd0000007fffffccc4864444fccccbe35ddf00f707f878f00ff3ff9f9
  | 1, 9 => 0xcc0c4be35ddfffc4bfffdd33b3b41c222f000007f980fff0007c600fc400063580cc4c4be3599ffffffe4444
  | 1, 10 => 0xff33f9bfbfffffffff8783ff3bc1ce26c00ff07f878ffffff9bb80f00ff07fdfdfffff07ff80ffffffff800
  | 1, 11 => 0x1bbbbfff0007fff8f00ff07fc7c000fff8003bfffc4be35dd0fbf8c7ffe6fff00380000fcccc87ce66
  | 1, 12 => 0x3300780383fff0007ff80cf7c4bfbfddffffff80404cc4c4be358003b3b41ca2233b3b47fffffc4ccbe75dd
  | 1, 13 => 0x301803b3379bbbbffffff9ca22fff003fff99fffcc87ffc4fcc00064400000000635ddfffffc7fffe
  | 1, 14 => 0xf8f8c7ce660303341ba3affff8c7c666fff00000780fc4c4bffdddcc400383199f00ff07fbfb0fcf8c7c666
  | 1, 15 => 0xfbf8007f0333379bb800c400b8359d0f8f8c7fffffffff07f878cfcfcffc666f003301b838fff0007ffdd
  | 2, 0 => 0xc400b80585000fb07c060f0404000000000003e35ddcfffffffffffff0007ffbb0000000078700000f80007
  | 2, 1 => 0xff00f83f9ffc400000000f0703383999ffff8c0000033b3b47ce660f8fbc7c666f33337ffbbbcffc4fe37df
  | 2, 2 => 0xff000078f33ff07fbf8f00ff07fff8ffffff8000733b3b418a22fff0007fb800ff00f80780ffbfff80000
  | 2, 3 => 0xfcccc8604440000039b999fff0007fe000333379b3bb0333379bb99fffff780000ffffff80202f00fffff87f
  | 2, 4 => 0xcfcfcfff7fff04ff07f878fffc4bfff803333b41ca22fff0007ff98cfcfcf80000f0707383999fcccc864444
  | 2, 5 => 0xf8f8c7c666f0704383999f330001bb80cc4c40635d800000003999f0707383199fff3b47ffa233b0001ca00
  | 2, 6 => 0xcc4c4bfffff0000007ffbbf00ff064040fff0007ffa2cc4c4be75ddcf7f7f9bbbbffffcf800000000007fff8
  | 2, 7 => 0xfccffc644660003b47fffffff0087ff84fffccfe47c7fffffffffe60333379fbbbcc4c4be35dd00000064444
  | 2, 8 => 0x333339bbb9fff0007f78003bfff8027fc00003e3199ffffff80000fff0007ff99cc4c4be3ddd0ff00f9cfa7
  | 2, 9 => 0xf3f3f41ca22ffff7f8000003b00400202f0033000000cc4ccbe35ddcc4c486044433b3b79fbbbffcfcc7c666
  | 2, 10 => 0xfccff87fc7cf00f807f8600000001ca223080800400033b3b4000000000001b800fc4c4b80000cf7f7fe35dd
  | 2, 11 => 0x33bfff9ca7f3003b01c820cc4fffe35ffffffbffffff0000007ff800f8fbc7fe7efffffffffffffff8c7ffe6
  | 2, 12 => 0x7380019fff3307ffb8cc0c486345ccfc0007f7800003378003bc33f77fbbfb000c4b8005dfc4ff07fdf8
  | 2, 13 => 0xfff8ffc7e7ff7ffffffff0f8ffffc67ffc4ffbff8780f8f8fff7ff3fbfbc7ce66cc4c4be3058ffffffffff8
  | 2, 14 => 0x333041bba2fffffffffdd0003b400022fffffffffbbcc4f7bfbdfdfffffffbffff3bff47fa7afffff7ffffb
  | 2, 15 => 0x303079b3bb0cc00800404ffffffff7ffffcffffffffffffff8007f30303000800ffffffffe7ecf8fcc7f67e
  | 3, 0 => 0xc0000063000fffffbffffdff8f8c7fe66
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 44 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 44 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 387 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 387 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 387 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 387 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 9 0) :: stateWiresD n (ids >>> 9)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 9 0) :: stateWiresS n (ids >>> 9)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 49
  | 6 => 113
  | 7 => 100
  | 8 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x46e0ef15
  | 5, 0 => 0xfcea26f2e7f97a17e2ef9b28de56981fd272f572cf1b67c7cd4de866c4296e69c2e5e368bade710db2f70efea4c89bb3a301d42f9cf91ff388d32c777ec86a41793eb5f378f95c1f77ab376573b044516c66792d672d31b4624762f25581350d53534ba6528f64a04d99d2fe4cef377d484cd72845aaaad83d7071e73b633183393a05303661b93c324ee81d2c8e515121c99be31f532a32176280d615eca69b1215c2f70d504e5f0d4762a50d00ff8f0cc6c2b90a25d7b3093fe8ca07093d2d01b2583f
  | 6, 0 => 0x74391d8f6ff14a9a6fa458616d5d4dc16c195fe569904ec966595b056539ae4661d2dd3a60956ca75f16df6a5e71f8f65dc250ec5ce0e9ea5c32b0175b3a8c0058bcfd235884b1ee56a2159b504385ab4ecd1a174ebab38c487d7dca47a969a6471c669144e3171542ed00d2419260b74159824437e92e0f37a5ab2f35389f97344e166f310d147d2f6254932baf016a2729c0b122ec160b21f40ce01e586d1a1dbda0291c4478291ae554351a51ae601883616415a08cd713b13c8e0feca8e60f39231c0ea563de0c31198a0b0530bd0a5a9dcf09e3ba1b071ebcc6070b6e2704d6122403d6c52b02e8500f02d338cd018fecda00fc1f050084b00c0010041b
  | 6, 1 => 0xfe0b0780fdaefc54facfb439f914bcf6f3c7c120efb6eba6e9017511e4107bb6e0b0c46fdef653ebddfa236fd8078597d7e25a0bd43a869fcffaf7fcce87c2eece6ec8f4cdf2ef4bcc7d1510cace142ac406c3f6b9b64bb4b60e55c3b5a0c1abb1aef003b1a7c4f6a8fc3611a70aed3fa5e97c41a406231d9c641bc59b27740c952250039189c5c79180cfe58e7d29d38e6a85208e26e5f78e0be2db86eeafff8577d88582f3bceb80d7cbd17b901b097a1a3cad793fe7b779200ff0772d50a8752c5d27
  | 7, 0 => 0x8a713de387263362868b667184d2c17583b31a7d831991367b901b097a5ac63379200ff078ba6f2e77cbd182764d3db5748bed826ca48b736bf88c416bbf6b7e69904ec9690b0d3968f8c50e68c0f37f679e3ab86640f86d64bb1a6863d8096f5ab5abb1560409b254bb11625310cae852652dd551646639509cfade4f1c75a54c50a0f3481a343c45d1eda14541e84844efaef642a809fe3d084ce73b9517d9366d394b2e33593e2ad2a9b4292e66d924bad1af2232fccd20bd10b41e586d1a1bf4df6719e4b47719b15e681983ef5b18b98c2017c2485d17802805147be17a14445611122bc8a911c9fc59100de95a0feca8e60d359d66021cff93012250d3
  | 7, 1 => 0xfe971ab2fa359d84f92dd199ec58a0dbeac36ef1e5f2c308e45de151e1f09bdddf1b03fdde7c5035dc5b1b28da5e734ed43a869fd358ca24d0e21cd5c972257ac3d35428c18ac36bc11b76cfc060a091bf95a982b9653685b5e0fc76b19e29acafe37ca7aba7945fa6bea6629dc0a26d9c0a3ca09437159c92a935378ff96af68f8b65ae8e72c8808b9a7c8c8ac1d328
  | 8, 0 => 0xfe971ab29437159c8ff96af644efaef63d084ce7
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x9435100300
  | 5, 0 => 0x1100200004010c2000043100200003008020000431082000020040200001010020000431082000043104200004004020000431042000001080200004010120000019002000043108200004010c200004000e200004310820000100c0200004310420000101002000042100200004210420000059002000015100200004110820000431002000035100200002004020000431082000030100200004000a200
  | 5, 1 => 0x4004020000411002000001100200000108020000059002000040500200001010020000101002000040006200002004020000200402000010100200004210c200004210c20000300402000043104200004010c200
  | 6, 0 => 0xc01000000104100000010810000000000000043108200004310820000000061000000000000000010c1000000100100000000e100004210420000001081000000040100000000a100000000000000000000000000040100000010c10000000000000000000000000010c1000000006100000000e10000000000000000040100000010c100000000a100000000000000001001000000080100000000e100
  | 6, 1 => 0x1210000000000000000100100000004010000001001000000000000000008010000000061000000104100000010c10000000061000000080100000010c1000000000000000010410000000000000000012100000010010000000401000000100100000000000000000401000000100100000000210000000401000000012100000010c1000000108100000010c100004010120000000801000000012100
  | 6, 2 => 0x10010000001041000000100100000000610000001081000000040100000008010000000000000000104100000000210000000121000000040100000000a100000010c100000010010000000021000043108200000000e100004010c2000000100100000000210000001041000000100100000000210000001001000000000000000000000000000041000020040200000000000000000000000000100100
  | 6, 3 => 0x4010000000021000000012100000010010000000801000000100100000004010000000401000000006100004004020000001001000000004100004310820000000000000043108200004210c2000000000000
  | 7, 0 => 0x6100000010c1000000000000000000e1000000000000000000000000000000000000000000000010810000000401000000000000000000000000000801000000000000000000a100000000000000000401000000000000000000210000000000000000012100000000000000000000000000012100000000610000000000000000002100000010c1000000000000000000e10000000000000000108100
  | 7, 1 => 0x1001000000000000000010c1000000000000000000e100000001210000000000000000000000000000000000000000000000000000000000000000000401000000040100000000000000000000000000000000000000a100000000210000001081000000006100000000000000000021000000000000000000000000000000000000000000000000a1000000000000000000000000000000000000002100
  | 7, 2 => 0x121000000000000000000000000000061000000000000000000000000000000000000000000000000000000000021000000104100000001210000000401000000012100000000000000000000000000040100000000000000000000000000000000000000000000000000000000000000000010010000000000000000000000000000610000000000000000000000000010c100000000e1000000006100
  | 7, 3 => 0x0
  | 8, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_59 roots_59 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 40 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5_176 : ∀ i, 176 ≤ i → i < 188 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 176 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 188 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split z5_144 (range_split z5_160 z5_176))))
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
private theorem z6_160 : ∀ i, 160 ≤ i → i < 176 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_176 : ∀ i, 176 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 208 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_208 : ∀ i, 208 ≤ i → i < 224 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_224 : ∀ i, 224 ≤ i → i < 240 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_240 : ∀ i, 240 ≤ i → i < 256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_256 : ∀ i, 256 ≤ i → i < 272 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_272 : ∀ i, 272 ≤ i → i < 288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_288 : ∀ i, 288 ≤ i → i < 304 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_304 : ∀ i, 304 ≤ i → i < 320 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_320 : ∀ i, 320 ≤ i → i < 336 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_336 : ∀ i, 336 ≤ i → i < 352 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_352 : ∀ i, 352 ≤ i → i < 368 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_368 : ∀ i, 368 ≤ i → i < 384 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_384 : ∀ i, 384 ≤ i → i < 400 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_400 : ∀ i, 400 ≤ i → i < 416 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_416 : ∀ i, 416 ≤ i → i < 432 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_432 : ∀ i, 432 ≤ i → i < 448 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_448 : ∀ i, 448 ≤ i → i < 464 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_464 : ∀ i, 464 ≤ i → i < 480 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_480 : ∀ i, 480 ≤ i → i < 496 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_496 : ∀ i, 496 ≤ i → i < 512 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_512 : ∀ i, 512 ≤ i → i < 528 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_528 : ∀ i, 528 ≤ i → i < 544 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_544 : ∀ i, 544 ≤ i → i < 560 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_560 : ∀ i, 560 ≤ i → i < 576 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_576 : ∀ i, 576 ≤ i → i < 592 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_592 : ∀ i, 592 ≤ i → i < 608 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_608 : ∀ i, 608 ≤ i → i < 624 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_624 : ∀ i, 624 ≤ i → i < 640 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_640 : ∀ i, 640 ≤ i → i < 656 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_656 : ∀ i, 656 ≤ i → i < 672 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_672 : ∀ i, 672 ≤ i → i < 688 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_688 : ∀ i, 688 ≤ i → i < 704 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_704 : ∀ i, 704 ≤ i → i < 720 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_720 : ∀ i, 720 ≤ i → i < 736 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_736 : ∀ i, 736 ≤ i → i < 752 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_752 : ∀ i, 752 ≤ i → i < 755 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 752 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 755 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176)))) (range_split (range_split (range_split z6_192 (range_split z6_208 z6_224)) (range_split z6_240 (range_split z6_256 z6_272))) (range_split (range_split z6_288 (range_split z6_304 z6_320)) (range_split z6_336 (range_split z6_352 z6_368))))) (range_split (range_split (range_split (range_split z6_384 (range_split z6_400 z6_416)) (range_split z6_432 (range_split z6_448 z6_464))) (range_split (range_split z6_480 (range_split z6_496 z6_512)) (range_split z6_528 (range_split z6_544 z6_560)))) (range_split (range_split (range_split z6_576 (range_split z6_592 z6_608)) (range_split z6_624 (range_split z6_640 z6_656))) (range_split (range_split z6_672 (range_split z6_688 z6_704)) (range_split z6_720 (range_split z6_736 z6_752))))))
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
private theorem z7_128 : ∀ i, 128 ≤ i → i < 144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_144 : ∀ i, 144 ≤ i → i < 160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_160 : ∀ i, 160 ≤ i → i < 176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_176 : ∀ i, 176 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_208 : ∀ i, 208 ≤ i → i < 224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_224 : ∀ i, 224 ≤ i → i < 240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_240 : ∀ i, 240 ≤ i → i < 256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_256 : ∀ i, 256 ≤ i → i < 272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_272 : ∀ i, 272 ≤ i → i < 288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_288 : ∀ i, 288 ≤ i → i < 304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_304 : ∀ i, 304 ≤ i → i < 320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_320 : ∀ i, 320 ≤ i → i < 336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_336 : ∀ i, 336 ≤ i → i < 352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_352 : ∀ i, 352 ≤ i → i < 368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_368 : ∀ i, 368 ≤ i → i < 384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_384 : ∀ i, 384 ≤ i → i < 400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_400 : ∀ i, 400 ≤ i → i < 416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_416 : ∀ i, 416 ≤ i → i < 432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_432 : ∀ i, 432 ≤ i → i < 448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_448 : ∀ i, 448 ≤ i → i < 459 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 448 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 459 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208)))) (range_split (range_split (range_split z7_224 (range_split z7_240 z7_256)) (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320))) (range_split (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384)) (range_split (range_split z7_400 z7_416) (range_split z7_432 z7_448)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 30 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 14 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 30 → Z 8 i = true := (range_split z8_0 z8_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 10 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 10 := S_63.noCircuit

theorem low_127 : Lower dom_127 roots_127 goal_127 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffffffffffffffff0000000000000000, 28, 92)] (by decide +kernel) (by decide +kernel) low_63

def target (x : Fin 7 → Bool) : Bool := (7266446978606108522750459091580059519 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [1, 0]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [9, 11]⟩, ⟨.or, [2, 13]⟩, ⟨.or, [12, 10]⟩, ⟨.and, [14, 15]⟩, ⟨.not, [16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 128, dom_127.testBit r.val = true →
    roots_127.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_127.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_127, Avail mask256 roots_127 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_127 hfan 0 roots_127 roots_127 rfl hsup0
  set out := (execN C.gates roots_127).getD C.output 0
  have hout : out &&& dom_127 = goal_127 &&& dom_127 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_127.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 128 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_127 < 2 ^ 128)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_127 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_127).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_127)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_127).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_127 &&& mask256 = dom_127 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_127 = goal_127 &&& dom_127 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63, hout]
  have hncT : ¬ IsConst dom_127 goal_127 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_127 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_127 roots_127 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_127 roots_127 0 roots_127 from rfl) hwsD
  have hL := low_127 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_95958__k11_aux

theorem PEqualNP.Outside.V_meta_95958__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (7266446978606108522750459091580059519 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (7266446978606108522750459091580059519 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_95958__k11_aux.upper, PEqualNP.Outside.V_meta_95958__k11_aux.lower⟩
