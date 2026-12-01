import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_101481__k11_aux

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

def dom_112 : Nat := 0x10001000100010001000100010001
def goal_112 : Nat := 0xffffffffffff0000ffff000000000000ffffffffffff0000ffff000000000000
def roots_112 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_108 : Nat := 0x1111000011110000111100001111
def goal_108 : Nat := 0xffffffffff00ff00f000f00000000000ffffffffff00ff00f000f00000000000
def roots_108 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_120 : Nat := 0x1010101010101010101010101010101
def goal_120 : Nat := 0xffffffffffffff00ffff000000000000ffffffffffffff00ffff000000000000
def roots_120 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_79 : Nat := 0xffff000000000000ffff
def goal_79 : Nat := 0xffa0ffa0ffa0ffa0c000c000c000c000ffa0ffa0ffa0ffa0c000c000c000c000
def roots_79 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

def dom_109 : Nat := 0x3333000033330000333300003333
def goal_109 : Nat := 0xffffffffffa0ffa0f000f00000000000ffffffffffa0ffa0f000f00000000000
def roots_109 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_110 : Nat := 0x5555000055550000555500005555
def goal_110 : Nat := 0xffffffffff00ff00f000f000c000c000ffffffffff00ff00f000f000c000c000
def roots_110 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_117 : Nat := 0x330033003300330033003300330033
def goal_117 : Nat := 0xffffffffffffa0a0ffff000000000000ffffffffffffa0a0ffff000000000000
def roots_117 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xffffffffffffff00fffff00000000000ffffffffffffff00fffff00000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xffffffa0ffffffa0c000c000c000c000ffffffa0ffffffa0c000c000c000c000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xffffffffffa0ffa0f000f000c000c000ffffffffffa0ffa0f000f000c000c000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffffffffffffa0fffff00000000000ffffffffffffffa0fffff00000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffffffffff00fffff000c000c000ffffffffffffff00fffff000c000c000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffffffffffa0fffff000c000c000ffffffffffffffa0fffff000c000c000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_112
def pairsG : List (Nat × Nat) := [(16, 48), (16, 80), (32, 48), (32, 96), (64, 80), (64, 96)]
def r1sG : List Nat := [16, 16, 32, 32, 64, 64]
def r2sG : List Nat := [48, 80, 48, 96, 80, 96]
def mpG : Nat := 0x3f
def pool6G : List Nat := [35254171619376]
def xsM : List Nat := roots_112.map (· &&& dom_112)
def goalM : Nat := goal_112 &&& dom_112
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xca5d4b37
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x4000400000000000400040000000200000002000000020000000200010001000100010000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 113 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc0f0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2d5fa
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_112 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_112 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_112 == dom_112) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_112 goalM u ys) : RunD dom_112 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_112 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_112 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_112 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_112 roots_112 goal_112 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_112 goal_112 := by
    have h0 : isConstB dom_112 goal_112 = false := by decide +kernel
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

end S_112

theorem low_112 : Lower dom_112 roots_112 goal_112 4 := S_112.noCircuit

namespace S_108
def pairsG : List (Nat × Nat) := [(8, 72), (12, 44), (12, 76), (32, 96), (36, 44), (36, 100), (40, 44), (40, 104), (64, 72), (64, 96), (68, 76), (68, 100)]
def r1sG : List Nat := [8, 12, 12, 32, 36, 36, 40, 40, 64, 64, 68, 68]
def r2sG : List Nat := [72, 44, 76, 96, 44, 100, 44, 104, 72, 96, 76, 100]
def mpG : Nat := 0xfff
def pool6G : List Nat := [74818937184328, 74921613740128]
def xsM : List Nat := roots_108.map (· &&& dom_108)
def goalM : Nat := goal_108 &&& dom_108
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x4172534f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888000000000000888800000004400000044000000440000004402020000020200000202000002021111000011110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 109 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf80c7c36f00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xafa5d7c76fad
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 4 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_108 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_108 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_108 == dom_108) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_108 goalM u ys) : RunD dom_108 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_108 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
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
  scr dom_108 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_108 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_108 roots_108 goal_108 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_108 goal_108 := by
    have h0 : isConstB dom_108 goal_108 = false := by decide +kernel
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

end S_108

theorem low_108 : Lower dom_108 roots_108 goal_108 5 := S_108.noCircuit

theorem low_120 : Lower dom_120 roots_120 goal_120 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x1000100010001000100010001000100, 64, 72)] (by decide +kernel) (by decide +kernel) low_112

namespace S_79
def pairsG : List (Nat × Nat) := [(5, 69), (6, 14), (7, 15), (7, 71), (8, 72), (9, 73), (10, 14), (10, 74), (11, 15), (11, 75), (12, 14), (12, 76), (13, 15), (13, 77), (64, 72), (65, 69), (65, 73), (66, 74), (67, 71), (67, 75), (68, 69), (68, 76), (70, 71), (70, 78)]
def r1sG : List Nat := [5, 6, 7, 7, 8, 9, 10, 10, 11, 11, 12, 12, 13, 13, 64, 65, 65, 66, 67, 67, 68, 68, 70, 70]
def r2sG : List Nat := [69, 14, 15, 71, 72, 73, 14, 74, 15, 75, 14, 76, 15, 77, 72, 69, 73, 74, 71, 75, 69, 76, 71, 78]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [73714645667400, 12125821290510, 73697529317445]
def xsM : List Nat := roots_79.map (· &&& dom_79)
def goalM : Nat := goal_79 &&& dom_79
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x8d990af8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000ff00f0f0000000000000f0f0cccc000000000000ccccaaaa000000000000aaaaffff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 80 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ff0f03c0fce03ce0db32dffc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xab7ff6f4bd4fce17ce5db32dffeab9
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_79 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_79 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_79 == dom_79) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_79 goalM u ys) : RunD dom_79 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_79 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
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
  scr dom_79 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_79 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_79 roots_79 goal_79 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_79 goal_79 := by
    have h0 : isConstB dom_79 goal_79 = false := by decide +kernel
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

end S_79

theorem low_79 : Lower dom_79 roots_79 goal_79 6 := S_79.noCircuit

namespace S_109
def pairsG : List (Nat × Nat) := [(5, 69), (8, 72), (9, 73), (12, 44), (12, 76), (13, 45), (13, 77), (32, 96), (33, 97), (36, 44), (36, 100), (37, 45), (37, 101), (40, 44), (40, 104), (41, 45), (41, 105), (64, 72), (64, 96), (65, 69), (65, 73), (65, 97), (68, 69), (68, 76), (68, 100)]
def r1sG : List Nat := [5, 8, 9, 12, 12, 13, 13, 32, 33, 36, 36, 37, 37, 40, 40, 41, 41, 64, 64, 65, 65, 65, 68, 68, 68]
def r2sG : List Nat := [69, 72, 73, 44, 76, 45, 77, 96, 97, 44, 100, 45, 101, 44, 104, 45, 105, 72, 96, 69, 73, 97, 69, 76, 100]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [71524714045512, 71524781148229, 71627392232544, 74818954020168, 71644974754888, 40738861631532]
def xsM : List Nat := roots_109.map (· &&& dom_109)
def goalM : Nat := goal_109 &&& dom_109
def NN : Nat → Nat
  | 4 => 1
  | 5 => 4
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xcc88dab
  | 5, 0 => 0xd806ef5dbab1f13647e9845225001bc8
  | 6, 0 => 0xce061594
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc880000cc880000cc880000cc8b0300000303000003030000030308888000088880000888800008888000000033330000000000003333cccc000000000000cccc00000003300000033000000330000003300c0800000c0800000c0800000c083333000033330000000000000000
  | 0, 1 => 0xc0c00000c0c00000c0c00000c0c000000000000000333300003333
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x325905832655372605265405
  | 6, 0, 0 => 0x326505
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 110 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1cfcbff0079e47332cbfe007f00ffc000781f80030f3fe0000
  | 0, 1 => 0x7fc30c01ffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7dfdbff22f9e4f332cada005792ffd424fa9f99174f3ff55d7
  | 0, 1 => 0x6e830c00aa28
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 10 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 10 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 10 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 10 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xce0615947abcb1bf6f2d88bc07152492
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_108 roots_108 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_109 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_108 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_109 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_109 == dom_109) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_109 goalM u ys) : RunD dom_109 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_109 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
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
  scr dom_109 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_109 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_109 roots_109 goal_109 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_109 goal_109 := by
    have h0 : isConstB dom_109 goal_109 = false := by decide +kernel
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

end S_109

theorem low_109 : Lower dom_109 roots_109 goal_109 7 := S_109.noCircuit

theorem low_110 : Lower dom_110 roots_110 goal_110 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4444000044440000444400004444, 12, 14)] (by decide +kernel) (by decide +kernel) low_108

theorem low_117 : Lower dom_117 roots_117 goal_117 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x220022002200220022002200220022, 68, 69), (0x300030003000300030003000300030, 65, 69)] (by decide +kernel) (by decide +kernel) low_112

namespace S_124
def pairsG : List (Nat × Nat) := [(8, 72), (12, 44), (12, 76), (16, 48), (16, 80), (20, 52), (20, 84), (24, 56), (24, 88), (28, 60), (28, 92), (32, 48), (32, 96), (36, 44), (36, 52), (36, 100), (40, 44), (40, 56), (40, 104), (64, 72), (64, 80), (64, 96), (68, 76), (68, 84), (68, 100)]
def r1sG : List Nat := [8, 12, 12, 16, 16, 20, 20, 24, 24, 28, 28, 32, 32, 36, 36, 36, 40, 40, 40, 64, 64, 64, 68, 68, 68]
def r2sG : List Nat := [72, 44, 76, 48, 80, 52, 84, 56, 88, 60, 92, 48, 96, 44, 52, 100, 44, 56, 104, 72, 80, 96, 76, 84, 100]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [39669465108528, 74887656661064, 74887725592656, 44084691751984, 39703824844844, 74939196268616, 74921884004448]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 5 => 3
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x966cf63a93649d7e883076ed
  | 6, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x88888888000000008888888c44444444444444440404040404040422222222222222220000000000000000000000000000000111111111111111188888888000000008888888800000004444000044440000444400004444000220022002200220022002200220022010101010101010101010101010101010
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x88f55a3aac6885
  | 6, 0, 0 => 0x34455
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 125 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc03fffe3999bf0000007ffff03fc000001fe00e0f0fc0e666
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6c02aaff7dddff92aaa036aaa93fd552493fe09e4f0fc1e666
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 8 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 8 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 8 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 8 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe437da23
  | 5, 0 => 0xb49fe53cb2968124b01a8540965ff8fb753f57386946ba64119737c00db77178
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0xa54a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_112 roots_112 4 s ws hint
  | 1 => checkCutEntry dom_108 roots_108 5 s ws hint
  | 2 => checkCutEntry dom_120 roots_120 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_112 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_108 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_124 goalM u ys) : RunD dom_124 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_124 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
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
  scr dom_124 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_124 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_124 roots_124 goal_124 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_124 goal_124 := by
    have h0 : isConstB dom_124 goal_124 = false := by decide +kernel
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

end S_124

theorem low_124 : Lower dom_124 roots_124 goal_124 7 := S_124.noCircuit

theorem low_95 : Lower dom_95 roots_95 goal_95 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffff000000000000ffff0000, 64, 80)] (by decide +kernel) (by decide +kernel) low_79

theorem low_111 : Lower dom_111 roots_111 goal_111 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc0000cccc0000cccc0000cccc, 12, 14)] (by decide +kernel) (by decide +kernel) low_109

namespace S_125
def pairsG : List (Nat × Nat) := [(5, 69), (8, 72), (9, 73), (12, 44), (12, 76), (13, 45), (13, 77), (16, 48), (16, 80), (17, 49), (17, 81), (20, 52), (20, 84), (21, 53), (21, 85), (24, 56), (24, 88), (25, 57), (25, 89), (28, 60), (28, 92), (29, 61), (29, 93), (32, 48), (32, 96), (33, 49), (33, 97), (36, 44), (36, 52), (36, 100), (37, 45), (37, 53), (37, 101), (40, 44), (40, 56), (40, 104), (41, 45), (41, 57), (41, 105), (64, 72), (64, 80), (64, 96), (65, 69), (65, 73), (65, 81), (65, 97), (68, 69), (68, 76), (68, 84), (68, 100)]
def r1sG : List Nat := [5, 8, 9, 12, 12, 13, 13, 16, 16, 17, 17, 20, 20, 21, 21, 24, 24, 25, 25, 28, 28, 29, 29, 32, 32, 33, 33, 36, 36, 36, 37, 37, 37, 40, 40, 40, 41, 41, 41, 64, 64, 64, 65, 65, 65, 65, 68, 68, 68, 68]
def r2sG : List Nat := [69, 72, 73, 44, 76, 45, 77, 48, 80, 49, 81, 52, 84, 53, 85, 56, 88, 57, 89, 60, 92, 61, 93, 48, 96, 49, 97, 44, 52, 100, 45, 53, 101, 44, 56, 104, 45, 57, 105, 72, 80, 96, 69, 73, 81, 97, 69, 76, 84, 100]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [45239985588268, 74891971801172, 71593500624965, 71593435148369, 40807581110320, 71644973129800, 71627860363333, 40807631441968, 74891970030668]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 6
  | 6 => 24
  | 7 => 14
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xdb719c5276124bb175a01cb75319f99e36f08aab146a6792
  | 6, 0 => 0xf23c4207dad52ea2b92df7d8b5cae217b1657212959baac08c700fe17df7bdbe7d691079731587a7731430b76c33cb6a6b67b7475b719aa55ae2ed603beb15943ab3b6092cb8253b2c07dfb32b192e34230fc9071835ab3a0a89ffb008930b1b
  | 7, 0 => 0xf36265a2ce189fc0bcf88b7eab927ca7a916c3b28b6345508b1f343273bf584e7330ab097225d74b68cbee9b5588ceb120e0c8c413fcf838
  | 8, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc080c080c080c080c080c080c080c0800000000333333330000000033333333cccccccccccccccc00000000000000000000000000000003333333333333333cccccccc00000000cccccccc000000033330000333300003333000033330000cc00cc00cc00cc00cc00cc00cc00cc030303030202020203030303020202020
  | 0, 1 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0e2222222222222223333333333333333cc88cc88cc88cc88cc88cc88cc88cc8b3333333333333333333333300000000cccccccccccc0000cccc0000cccc000303030303030303030303030303030308888888888888888888888888888888a0202020202020203030303030303030
  | 0, 2 => 0xcccccccccc00cc00cc00cc00cc00cc000000000111111110000000011111111cccccccc8888888800000000000000033333333332233223333333333223322cccccccc8888888888888888888888880330033003300330033003300330033cccccccc0000000000000000000000033333333222222223333333322222222
  | 0, 3 => 0x33333333333333333300330033003300ccccccccccccccccc0c0c0c0c0c0c0c33333333303030303333333330303030cccccccccc00cc00cccccccccc00cc033333333303030303030303030303030
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x18b0a92a4188285104e62a906209d441018aa4188205
  | 6, 0, 0 => 0x8082a3158831293261882a2d5a8310545600c413954831052f6240620a98620aa65680c4a9158031040556082a4c584d0a8c5680c4179586b0a925670c415158831342a6
  | 6, 0, 1 => 0x710620a98620e125680c410158820a926618aea49584a4c8c561882ab158414bcc56
  | 7, 0, 0 => 0x62e05492b8041524c5620c41524ae020c415258620ed492b80625264561882a498ae0188297958101882a2b68620a92571882a4962ec1882a495c031342a2b64620a9257
  | 8, 0, 0 => 0x620a9256
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 29
  | 6 => 34
  | 7 => 39
  | 8 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x701e181e7ff80007fffffffe0000000000007fffffffff001fffe0000000000007fff80001f801fe01f80001f8606061
  | 0, 1 => 0xfff81e1e1e183c7fffffffff0f1ff19ff99ffffffff8000000000001fffe03c001f87878790f1c7199999940001f8787879
  | 0, 2 => 0x1f801fe01fbc3800019999a0f000000000003c7fffffe67f0f1c719999997ff81ff807f8100000000000003c7fffe66665
  | 0, 3 => 0x3fffe007f807effe07e1e1e1e7c07ffff87879001fffffe01fbc001f8787879
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3104f21e181e5dd8000555557fff249555555c0036daaaaaa8889fffeaaaaa1112492ffff80223f921fe01fa4413f8686869
  | 0, 1 => 0xefb01e1e1e187c77deeeeeed3f3ff39ff99ffffffffffffffccdb6dffffe03c413f87878791f1c7199999944413d8686869
  | 0, 2 => 0xaabfdb5fe01f98180001111129f92495111116feffffffeeff9f9e79d9999977701b7807f8188924940000027e7fffeeeeed
  | 0, 3 => 0x3ffff6d7fd57ffff6ff5f5f5ffe67ffffafaf9aabfffffeabfbe65bfd787879
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 29 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 29 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 29 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 29 then wireAt i else 0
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
  | 5 => 12
  | 6 => 62
  | 7 => 36
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf5425156f43b303b8e60095a7d999eb47a62ea526fb0116f5c6c44fb3eea0ca83467984e33f1e36232eac247020dc463
  | 6, 0 => 0xfd5160f5fa0dd59ef56a379ce96af4dfe863d3c4e6ec9396e269e89ce04a872ddd22299ed0bfe6c2c57e3c9cc3e03a50bdc46414b660af1bb59ad30ab598b56bb4cbf2f7b16677a1ab643628a58da79f9ed4e4ef9d952cbd96a2cbdb954d41449245cfde878e24e385f13fbb8562927681c111387d9a8d127d33b5df7855601276eb40fe746d3b22741ca8c2721698876fc6b7e6668cf6836422a2ec639886175e11e71a46e102344596fb264406d36a411262fe3cc3300e3c5dacc63c4984693bbad7243b42634e3312b031322547562516073023d79c132253daa820e32ba71fd7840e1a3d0cf50c33af1108b0916004958a0f00cc62f9
  | 7, 0 => 0xfe062aa8f2c48082f0d71c25f0619e8fd61221bdd19c27b9cdd223a0cccb0285c3e03a50bdf27411aa938d87a3933c6a9b78a86890b8d5e99041d7e28c6a666b8bf79fb687b8ef6b82fe92577f48a6dc66f7d17c62c57de85d899d495c549113596020a750560ced4962669d459f7b623979f2f7328aca9e3012a4f72b929a811a9e14f319fc30e9159f1e9e0fb02c82
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x4441000090800000e1040000c2000020440000000020000610400000006000284000007080000121040000420800304400000000000000002a218240144204800000208180000001
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x1900200c0310820
  | 6, 0 => 0x3c0d8b1903248d9223083cc47340c5a92839805
  | 6, 1 => 0x22c0396b3a5447b62e0360e5908a4b50a79960
  | 7, 0 => 0x2b4ab681a5015a56b4ad2140d2b4ab6b5656acad
  | 7, 1 => 0x6b4a5
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_109 roots_109 7 s ws hint
  | 1 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 2 => checkCutEntry dom_112 roots_112 4 s ws hint
  | 3 => checkCutEntry dom_117 roots_117 6 s ws hint
  | 4 => checkCutEntry dom_124 roots_124 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_112 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := (range_split z6_0 z6_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 14 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 0 = true)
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_125 goal_125 := by
    have h0 : isConstB dom_125 goal_125 = false := by decide +kernel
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

end S_125

theorem low_125 : Lower dom_125 roots_125 goal_125 9 := S_125.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(6, 14), (8, 72), (10, 14), (10, 74), (12, 14), (12, 44), (12, 76), (16, 48), (16, 80), (18, 50), (18, 82), (20, 52), (20, 84), (22, 30), (22, 54), (22, 86), (24, 56), (24, 88), (26, 30), (26, 58), (26, 90), (28, 30), (28, 60), (28, 92), (32, 48), (32, 96), (34, 50), (34, 98), (36, 44), (36, 52), (36, 100), (38, 46), (38, 54), (38, 102), (40, 44), (40, 56), (40, 104), (42, 46), (42, 58), (42, 106), (64, 72), (64, 80), (64, 96), (66, 74), (66, 82), (66, 98), (68, 76), (68, 84), (68, 100), (70, 78), (70, 86), (70, 102)]
def r1sG : List Nat := [6, 8, 10, 10, 12, 12, 12, 16, 16, 18, 18, 20, 20, 22, 22, 22, 24, 24, 26, 26, 26, 28, 28, 28, 32, 32, 34, 34, 36, 36, 36, 38, 38, 38, 40, 40, 40, 42, 42, 42, 64, 64, 64, 66, 66, 66, 68, 68, 68, 70, 70, 70]
def r2sG : List Nat := [14, 72, 14, 74, 14, 44, 76, 48, 80, 50, 82, 52, 84, 30, 54, 86, 56, 88, 30, 58, 90, 30, 60, 92, 48, 96, 50, 98, 44, 52, 100, 46, 54, 102, 44, 56, 104, 46, 58, 106, 72, 80, 96, 74, 82, 98, 76, 84, 100, 78, 86, 102]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [77060947062864, 46300184588332, 77077853130824, 77129495365728, 46292337583152, 77146843013192, 77129463640160, 39703858532912]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 14
  | 6 => 49
  | 7 => 21
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe5071ef8d979343ed8ce8bd2aab2891ea2d36aec969575767d81d3e06ebc54ff61786a4950cf55c732b1bf292710ae881ad2b9120f96f3a7
  | 6, 0 => 0xfe916982fdfd1678f77c9c79f61df846eb478e99e20582fbd53f521ecbfd79a1c8311f92c5920f95bc4c7f38abe7c392a419e321a408a5609406effe93a27af190c14e078c7593608ac5178188224fa47b141d187988d283769233777687f9627541fa4062e181015de9309554a758185204903b49a77cd844f65daf2f2285752d59dd0c2cc3c1982743674325e0acf824d1f13f24038aed233de51b1e018ec61b5ec6e9162fb28f11c3995010cc2e1b0e5f896b0e50945d0618b0d302129ee70114de3f
  | 7, 0 => 0xfb022fcef1c05751ef1d8f74e20f5ce8dd5a9d66caad8994c9dcc0d1c4b9451aafb03a38ade52d549f0900429ea5623e9629d1cc77c76deb63fab46e635d6ed14900c2cb45cf79b54121a49934e3af2317d70c30
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa00aa00aa00aa00aa00aa00aa0155555555555555554001400140014002222222222222222222222222222222255555555444444445555555544444444aaaaaaaa00000000aaaaaaaa0000000155540001555400015554000155540002a802a802a802a80280028002800280055555555555555550000000000000000
  | 0, 1 => 0xaaaaaaaaaaaaaaaaa0a0a0a0808080815555555511111111414141410101010000000002aaaaaaa800000002aaaaaaa800055550000555500005555000055550000000000000000aaaaaaaaaaaaaaab41414141010101014141414101010102aaaaaaaaaaaaaaaa22222222222222255555555555555555555555500000000
  | 0, 2 => 0xa0a0a0a0a0a0a0a155555401555554015555540155555402800280028002800280028002800280055555555555555555555555544444444aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a155555554000000000000000000000002aaaaaaaaaaa80002aaa80002aaa800050505050505050505050505050505050
  | 0, 3 => 0xaaaaaaaaaa00aa00aa00aa00aa00aa0000000000000000004444444444444446aaaaaaaa8282828282828282828282800000000000000000505050505050505aaaaaaaaaa00aa00aaaaaaaaaa00aa0000000000444444440000000044444444282828282828282828282828282828280550055005500550055005500550055
  | 0, 4 => 0x2aaaaaaaaaaa80002aaaaaaaaaaa800055555555555555555500550055005500aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a155555555555555555554000155540002aaaa8282aaaa8282aaaa8282aaaa82855555555444444444444444444444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x8447405500204534050031ca300500b0c20455003081240520308114060030873c0500308738050021ca3405003045300500b0c21ca5003087189520308718560040c20405
  | 6, 0, 0 => 0x21c564d01800c2409600600b0c21d51580103087280600b0c21d715802c31d014c600308754901800c7409300600b0c21d315880c21d5140700408740d01800d609514060030874c9018050308740062030874c501c02021d01526
  | 6, 0, 1 => 0x308715c018010308754060040c740c01801030874c060030930450180003081140500308718501802c308740960040c21d9018009015834060021d514d01801d014c340601b0c254501800874c5340600b0c240561800c21d06806
  | 6, 0, 2 => 0xb0c21c565800c21d0800600308725901800c27d0140600b10308741800d015830060031d514c01800c24c5600600308741e01800c74c5300600b08740535800c715930060021d024d0180103090600600344740501800c21dd1406
  | 6, 0, 3 => 0x30872805
  | 7, 0, 0 => 0xc21d014d01c00c21c564062c308740501c308740501270040c21d001830a41d014076c308740501e30c21d014070021d014d01838821d014070d608740501c02c308740560e108740501c00c21d0240620308740501c30874d01407
  | 7, 0, 1 => 0xc2405600600308754501800c740530060030874c501a50c21d01407
  | 8, 0, 0 => 0xc21d01406
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 40
  | 6 => 46
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc00ff007efff0000e00070e38e38c1ce60de38ffff1ce60d000ffff0000000000000ffff800000000e00070fff0000000000
  | 0, 1 => 0xfff03f000e001e3803f000e001fff0000fffffffffffff00007f000ffffffffffe0003f000e001fffe38c1ce60dfffffff000000
  | 0, 2 => 0x3f0e0f871000fc00fffffe0000000e00070fffffff1ce60dfff03f0e0f87100000000000000000000ffff80fc003f0e0f871
  | 0, 3 => 0xfc00ff007e0001c73e319f2fc003f0e0f871000fc0f1f078e000ffffff007e1c70000e319f203ffc0f1f078efff03ff00ff81
  | 0, 4 => 0xffffffff80ffffc00ff007efc0ffffe0f871fff0000ffff80fc003f0fffff1e38e38c1ce60d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x249fc90ff207ffffb6daf6b57fe38e38c3ce61df3cffff7deebd924ffff494aa04924925ffff80249b490f6207ffff924a92954a
  | 0, 1 => 0xfffb7faf6fd7ff3cb7fa74ec3d6db0000b6b55fb6db6da00007f0006db56d6ab5f0027f064e835ffff3cebef75ffffffffdbdfea
  | 0, 2 => 0x25b06468356dbfdb5ffffff2402490e42075ffffffffffffffffb7faf6fd7f924924a000000db6db6fffff80fc027f0e4f875
  | 0, 3 => 0xb6dfedaff207f0000c314108a0fe4b7fae4f8750004805090280b6dffffff6aff0c3000082114203fd80f1b078adb6036f00df80
  | 0, 4 => 0xdb6ffffffffa0ffffedaffb57ffe4ffffedfaf5fffdb6fffffcafd26ff5fffff5f3cf3ce3ce61d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 38 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 38 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 38 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 38 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 6 0) :: stateWiresD n (ids >>> 6)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 6 0) :: stateWiresS n (ids >>> 6)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 2
  | 5 => 13
  | 6 => 62
  | 7 => 28
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x78864d47597b8485
  | 5, 0 => 0xf8fa25e8e4b32c2cdf63c28fde18c300b0e2e0a589f82f73769233776f772d855b2878eb3e39578635265e1c1f4fdc6d0b5e66ac
  | 6, 0 => 0xf696dadaf5ad4878efe33546e6d7f8b1e399ed5fdf64ab5bd7e219fbd7dcbb9cd3864eabcf097fc5cd301b53c47512ebb9965a73b82a80b4b8114d91b6213bcdb2630033b05481f6affe837bae5a0ed7adb1ba19ac59e2bfac45e05aa870030aa44baa91a1ca295ca0a3878da0902a049f37adce9e21a7c897485f9592cb13f68eac80a889e759d38870eb768329b9df7829dace721a0e6b67d0031b672c3e1664774f5960d0e2175e2e1a3a511fe7ae4a9c0c4d47d0e34d45a37942427ffe9d39a791d538ed4b97365b989034efbed1345918ca33afad7429bc494720b6c2f51640bcab154a00fa14e06d240bd32a630794ed70062913b1
  | 7, 0 => 0xffa47019d37497c9d208be0ace630649ce5d6c26be7047f6a95904f9a6db65159eb586be91edaff88ed503768a8e202883f0f7ea7d931250743552236b3ea21160b05f565f44859744996c48407e18383b20f4e12faee1db2ebb9d352cdfff6127880699183a16db14e06d24112cbf77
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x10220400061020042881001004080014204001110200010810003840800000040000003000908100000006a0224040000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 29 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x1002020012100
  | 6, 0 => 0x52507244358a98202507662554065433
  | 6, 1 => 0x2226220052d0cc345a009090208b8a
  | 7, 0 => 0x2554550444525200555455502555
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_112 roots_112 4 s ws hint
  | 1 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 2 => checkCutEntry dom_124 roots_124 7 s ws hint
  | 3 => checkCutEntry dom_110 roots_110 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_112 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 14 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 0 = true)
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 49 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 49 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 21 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 21 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_126 goal_126 := by
    have h0 : isConstB dom_126 goal_126 = false := by decide +kernel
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

end S_126

theorem low_126 : Lower dom_126 roots_126 goal_126 9 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(5, 69), (6, 14), (7, 15), (7, 71), (8, 72), (9, 73), (10, 14), (10, 74), (11, 15), (11, 75), (12, 14), (12, 44), (12, 76), (13, 15), (13, 45), (13, 77), (16, 48), (16, 80), (17, 49), (17, 81), (18, 50), (18, 82), (19, 51), (19, 83), (20, 52), (20, 84), (21, 53), (21, 85), (22, 30), (22, 54), (22, 86), (23, 31), (23, 55), (23, 87), (24, 56), (24, 88), (25, 57), (25, 89), (26, 30), (26, 58), (26, 90), (27, 31), (27, 59), (27, 91), (28, 30), (28, 60), (28, 92), (29, 31), (29, 61), (29, 93), (32, 48), (32, 96), (33, 49), (33, 97), (34, 50), (34, 98), (35, 51), (35, 99), (36, 44), (36, 52), (36, 100), (37, 45), (37, 53), (37, 101), (38, 46), (38, 54), (38, 102), (39, 47), (39, 55), (39, 103), (40, 44), (40, 56), (40, 104), (41, 45), (41, 57), (41, 105), (42, 46), (42, 58), (42, 106), (43, 47), (43, 59), (43, 107), (64, 72), (64, 80), (64, 96), (65, 69), (65, 73), (65, 81), (65, 97), (66, 74), (66, 82), (66, 98), (67, 71), (67, 75), (67, 83), (67, 99), (68, 69), (68, 76), (68, 84), (68, 100), (70, 71), (70, 78), (70, 86), (70, 102)]
def r1sG : List Nat := [5, 6, 7, 7, 8, 9, 10, 10, 11, 11, 12, 12, 12, 13, 13, 13, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 22, 23, 23, 23, 24, 24, 25, 25, 26, 26, 26, 27, 27, 27, 28, 28, 28, 29, 29, 29, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 36, 37, 37, 37, 38, 38, 38, 39, 39, 39, 40, 40, 40, 41, 41, 41, 42, 42, 42, 43, 43, 43, 64, 64, 64, 65, 65, 65, 65, 66, 66, 66, 67, 67, 67, 67, 68, 68, 68, 68, 70, 70, 70, 70]
def r2sG : List Nat := [69, 14, 15, 71, 72, 73, 14, 74, 15, 75, 14, 44, 76, 15, 45, 77, 48, 80, 49, 81, 50, 82, 51, 83, 52, 84, 53, 85, 30, 54, 86, 31, 55, 87, 56, 88, 57, 89, 30, 58, 90, 31, 59, 91, 30, 60, 92, 31, 61, 93, 48, 96, 49, 97, 50, 98, 51, 99, 44, 52, 100, 45, 53, 101, 46, 54, 102, 47, 55, 103, 44, 56, 104, 45, 57, 105, 46, 58, 106, 47, 59, 107, 72, 80, 96, 69, 73, 81, 97, 74, 82, 98, 71, 75, 83, 99, 69, 76, 84, 100, 71, 78, 86, 102]
def mpG : Nat := 0xffffffffffffffffffffffffff
def pool6G : List Nat := [73835173916768, 45204987055660, 77146857882952, 73783969329232, 29786726943246, 43005894340652, 73835505147973, 46292287967536, 77060962070864, 40807665127984, 77082906675214, 73835272226913, 73852619874376, 73766517229637, 42980868116528, 77129413112160, 77077869970760, 43006637918252, 73766723924050, 47447632332814, 73835507107909, 47404682666028, 73714911563848]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 3
  | 6 => 90
  | 7 => 604
  | 8 => 354
  | 9 => 30
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xcb395a4aae5401af1c778fee
  | 6, 0 => 0xb96d8388b96108cfb57adba9aec0b12eaa30ebdeaa01b4afa6e988bca6b3a0d2a26b9a3d9f42cf319f015d019da4914491db58938fb953138c6e80ff87def62a8614904083ba464682708859815dfc68812cd7817ff3c7527ef33d4d7c65cf307724189f70b6470970a987cd6caaed3f692da2336629f37d62aca8715db47b395c73d88d5a75ad375a731fdc533b6f2c512d64994a219f0048dcd56747f995514712ecbd4170843740fd4c3c40a52f693eea96f13e2d48e834d65a9c327c10a22ec17a0f2da8cc7c2a770b2d245df2de22f93ffd1f7bf4f11ddcf91c18e4cbe417f6bf5a15399571138d7124101026180c28f2e30a8d9c9804f9c766031f30ca
  | 6, 1 => 0xfffee6d2ff20584ffe614312fc9e3708fa34493bf827be60f6bb5fadf1e0daebedac614de71735b3e70d70f5e5f18ba5e55bd21be3ecf5b4e2744099df4548b4daac459cd9f164cfd9d60712d3e78c1fd12d4ba0c8624e43c74037aec564f4c9c41d1007bdf42328
  | 7, 0 => 0x1939f47c191786091914031318b820461823ad1117bbf6e5174d7911170455be1626646715c963171596b80714d8bc5c14bc4ede13fc2c5113f3707213870ab2132f3bae13207f3a1248e20b11b08d6d11925abc115b715011333a9710d0e74110c61fff107ee145106f59aa1066cc86103c737d101329a210048b0e0ef3b7fd0e3a65150e262e370e1546090e150fb00e0377c80dfe62110d6560e50cea597a0ca2e5a90c0f1ef80aec1de60ac3c2f00aad3d6d0a70358009e8b8d709e815d9089a90f10891d3ec086cb65f07d0f22206477c680627399f05cd0c7905362ebb05018f9104f632b00453a71603037fac029be8b602225ac901db1826003959e7
  | 7, 1 => 0x31400f6730f3702b30c1874830ae718d304603d9300cc5472fa12ac32f8d19062f6d5e252f2bfe132f1cdf502effaede2e5863012e5488252e1c74ad2de1a7bd2d46e0c92d13142b2ce16d0d2cc663a72c8965cb2bebff812bba257a2b8d7b032b51879f2b433bc42adb17f52a9a4a312a84f43529e34875289969d02831dca6282aaa3b2757f5d6274327e326f79415265d76572634f4c425fe02b425c43b5325b64e9e2525f79c251ff9a024eb1351244d864023daaaca2304fb0d229214d4222f34b6214d3cad2040fe802014f6c61fd93dd11f732c101e6af7f21e22fe391d6c762b1d62e04e1c8bd1f21c5bf2c51c30ef0219fed26a19a7c30b1946ae23
  | 7, 2 => 0x4d974eeb4d7ce0cc4cea12304bf834c04bc468224b526d134b4d97c54b2021784aa167104a256f29498c6bec496638ed48471d1647a1cc1a472c79c246dbfe3246b64bf3449dfa5c44119b1b4410d9a1439478474392996043873265436df6ca434e2aa442b13e16428bfec14282088a4234e402421faba541ee1c4e41c1df4a417fc09440f8443e3ec585cf3eb2e1db3de2234e3dc122773cdabede3bad94c13b0d46bc3a4bc6ec39f0f12a37f4cfd037dc1a5137247716371bbcba36c2c61035fecd08357a787a34f2d6df34dbcbf634b92a0c347ab70e3449995d34480bfe33526f5f32f77d3f32988ce5328181fc32385ea931d1d3313186480d315b24cc
  | 7, 3 => 0x68f20d476861f12767f50e0767479495673ef01566e94840666ff89a6622f0a965f897a06566451d6546d6d464e4a61b64c513706403b65763e896a262d50a1d624bcccb6204a61d61e3f17d61d0533a61b2090b611f1ba96119dcfd60b18af36062af3f6008f1465f57bf115f543a115ee5f0345c03a08b5b7021465a9addfb5a3bcf3b5a170aed59e6eac659131a605860240357b3b76857973c49573d22f156fc613d56875f76566de424563011c755f9109055ca1a56556ef3b354e2d8f75452cfc05374d84452f406805149e0dc511534a550da0ef25048f4084fdab0ff4fc6afea4fabcb124f69438b4f2f8ef04eff78564deb255e4de81f684ddd520a
  | 7, 4 => 0x89ccbaf589b5f810883da61f880cee8687f5ddf08761b756875bae16852758b6844fdc0783bc0cd483ad5b258395fa128364c484833473b6828287ca80ea6735809451947f70bf077f570ff07ebd748f7e69d7817e0913087d7fd5b67d746d6d7d1b52c67d0d2faf7cff4c067c09507f7bff4cd57ba06ceb7b3cfa317b0c71ee79decae4792ce10d770b5dba770960d07708dc6a7678ce5c762ea21e7596029f74cdec9b7438f9e27372886072b15712714fc056710571fe70bbaed670607915703e3a6a703d20ac7001a38a6ed3aa2c6eaaabcf6e93a4626e81ef256e6c0d696dd17aba6cf2899a6c27a52b6b12ba756b105ed16b0090816acca3e36a59cd9d
  | 7, 5 => 0xa500c3e0a3e62296a3d9a470a399762da2ccd645a2c6791ca2836283a1b458e3a1808c45a0a7792fa08d7b9ca000b1c99f7181e09f56dc099ef1b5419ea794919e5a14da9e4535ad9e0341399d5e80fc9c9822559b30f06b9b11dea19a018e79994f0535984822e497202e2096c848689659883f947a2f1c94140b7f93ff3e4593f85ae693ce2a8693cbe0d292f3344992ee61719258c13691d10b0191cd47c691b9c1859162ab0991594fe8913fc5b290faa97290e847ba909417779075d4f68f6d02cd8f5a87fa8ebddac68e8f709d8e756af48dc931fe8d289ce68d2195438bfea3308bbaf12b8b7cae1d8ad8f9228ab0e49f8a4a0af68a36db3189f3052f
  | 7, 6 => 0xbbd88bbfbbc3745abb424277bb016d98bace1b3bbaa00935ba2102eeb9526c5fb9279b05b88b34cbb875425cb77241e9b6a0808bb64d815cb5e996d6b5d52153b5b8f130b59682bdb54488cab5371cfab50de9bfb4b41887b48073d6b32dd002b3199e44b2b0923cb2ab907ab23a5820b06b157cb0420868b01c0696afe00e26afbc9d27afbaf1aeaf88469eaf750a15af2f93d3ae0d60c3adc1bc9cadbefb81adadf519ad789949ad166f31acc4bd5cacbb7031ac82173dab4cffe7ab1e6490aaca58e6aab8ba72aa706fdca9f54c86a9e134e3a994c2c5a92d2baba884c648a82b1c4ca8069e47a73ea894a70604ffa6eefa16a5ecd2b1a57dbc0da56f79fa
  | 7, 7 => 0xd486754ad3c5372bd3bf3db6d3462c4fd27dc9bcd1ca0bffd1740445d15ac8aad144a0a0d0f9b3c2d0f91e54d0c708b2d0a2f2ecd045cd86cf765337cf19ba4bcf007eb0ceb75b5dce91621dce50cfe5ce16b383cd745317cc9c318dcc8bc1fbcc731093cc25bdf9cbaf31f0cb761153cb37e1d1caf2b95ecad384d9ca8a5dd7c9f7080bc9505111c94fc850c945605bc8b0bf57c84616bcc7b1a5d8c5e1a1b0c55a2a10c5186684c4fbddbbc4cca68cc3eaac78c38757b6c2366b3dc1e76144c17e92afbfdc2143bf83f7c1bf55d6cbbf40bc43be32d5b9bdcc3961bd3de92cbcb49530bcb4949dbc6486b8bc464da1bc387edebc315068bc30021abc21c0af
  | 7, 8 => 0xf5086a92f48dc47df4694b06f44badfaf447d024f40fc289f3e56980f1b5788ff1169a96ef485ecbeed4678eedd8a7d4edcb0e42edc8dd90edc280a3edb1d2a7ebfa5a3aeb477ce2ea5c4ebee9f0726be9dfdecfe984d8d0e8f75c4ae8a85c02e8773174e7d97a98e7962871e6a70f3be6503b9ae5dd8716e5abbc3ae5840e29e580e850e485ba91e4205b86e3e115d3e35afae6e329c42fe238abade1e899f6e0a04c60e0951d45e02fe6a6de50faa1ddbba01fdd7740f2dd17d239da89dfb6d9c529f5d9653f2fd9521e35d8d6f9bbd8124109d7fe70a0d7a4e8f7d78c4370d72631afd69c2940d661c982d625c2f0d5b7f70fd58e11abd5272566d4d97a80
  | 7, 9 => 0xff0e5f39fed634b2fe05eb91fd84175bfcc07c0cfc821ce0fc792c06fc160255fbc92630fb7aca63fb70a0bdfb4044e3fb0084e5fa88a085fa663212fa06cc4ff9494da8f93ef24ef8c01056f8876c37f874c9fbf7bb82e7f7ae3510f71e18f8f67d34d1f665e77af53d71f8f522b5e2
  | 8, 0 => 0x3842a06a382406ff379bce513758d8c136703f89360b263134fd8f9434a6bbf3348ca95931604e143158e5f72fed1c872eeb9d9e2de250752d9095e52d137bb42c05ae5b2b61d0852a6571862a306a4128e43b1e278bc27426516308263c19f42603f20d25cf8ed224b7414724582c8422643afd20ed85b020d53b2f20d44a151f62a8161d6cc1251d6b14241ca7503e1c92f1f71c4397801bcad3701b3c369e1a69146e1a19358c17beeb92175364fb1634e8be15ecdf7b155b231b14e4c638144d75e413e03d4013b0aa6913525e1411afeca810cf47f70f4b63b70ea2ab780dac57240a1fa6d607a8ecb80703f3cf06e1b524039fa6b501b3d98b01701e9d
  | 8, 1 => 0x5e2929975e10b92b5d220a4f5d16d8ca5ccd19515c851c6a5c2d37a15bbbe13e5b104e755b0a368f5abc8ed05a659f515a2ad2705a10bfd659e3bf54595bcad858afec95582b812f56dcfc7456bc14ea5627727b55621699546fb41b5464510053580fea52f4ce405297923151b693ab5148bef54fd860234ef8d9b44d2c78994c5c6bea4c39fd774bda97b44b9cd3284b7de22049d14abc485d33564750e84946b54ddb45d30e8d454ab35b451c491b451b37f9438943f4435eeaeb41ee01644129e34b411db98440cb005240bb73743fb6052e3fa2db913ea9d6383e8e344a3e70b6583c47a3c83b20111c3accaced39d18c6139a40a083969f3d638b59803
  | 8, 2 => 0x855fe176846c584a84554d618379858d8335bccb815e91d780ffc9788028538a7f1aac2e7ee6df907edfe1557e29b6107dc3de7e7dbe67387caee35a7bc5fc4b7b6994847b4f81ea7adff66a79fe75a079fcbc3979e8677d796de2c778dc2667781bbe88781b5a2d77a9b5ef7761408c76ccd5727656ba3b75ae762f7551ef977432ac4a741abbac73d65445733d97b772b08f16702538916f96aa0c6e9f6f316e2fbe2a6ddf391b6dc9ac696d7021b1698745fb694327da6921447667fe4364679d2e7c676a836c66a00faf6633c4bb65a3f96a655ad61764f44a9f6341849a632f3cb56256236e6252acaa6176ff9361437d3a5fe8db155fdbcaf95e39d9dc
  | 8, 3 => 0xb7f3667ab7304f88b6ec6992b6e81122b6b87180b63c66bbb4c678f3b2eae545b2de2e72b1b9b89cb1b07a29b12b8a76b0ba412eb0a24d24aea6f46eae5f719faba938e9aa2928b5a990779ba8fc6209a7699ab9a6b6a45ca69ea38aa4dddfcfa35d48d6a2dc573ea23a47c4a22ad984a1227608a0580e3aa01ea3699fdffdca9d7dd3be9cf57c319c8471599b2729919a24df759a1ae87b999d40fd99563c299953801d980b978697a08bf0973ed5bb971b78fa95a94f0e9570bdbb93ef512a92251e76913ca0a890bb5efa9016997d8e158a828d0962348c2c63ac8b313f378a59084f8a31c0758a2e6d01887fc317873a781286f6d099862c0e7885d3cf87
  | 8, 4 => 0xe38d8ceae37423f2e28d7487e267e2dce25122e0e144e1cae05891e7dff6d8e6dfdbee33dfae7212df3590d5df333469deea97d0ded08536dd836026dcdb46dbdc3c4b8bdbfc84aadb9cc1d4db6181a4da117184d92f797bd909a4cbd86244efd8233b4ed7575791d64c5e49d548069cd4f48d21d303e22ad2ef3c3dcf7e006acf2a06eace984a8acd1d64afcb82b72ccb510693caa8a944c95ae30ec954b4f9c93813c2c78ef939c610d8dfc5c05a0ac50d2899c4c3a943c4852277c3b68ee5c39c7c4bc397ce49c28f7a3bc2797b39c24a4dcbc2054b3fc1162fb5c068b8e9c01f313fbf45b7d7be9151c1bdfb7090bceb6dddbcd86f7ebc234ea6ba7e2584
  | 8, 5 => 0xff958801ff350b83fea82cddfe9888c1fe1aa226fc53be82fba678c4fb8c9ad2fb688e2afb615ed6f9eda84ff9073b8ff7e6fda7f7705476f5fca222f5d284e5f4ae1d67f43ab31cf2d80fa1f2a17b2cefd70c9eeeeb9debee573222ee4e9137edc89cd9ec06ed34eb6e52dfe86b9dcae7489cb8e5d309aae548998ee5439b84e4ee52bee3db6be9
  | 9, 0 => 0xf7e6f7f4f1b3c92fd54d50f2cd3d5fe9b777c4cfb34acaf8ac905a35abfe9dd5aa83b7fa904481bd867a87587be7163e6992b6f74d8b8bdc475dbbe83d421e4436c21e2331caa44b30be63352eaf12402a92cbe419d93785158a5a4a14675938120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0ccccccccccccccccccccccccccccccccffffffffffffffffffffffff00000000ffffffffffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 1 => 0xffffffffccccccccccccccccccccccccffffffffff00ff00ff00ff00ff00ff00ffffffffccccccccffffffffccccccccffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff000000ff00ff00ff00ff00ff00ff00ff00ffffffffffffffffff0000000000000000ff00ff00ff00ff00ff00ff00cc00cc00
  | 0, 2 => 0xf0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0ff00ff0000ff00ffff00ff0000ff00ff00000000333333330000000033333333ffffffffffffffffcccccccccccccccca0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f00000ffff0000ffff0000ffff0000ffff0000000000000000ffffffffffffffff5f5f5f5f5f5f5f5f0f0f0f0f0f0f0f0f
  | 0, 3 => 0x3333333333333333000000000000000000000000fffffffff0f0f0f0f0a0f0a0f0a0f0a0f0a0f0a0ffffaaaaffffaaaaffffaaaaffffaaaa00000000ffffffff00000000fffffffff0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0ffffffffffffffffffffffffcccccccc0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f
  | 0, 4 => 0xffffffffffffff00ffffffff00000000ffffffffffffffffffff0000ffff0000ffffffffffffffaa0000000000000000a0a0a0a0a0a0a0a0f0a0f0a0f0a0f0a0ffaaffaaffaaffaacc88cc88cc88cc880f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0fffffffff000000000000000000000000
  | 0, 5 => 0xffffffffaaaaaaaaffffffffaaaaaaaaffffffaaffffffaacccccc88cccccc88ffff0000ffff0000ffff000000000000ffffffffffffff00ffff0000ffff0000ffffffffffaaffaaffffffffcc88cc88fffffffff0a0f0a0f0a0f0a0f0a0f0a0f0f0a0a0f0f0a0a0f0f0f0f0f0f0f0f0ffff0000ffff0000ffff0000cccc0000
  | 0, 6 => 0xffffffffff00ff00ffffffffff00ff00fffffffffffffffff000f000f000f000f0a0f0a0f0a0f0a0f0f0f0f0f0f0f0f0ffffffff0000000000000000ffffffffffffffffffaaffaacccccccccc88cc88f0f0f0f0a0a0a0a0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fff00ff00ff00ff0000ff00ff00ff00ff
  | 0, 7 => 0xfffff0f0ccccc0c0fffff0f0ccccc0c0fffff0f0ffffa0a0fffff0f0ffffa0a0afafafafafafafafafafafafafafafafcfcfcfcfcccccccccfcfcfcfccccccccff00ff00ff00ff00f000f000f000f00000000055000000550000005500000055f0a0f0a0e0a0e0a0f0a0f0a0e0a0e0a0ffaaffaaffaaffaaffaaffaaffaaffaa
  | 0, 8 => 0x555555550000000055555555ffffffffffaaffaaffffffffffaaffaaffffffffffffffffffccffccccccccccaaaaaaaaffaaffaaaaaaaaaaffaaffaaaaaaaaaaafafafafaaaaaaaaafafafafffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff000000000000000000ccffccffccffccffccffccffccffccff
  | 0, 9 => 0xffffffffff00ff00ffffffff00000000ffffffaaffffffaaaaaaaaaaaaaaaaaaffffffaaffffffaaffff0000ffff0000fffffffff0f0f0f0f0f0f0f0f0f0f0f00000000055555555fffffffffffffffffffffffffffffffff0f0f0f0c0c0c0c0ffff0000ffff5555ffff0000ffff555500550055005500550055005500550055
  | 0, 10 => 0xffffffffff00ff000000000000000000fffffffff000f000fffffffff000f000ffaaffaaffaaffaa0000000000000000ffffffaaffffffaa0000000000000000fffffffffffffffff0f0f0f0f0f0f0f0fffffffff0f0f0f00000000000000000ffffffffffffaaaaffffffffffffaaaafffff000fffff000fffff000fffff000
  | 0, 11 => 0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ff00ff00ff00ff00cc00cc00cc00cc00ffffffffaaaaaaaa0000000000000000ffffff00ffffff00ffff0000ffff0000f0f0f0f0f0f0f0f0f000f000f000f000ffff0000ffffff00ffff0000ffffff00afafafafafafafaf0000000000000000faaafaaafaaafaaafaaafaaafaaafaaa
  | 0, 12 => 0xfff0fff0fff0fff0fff0fff0fff0fff0f000f000f000f000f000f000f000f000fffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f000000000f0f0f0f000000000ffffff00ffffff00ffffff00ffffff00ffaaffaaaaaaaaaaffaaffaaaaaaaaaaffffffaaffffffaaffffffaaffffffaaf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0
  | 0, 13 => 0xffffffffaaaaaaaacccccccc88888888f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0ffaaffaaffaaffaafffffffffffffffffffffffffff0fff0f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaafffffffffffffffff0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c000005555000055550000555500005555
  | 0, 14 => 0xcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffff0f0fffff0f00000000000000000fffffffff0f0f0f0ccccccccc0c0c0c0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0ff00ff00ff00ff00fc00fc00fc00fc00fffffffff0f0f0f0ffffffffc0c0c0c0cfcfcfcfcfcfcfcfccccccccccccccccffccffccffccffcccccccccccccccccc
  | 0, 15 => 0xffffffffffaaffaaffaaffaaffaaffaaffffffff00000000cccccccc00000000000000000000000000ff00ff00ff00ffffffffffffccffccffffffffccccccccfff0fff0fff0fff0f0f0f0f0f0f0f0f0fffffffffffffffff0a0f0a0f0a0f0a0ff00ff00cc00cc00ff00ff00cc00cc00ffccffccccccccccffccffcccccccccc
  | 1, 0 => 0xffffaaaaffffaaaaffffffffffffffffffffffffaaaaaaaaf0f0f0f0a0a0a0a00000000000000000ffffffffccccccccff00ff0000000000ff00ff0000000000ffffffffffffffff0000000033333333ffffaaaaffffaaaa0000000000000000fffff0f0fffff0f0ccccc0c0ccccc0c0fcfcfcfcfcfcfcfccccccccccccccccc
  | 1, 1 => 0xffaaffaaffaaffaaeeaaeeaaeeaaeeaafffffffffcfcfcfcffffffffccccccccffffffaaffffffaaffffaaaaffffaaaaffffffffaaaaaaaaeeeeeeeeaaaaaaaaaaaaaaaaaaaaaaaaaaffaaffaaffaaff00000fff00000fff00000fff00000fff000000000f0f0f0f0f0f0f0f0f0f0f0ffffffffff0f0a0a0fffffffff0f0a0a0
  | 1, 2 => 0xff00ff00ff00ff00ff00ffffffffffaaaaaaaaffffffffffffffffccffccffccffccffcccccccccccccccc00000000555555555555555555555555fffff0f0fffff0f0fffff0f0fffff0f0ccccccccccffccffccccccccccffccfffffffff0fffffff0fffffff0fffffff0cccccfcfcccccfcfcccccfcfcccccfcf
  | 1, 3 => 0xaaaaafafaaaaafafaaaaafafaaaaafafffffffffffaaffaa0000000000000000ff00ff00ff55ff55ff00ff00ff55ff55ffffffffff00ff00cccccccccc00cc00ffffffffffffffaaffffffffffffffaafffffffff0f0f0f0ffffffff00000000ff00ff00aa00aa00ff00ff00aa00aa00ffffffffffffaaaaffffffff00000000
  | 1, 4 => 0xffffff00ffffff00cccccc00cccccc0000000000000055550000000000005555fffffffffffffffffcfcfcfcccccccccfffff0a0fffff0a0fffff0a0fffff0a0f0f0f0f0f0f0f0f00000000000000000fffffffff0a0f0a0fffffffff0a0f0a000ff00ff00aa00aa00ff00ff00aa00aaafafafafafafafafaaaaaaaaaaaaaaaa
  | 1, 5 => 0xf0f0f0f0f0f0f0f0f000f000f000f00aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccffccccccccccccccccccffccffccffccffffffffffaaaaaaaaaaaaaaaaaaaaaaaaafafafafaaaaaaaaafafafafaaaaaaaaffffffffffaaffaaaaaaaaaaaaaaaaaaffaaffaaffaaffaaaaaaaaaaaaaaaaaa
  | 1, 6 => 0xffffffffaaaaaaaaff00ff00aa00aa00ffffffffffaaffaaffffffffaaaaaaaaffffffffffffffffffaaffaaffaaffaaffffff00ffffff000000000000000000ffaaffaaeeaaeeaaffaaffaaeeaaeeaaffffaaaaffffaaaacccc8888cccc8888aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbccccccccccccccccffffffffcccccccc
  | 1, 7 => 0xfffffff0fffffff0f0f0f0f0f0f0f0f0aaffaaffaaaaaaaaaaffaaffaaaaaaaaf0f0f0f0f0f0f0f0f0fff0fff0fff0ffffffffffffffaaaaffff0000ffff0000fffffcfcfffffcfcccccccccccccccccffffffffff00ff00ffffffffcc00cc00ffffffaaffffffaaff00ff00ff00ff00ffffffffffff0000ffffffffffff0000
  | 1, 8 => 0xffff0000ffff0000ffff0000ffffffff00ff00aa00ff00aa00ff00aa00ff00aaffffffffffffaaaa000000000000000000005555000055550000000000000000000000000f0f0f0f000000000f0f0f0faaaaaaaaaaaaaaaafafafafafafafafaaaaaaaaaaaaaaaaaffffffffaaaaaaaa00000000ffaaffaa00000000ffaaffaa
  | 1, 9 => 0x55555555000000000000000000000000005500550000000000550055ffffffffcccccccc000000000000000000000000ffffffff00000000ccccccccffffffffeeeeeeeeccccccccccccccccffffffff00000000ffffffff33333333fffffffffffffffffcfcfcfcfcfcfcfc00550055005500550000000000000000
  | 1, 10 => 0xfcfcfcfcccccccccfcfcfcfcccccccccffffffffffaaffaaffffffff00000000ffffffffffffffffffffffffaaaaaaaa00000000000000000000000033333333fffff0f0aaaaa0a0fffff0f0aaaaa0a0ccffccffccccccccccffccffccccccccf0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0cccccccccfcfcfcfcccccccccfcfcfcf
  | 1, 11 => 0xff000000ff0000ffff0000ffffff0fff0fff00ff00ff0fff0fff00ff00ffffffffffccffcccccccccccccccccccccccccccccccccccfcfcfcfcfcfcfcfaaaaaaaaaaaaaaaaffaaffaaffaaffaafafafafaaaaaaaaafafafafaaaaaaaaa0000000000ff00ff00000000ffffffffffffff00cccccc00ffffff00cccccc00
  | 1, 12 => 0xffffffffccccccccf0f0f0f0c0c0c0c0fffffffffafafafafffffffffafafafaffffffffffaaffaaff00ff00ff00ff00ffffffccffffffccccccccccccccccccfffffffffaaafaaafffffffffaaafaaaff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00ccccccccffffffffcccccccccccccccc
  | 1, 13 => 0xffffffffffccffccffffffffffccffccffffffffffffffffff00ff0000000000fffffaaafffffaaafffffaaafffffaaafffffffffcfcfcfcfffffffffcfcfcfcf0fff0fff0f0f0f0f0fff0fff0f0f0f0ff00ff00ff00ff00ff0fff0fff0fff0fffffffffaaaaaaaaffff0000aaaa0000fffff0f0fffff0f0ffff0000ffff0000
  | 1, 14 => 0xffff0000ffff0000ffff00000000fffffffffcfcfcfccccccccccccccccc00000000333333333333333333333333aaaaaaaaaaaaaaaaafafafafafafafaffffffffffff0fff0fffffffffff0fff00000000000ff00ff0000000000ff00ffaaaaaaaaaaaaaaaaaaaaaaaaffffffff00000000000000000f0f0f0f0f0f0f0f
  | 1, 15 => 0xffff0000ffff0000ffffffffffffffff00000000000000000000ffff0000ffff00ff00ff00ff00ff00f000f000f000f0ffffffffffffffffffccffccffccffccffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000ffffffffccccccccff00ff00cc00cc00ffffffffffffffffff00ff00cc00cc00
  | 2, 0 => 0xffffffff000000000000000000ff00ff0000000000ff00ff00000000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff0000ff00ff00ff00ff0000000000000000fffffafafffffafafffffafafffffafaffffffffffffffffffffccccffffcccc00000f0f00000f0f00000f0f00000f0f
  | 2, 1 => 0xffffffffffffffffffffffffffff000000000000ff00ff0000000000ff00ff00fffffffffffffffffffff0f0fffff0f0ffffffffffffccccffffffffffffcccc00000000f0f0f0f000000000f0f0f0f0ffffffffffffff00ffffffffffffff000f0f0f0f0f0f0f0f0000000000000000000000ff000000ff000000ff000000ff
  | 2, 2 => 0xffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0ffffffffffffffffffffaaaaffffaaaafffffffffffffffffff0fff0fff0fff0fffffffffffffffff0f0f0f0000000000f0f0f0f000000000f0f0f0f00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x1006080380140803010180aa040180802005
  | 6, 0, 0 => 0x4416020981436c000602c041a0a025800190200c0407003000220c058180a0a60003016020a06012c00060080a1809025800110602c041702b000220d0602c040660002c2c070280012c000602c04060a825800110602c04130a3000220c0104c0a12600044180b0101420c000602c0406078258000c058380c0504b0001a0c0581814096
  | 6, 0, 1 => 0x1006020385000c0008830160212015800110602c040711b000080301014002260002c10070006c12c00058084205000258000b010680a1b04b000080b01004002060003016020307c12c00018080e05000798000c058383a0504b0001a0c058082609600044180b0100400c00058080a180d8258000c0e02c100704b00018080380024096
  | 6, 0, 2 => 0x30380b0100412c0006008020009025800110602c04060a300016020b814360960003016021501412c000883016021481580011060080c050930001a0b01018360960003050080380012c00138980407028018000c058080e0512b000180b0305014096000300c050504812c000602c04170a0258000c0105c0a1204b0001a0c0101824096
  | 6, 0, 3 => 0x34180b0106012c000602c0e05000c1800110602c2605053000182d0401c000960003016020985012c0008834180b0104d8002f0602c100704b000180209814240960002c04010006c12c00060080e23090258000c058080e2e04b000220b010180a1b6000305a020301412c00020b00407028018002b0602c040704b00016060282836096
  | 6, 0, 4 => 0x1b81016071b01400e00058080c140d825800110602c041a02b000220c058086a056000080c050906c12c00058080e05000d1800110602c04050c3000180b0101c660960001016020301440c00088301602190158000c058080a0018b000182801004000960003004060a04812c000580826050d8258000d0602c041a04b00016020388c36096
  | 6, 0, 5 => 0xc16808020004b0001a0c05808720960001006070280014c000683016020b82580004018e0040702b0005e0c05808020960001016080380040c000600c040602825800110602c1007003000320c058080c096
  | 7, 0, 0 => 0x30160203814860970003084070280024417000bc180b0101c80097000301602038507a0970002c0e400002836097000645e0c058080e097000307e0b0101c00097000307c0b0101c0a097000bc1602038503609700034181c0580844097000300407028f4240970003016021e00044097000341802000882409700044180b0101c260570002c0e3b02800360970003016020381474097
  | 7, 0, 1 => 0x44180b011300a0070012c180b0101c0a0970003016020392800097000300a001102824097000304c0b010180a09700064182d0101c00097000301638010504409700030920b0101c0a09700034180b0101c90097000301642038500041700030380b2101c0a417000301602028888e097001181a0c058080e0970003016450101c000970002c040702910360970003070020288824097
  | 7, 0, 2 => 0x10160203814005770003070020385024097000301602298180a097001581a0b0101c00097000301614000881409700030040702848125570003016020381412547000301602298140052700044a20c058080e057000300407028488e09700030380b02888140970002c04070007c360970014004070280036097000449e0b0101c0a007000301602038149c097000309a0b0101c0a097
  | 7, 0, 3 => 0x2c04072f814360970002c04072f0003609700000180b01018280960002c04070286c125d700030380b0116c0a09700044185c0101c0a007000300e1400028240970003016022c01c2809700118180b038141409700030045b0280024097000001802030142409600030160203850125570016804070280036097000301602038508e09700030160203814125970003004580381424097
  | 7, 0, 4 => 0x345e0c0581c14097000341602000883609700034180b0101cd009700044180b339980a007000301638010182809700194160232050000970618c16071b0140009800044180b310080e05700064180b0401c00097000301602030141220700030c20b0101444097000307002030142409700010180b010040009700044180b0101cc005700030380b03850140970003016022d85000097
  | 7, 0, 5 => 0x300407380002409700044180b01050002270002c8407028003641700030160203850de097001b8180b011b40a00700044181c058080a227001b0180b0101c0a09700030c20b0101c280970001016380101c0a2070003016023581400097001a8220c058080a22700044180b0104c0a097000bc180b0101cd209700044180202800441270002c0407028f43609700194180b1d81400097
  | 7, 0, 6 => 0x3004073b80024097000441802038500012700030160229814007670002c0a001102836097000301602039d400097000448c0c058080e05700030160702828d0097000301602299d0000970003016730385000097001c8180b0101c00097001a8220c0101c0a1271b83016071b0140009800030380b0101ce009700010160702800142070002c70020288836097000301602039c400097
  | 7, 0, 7 => 0x641602039f800097001941850010140009700030160702800fa417001f09e0b0101c00097000bc180b011ec0a0970002c04070286c1255700030380b0101cee0970003016023d0180a09700044181c058080e147000300479038002409700044180b3c0080e00700030c20b010180a097001a8220c058080e147000e00407028483609700030c60b010180a09700044180b0101c0a487
  | 7, 0, 8 => 0x2c0e140002836097000301602028881282700030380b0101d00097000701607028283609700030160203a04000970002c045b0280036097000bc180b0101c2a09700000160203014360960618c4c07330140009800064180b1c0080e09700030040740000240970001c0a0005048360970002c045803814360970002c7002038503609700030380b011e40e09700030167f0701c0a097
  | 7, 0, 9 => 0x44180b0101c0a687001841602038143609700030160203a180a097000301602038501282700214180b0101c000970003006380101c0a097000dc1684038500009700030160203801060970002c70020301436097000dc180b010180a09700194180b0117c0a097000441a2f0602c04077000301642039780009700064180b038001409700034180b0100400097000305a020280044097
  | 7, 0, 10 => 0x34180b010f44409700030160203a3c2809700238180b0101c00097000311a0b0101c0a09700030c20b010680a09700030160203a3028097000bc180b0101ce8097000445e0c0581c0a0a7000301602038151609700030c60b010680a09700044160202800441b70003004070280114097000301602028011209700220180b0101c0a09700030060702800140970021c180b0101c0a097
  | 7, 0, 11 => 0x301607028012e09700258220c058080e05700044320c058080e0070002c04073b8003609700044160203850001b70003016074a80014097000301602038152809700031260b011a40009700044380b0101c0a1b7000bc180b011dc44097001a8220b0101c0a1b700030160203a480009700044040702800241b700031220b330140009700030160203a40000970002c04073800036097
  | 7, 0, 12 => 0x30160203814129e700030169d0101c0a09700030160203a70000970002c0407400003609700031260b010180a0970003016380701c0a0970026c180b0101c0a09700144180b010144409700034180b0101c0c097000bd340b0101c0a097000301608038500009700044180b0101c8000700034180b1c01c1409700118180b4c81c0a09700260180b0101c0a0970002c04790380036097
  | 7, 0, 13 => 0x288180b010180a09700030160203815420970002c04070286c1282700144180b0101c280970013c160203850000970004418030101c0a007000bc180b038ec0a0970013c380b0101c0a0970003016022997c0a09700030160226050000970003016380101c1e09700030160202a804409700064080b0101c0020700034180b011ec00097000301602038153e0970013c04070280024097
  | 7, 0, 14 => 0x301602039802809700030160203a9c0009700000220c0580826056000301602038154c09700030380b0114c0aa37020301602038d80a0080003016380101c2a0970003016025281c0009700031480b010180a09700030b80203850000970003004530280024a37001a8180b0104c0a09700030385c0101c0a097000bc180b0390014097001a81a0c058080e0970003016070780014097
  | 7, 0, 15 => 0x441a0c0581c000a7000301667330500009700044180b010147a22700030160702aac1409700030380b339980a097001a8180b03814140970003016620101c28097000bc180b0101c3e097000bc18500101c0a09700030160202aa844097000301607000282a09700030ce660280024097000441a0c058e004077000301602038155209700034180b0101d500970003016022985000a37
  | 7, 1, 0 => 0x44180b1c01c0a0a7000301602028015e0970009c16020381400097000bc180b0101cbc09700064180b0100400097000301602038155c09700030380b010504409700030160203ab40009700010060203814000970002c0407028003c207000300414000882409700030160203ab00009700044180b0101cd200700118180b010144409700044180b0701c0a00700031260b011d000097
  | 7, 1, 1 => 0x2d8180b0101c0a0970003016b5010180a097000304c020381400b47000345e0c058084409700044180b011ec0a00700034180b598080e09700030160203850900970003016020385164097000301602038516209700118180b0101c2809700045600c058080e007000300407029202409700000180b010143009600044180b0101c0c057001181802038142409700044180b0101c1e007
  | 7, 1, 2 => 0x30160202888d0097002e0180b010180a0970003016420381400577000101602028004420700031260b1d814000970002c04530280036a370002c0407300143609700118180b010180a09700034180b038ec0009700044180b0101c0aab7000bc180b2101c0a4170003016025b81c0a09700000180b010680a0960203016071d81400098001700407028003609700044180b0101c00157
  | 7, 1, 3 => 0x30160203850d00970007016020288836097000bc180702828240970003016025e814000970001016020385000207000dc180b0105c0a097000080a00110483609700044180b0101c0aa8700000180b0401c0009600031780b0101c0a09700030160203aec000970002cce660280036097002e8180b0101c000970003016b90101c0a097000bc180b028881409700010160e0381400097
  | 7, 1, 4 => 0x11816020381436097001b0220c058080e05700044180b013080e057000311a5c0101c0a097000bc180b0105c0a09700045820c058080e0570002c04070286d8009700030c60b039780009700064180b0100044097000bc180b03850140970003418500101c000970002c041400088360970003016025f8140009700044180b0101ce8007000bc180b0116c0a09700030160702af814097
  | 7, 1, 5 => 0x34180b0101c125d700044180b010180a09700030167f0101c0a0970003016380101c3e09700070160203850360970013c16420381400097000318e020381400097000301607028298c09700064180203800240970002c040702920360970003016020381412c570003016020381412c470002c0464028018609700044180b011dc00227000080e140004836097000dc18500381400097
  | 7, 1, 6 => 0x44180b038ec0a00700034180b0101c7a097000445e0c0101c0a12700030160203b2c125d7000bc180b0101ce009700328180b0101c00097000301602649d00009700030b84203814000970003016020381412c87000445e0c058080a2270003016070007c14097000300602028004409700030380b0101c8009700034180b0101cbe09700064181c058080e0970003004072000024097
  | 7, 1, 7 => 0x2c0407029a036097000301602038159c09700034180b1c00844097000bc180b011e40e09700030160203ac43e09700044180b03900000a700034180b2101c00417000bc180b0101cee097000445e0c058080e147000301602008500009700064180b0101c00cd7000300602038500009700030160702828125d700288180b0101c0a0970003016420381400b470002c04070006d98097
  | 7, 1, 8 => 0x8030101c0a00600030160203801a809700034180b0101c8e09700031a60b0101c0a09700030160e02800440970003418380101c24097000301607690001409700030c60b2d81400097000301602688500009700034180b0008814097000450a0c058080e007000bc180b0101d00097000bc1607028283609700030160203b400009700031480b0101c0a0970003016020381412cf7
  | 7, 1, 9 => 0x31b00b0101c0009700034180b0116c00097000001a0c058080c096000301602078004409700044180b0135c0e00700010180b010180a09700034180700028240970003016020381540097000301607028294209700034180b011600e09700358180b0101c0a0970003004051e888240970004418500101c0a00700354180b0101c0a5d700034180b0101c125570021c220c058080e057
  | 7, 1, 10 => 0x44180b0101cbe05700044180b0101cbc00700044180b6d8080e05700044180b0101c0a5d70003070070282824097000dc180b2d8140009700000180b0105c0a09600044180b013680e05700030160e03850000970002c040720000360970002c040702801b209700030380b0101cd209700064160203800360970003016020a0f44409700034181c0581c140970003004073480024097
  | 7, 1, 11 => 0x30047b0280024097001a8180b0101444097000301602299800a09700000180b030141409600388180b7081c0a0070002c04077000036097000301602000882a097000301602038182809700030040702801be09700030163803850140970003016de028004409700030160203b740009700030160203b700009700034180b1c0080c097000301607028288e0970003004070301424097
  | 7, 1, 12 => 0x1a818020381424097000300407000482a09700044180b0101c0a3d70003016023d8500009700398180b0117c0a09700030380b011ec0a097000441a0c05808002270003016e50101c0a097000445e0b0101c0a1b7002d89e0b0101c0a097000301602028881259700030160203b9000097000341861058080e0970038c180b0101c0a097000301602038504609700030160202aac44097
  | 7, 1, 13 => 0x30040702aa024097000bc9e0b0101c0a0970003038e80101c0a09700044180b02800440a7001a8220c05808260570003416380101c3609700030c20b0381414097000441a0c0e02c04077000301602038515609700044180b1c0080a227001a8180b0101c28097001a8220d0602c0407700030160203b9c00097000441a0c0101c0012700030380b0101c2a09700030c60b3c81c00097
  | 7, 1, 14 => 0x441807028001412700044180b011600e0570002c0407348003609700044180b1c0080e147000dc180b3c81c0009700030160203851500970003016ea038140009700044180b0101c0a5570003416070002836097000301602038d82800700044180b0101c0a4770002c04051e888360970003016e90101c0a09700010180b0401c000970004418380101c0a12700118180b0105c0a097
  | 7, 1, 15 => 0x2c04070301436097000bc180b0114c0aa370002c70070282836097000305802038140009700044180b03850000a7000301602038019809700030380b0101ce809700044181c0581c0a0a70003016eb028001409700044180b0116c0a007000bc185c0101c0a09700000220c058080c0560003016023880044097001a8220c0581c0a0a700010180b0101c0a5d70003004073a00024097
  | 7, 2, 0 => 0x30160202801e0a37003bc180b3c81c00097000bc180b339980a097000301642010180a09700030380b011dc44097000bc180b0101d96097000dc16ee038140009700044180b1c0080c05700044ca0b011900a00700031da500101c0a0970006418280101c0009700030c6933301400097000300477000882409700000180b010040009600034180b0101c12827003b0180b011a400097
  | 7, 2, 1 => 0x3cc180b33014000970002d080702801e409700258180b0101c0a09700030380b010680a09700044180b0101ce0007000300e3b0280024097000441a0b0101c001b7000305a0702800140970003016070282812827000bc180b0105044097001a81602038143609700030160203815e2097000305a380101c0a097000441861058080e057000bc180202888240970002c047b0280036097
  | 7, 2, 2 => 0x3016020007c4409700030040702801ee09700044180b011e40e00700030380b0390014097001186e0b4201c0a0970004416380101c0a1b700030160203bd8000970002c040702aa03609700044180b0101cee00700030160203801ea097000300e4000028240970003016071d85000097000bc1802038502409700034180b0401c0009700030160203815e809700030380b038ec0a097
  | 7, 2, 3 => 0x30a0020385000097000446e0b4201c0a0070002c0477000883609700030160202888125d7000301638011300a09700030380b0101c3e09700030a01c0101c0a0970003004070007c2409700000180b0101c4609600194180b011a400097000349e0b0101c00097001f0180b0101c000970002c04073a0003609700044180b0101d0000700030160203b800009700044160702800141b7
  | 7, 2, 4 => 0x144180b03814140970003004072f814240970003004072f0002409700030040702848125d700034180b0114c00a370003016027c81c0009700034180b0101cc009700000180b0104c0a09600030164c028001409700030160203a540009700044182d0101c0a00700031da0b0101c0a09700034185c0101c0009700044180b0101c0a82700194180b010180a0970003016027c01c00097
  | 7, 2, 5 => 0x30160702801fa09700034180b33998000970003016020397c2809700030160203850125d700030380b0101cbc0970003016fc0397800097003edf40b0101c0a007002e008260101c0a007000bc160202888360970003016026d01c2809700030160203014360971b81016073301400098
  | 8, 0, 0 => 0x1945e0c058080e0504c00022040602c040702802000000602c040702aac12e00001a8180b0101c0a09700000180b0101c001504b800180b0101c0a007f0260005106070160203814130000602c04070a0003e09800000180b011ec0a0004b800160203814000a0d826000000602c04070301412e000003016020383c0009700000180b1c01c0a0a04b8006e0b0101c0a000d826000000602c04073480012e0000030160e0381400097
  | 8, 0, 1 => 0x3b01a0c058080e0004c000180b2101c0a00049060000d0602c8402038001300000044180b1c0080e0570003016670114c0a0004c000ca0c05808cc0500026000000602c040702aa012e000602c04070a00012a380024c160203814001b04c000181c058080e0504a8e0000c0101c0a0009025470000602c04070a1780009800030c60b2101c0a0004c000220c058080e050008a0000008834180b0101c00e000602c04070280186098
  | 8, 0, 2 => 0x34180b0101c000966c001fe110602c0407028020000c058080e143f000130000c810180b0101c0009800030164203814000a04c000000c05808ee0011025c002f0602c04072f8141300006140160203814000980004418fa058080e050040005e0c058080e05049760000c058e0840203814130005c03016020280044098000dc180b2101c0a0004c000000c058080e7400025c006e0602c0407028001300000044180b03814000a7
  | 8, 0, 3 => 0x32020b0101c280004c000002f0602c04070a025c000c058080e0500400130000602c040702801e00980002c040702800360951c000220c058080e6d02802000000602c0e3b0280012e00000bc18020381424097000bc180b338080e0504c0001863498080e05000260002f0602c045303814130000602c04c90385000098000005e0c058080a2204b801f60c058080e0500026000b80602c04070a00013000178304c0b0101c0a098
  | 8, 0, 4 => 0x30160203814001e04c000ca0c058e00407028260001106070160203814130007983016020381400098001a8220c058080e0504c001700c130080e0500026000110602c840203814010000602c0407028001303800044180203814001204c0005e0c058080e0523826000650624c1602028001300006184c60b0101c0a098001941a0c058080e0004c00019020e02c040702826000000602c0e400002812e000883016020280044098
  | 8, 0, 5 => 0x180b0101cbe0504b800000c058080e5e00025c00000602c040702824bae000602df802038500009800030160702800141b04c000000c05809b40702825c00e20602c040702800130000602c700203814360985c0301602039980a0004c800000c05809ae0700025c00650602c0e0500028130000602c044c0381400098000641a0c058080e0004c000000c058080e000f825c00000614004070280012e000883016020385000098
  | 8, 0, 6 => 0x10180203814001204c000189305808a605000260000d0602c045303800130000602c0407028001257800000180b0101c0a3d04b810180b0114c0e0500026400000683016020008812e001783016020381412418000005e0b0101c0a1b04b800080c058080a00110260000d06098160203800130000602c04ee0381400098000bc180b0101ccc0504c0020a0c058080e0500026001040602c0407028001300017830c60b0101c0a098
  | 8, 0, 7 => 0x3016380114c0e0504c00018260581c0a000502600011058080e050006c13000060701602038144409800030160702800150604c000000d06070160203825c00040602c04070a00013000000301638010144409700044ca0c058080e05004000080c0e02c0407028260000c0101c0a0011048130000003016420381400417000001a0c0101c001204b8001a0c0599c0407000260000c1302c700203814130001b8bc180b0101c0a098
  | 8, 0, 8 => 0x180b0116c0a0004b80000000602c0406028258000c058080e050042013000058080e050006c1307800000180702800141204b800000c05808b00702825c00000602c70020385012e00068301602039a40009800000180b0101c0a092ab800180b2981c0a0005026000000602c04070291c12e00000307002038142409700044180b0101c0a000dc000000c05814002205025c002f0602c040702828130000602c04070a00044098
  | 8, 0, 9 => 0x30160229814000951c000000c3082c040702825c00110609816020381401000068301602038002a098000341863058080e0004c0005e0c4982c0407028260000c3182c0e6602800130000883016024201c0a00800000180b1c0080c0504b8009e0c058080e0500026000003282c04640280012e000602c0e05000281220800030160202800440984c000180b1c0080e0504882000000602c0e140002812e0000030380b0381414097
  | 8, 0, 10 => 0x220c0101c0a00093800220c0599c0407028020000c3082c70020381413000000301602039c00009700030c60b1c0080e0504c0001a0c058080e00049060000b0101c0a001106c13000000341602038003609700044180b0114c0e05004000189305808cc0500026000370618c160702800130000202c0407028003609800034180b0101ccc0004c000180b0101c0a0004ad2000000883016020280044e040602c04073301400099
  | 8, 0, 11 => 0x34180b0101c000a04c000000c058080e8000025c00000581c0a000506c12e00061080407028002409800044180b0101c0a00104000a22f0602c040702826000000602c04790380012e000002c7002038143609700000180b0101cee0004b80000110602c04070a001c003706830160203800130000618c1607028001409800000220c0e02c040702b800180b210080a00110260000035044180b0101c0ae001b83016073301400098
  | 8, 0, 12 => 0x30160702800140981c000185c058080e0500026000560602c040702800130000602c040702801e4098000101826058080e05004000000c058080e0504a09c002f0602c04070282547000000dc16840381400097000dc180b03814000a04c000dc110602c040702802000ef06830160203800130000883016027081c0a00800030160e0101c0a0004c000180b210080e1400026000370602c700203814130000607016420101c0a098
  | 8, 0, 13 => 0x2c040702800370b04c0001893058e0040702826000461783016020381413000088301602038140041800194180b01014002204c0000011058080e050006dc00e617830160203814130000602c04070280013078000101602038140009104000220c058080e66028020002f0602c049903814130007d844180b0101c0a00800428180b0101c0a0004c0001a0c4982c040700026000461b8301602038141300008830c60b0101c0a008
  | 8, 0, 14 => 0x30160203814007d04c001aa2f0602c0407028260000c058080e140006c1300086034180b0101c0009800000a20c058080e0504b800004f058080e0500025c00110602c04070280015000000301602260140009700194180b0101c280004c0001891058080e0500026000650607016020381413000059080407028003609800031260b03814000a04c000180b0101400220d826000111b830160203814010003283004070280024098
  | 8, 0, 15 => 0x321a0b0101c0a0004c000180b0114c0a00110260000c0580908070a0001300008831260b0101c0a00800000180b339980a0004b8006e04058080e0500026000000602cc4020381412e000609816020280044098000445e0c058080e0504c001c4110602c0407028020000d0602c040700025470000003016022981400a3700044180b0101cc805004000000c058080e6002825c00190602c04070a0001300000030b8020381400097
  | 8, 1, 0 => 0x3016670101c280004c000160203814001b87026000002303016020381412e000607016670101c0a098000301602028004409104001fe0c058080e05000260000c058080e0500026130000602c0453038500009800030ce0203814001204c000181c05808a6070282600065058080e050006c130000003016020a0004409700030045303814001204c000000c0e02c040511025c000c1302c04070a000130000003004050008824097
  | 8, 1, 1 => 0xbc180b0101c0a2204c000000d17830160203825c002f02030160203814130000602c04070a00012208002e0180b1c0080e0504c000180b890080e05000260000c058080f1102800130002303016380101c0a098000301602038140009294000180b01014002288026000000607016020385012e000003016780101c000970003016b51c0080e0504c0021e0c058080e0500026000000602c04070292012e000003004070a00024097
  | 8, 1, 2 => 0x30c60b0101c280004c00018610e02c0407028260000b0114c0e050006c130000644c380b0101c0a098000005e0c0581c0a0a04b800000b0101400220d825c000c05908045b028001300008834180b0101c0009800000180b0101c0a6804b8004c0b0101c0a000d826000000202c04070280040e0c1302c0407330140009900010182d0101c0a0004c0001863058080a0011026000110602c040702801470005c03016070280014098
  | 8, 1, 3 => 0x320c058080e0004b800180b0101c2800049060000d0602c047903800130000002c04070a0003609700030380b0101c0a0920c000001c058080e050d825c000c058080e660a00013000060080e050004812418000301653038ec0a0004c000220c058e00407028260000c0e02c040733014130001b8301602028004409800000040702800241b04b80016670101c0a000d8260000c058080e360280013000060080e660280024098
  | 8, 1, 4 => 0x450180b0101c0a0004c0001a040602c04070002600000088bc180b0101c0ae000602c04070a000140980000018030101c0a0004b8001863130080e05000260000c0e02c040702828130000602c04070a1d00009800030040702800141204c0006e0c058080e140002600037060701602038141300000030160203900000970003016020381400093b400022b80602c04070280200037060080e0500048130000883016070280014098
  | 8, 1, 5 => 0x2c040702800360920c000000c058080a3d11025c00040602c0e050002813000328301602298140009800031d00b0101c0a0004c0001602039980a000d826000000683016380101c12e005c0101602038140009800010180b1c0080e0504c000180b0101cc814000260002f0602c840203814130003182c0407028003609800031260b01014002204c0001915058080e05000260000d0602c040700088130004d03016020381400098
  | 8, 1, 6 => 0x683016070002812e000624c16020385000098
  | 9, 0, 0 => 0x602c040732014000980602c040702800140981b830160203814000980602c040702800124180002c040702800360970602c040733014000980618c160203814000980602c04070280012208000301602038500009700030380b0101c0a09700030040702800240970602cce0203814000980602c04530381400098000301602028004409706098160203814000980602c04840381400098
  | 9, 0, 1 => 0x602c0407028003609832830160203814000980602c8402038140009800044180b0101c0a00700030160702800140970003016380101c0a0970602c0407028004409800034180b0101c0009702030160203814000980883016020381400098000bc180b0101c0a0975c030160203814000980602c04070280012a380624c16020381400098
  | 10, 0, 0 => 0x3016020381400097
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
  | 6 => 67
  | 7 => 76
  | 8 => 85
  | 9 => 76
  | 10 => 67
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff0000003ffc03f003ff00fc0f0000000038e003f0038c00fc0df0fe03f03f03c00fc3f0f003cefffffffffffffc00000000000000000000000003ffffffff0000000003ffc00003fffc0000fff0ff0000003ffc000003f000000e00f1e38e38e3338e338ccce32d
  | 0, 1 => 0xf0fe03f03f03c00fc3f0f003ce000003ffc00003fffc0000fff0f0fe03fffffffc0fc3f0f003ce000003fffffffc00000000000000000000000003ffffffff0000fffffc003ffffc0003ffff000ffffffc00000000000000000000000003ffc000000fc0000003c0
  | 0, 2 => 0x3ffc03f0038c00fc0dffffffffc000000003ffff000f0f01fc00000003f03c0f0ffc31fffffff03f03c00fc3f0f003ce000000003ffc03f003ff00fc0ffffffffffffffc00000000ffff000003ffffffffffffffffffffffffffffc003fc0ffc00ff03f0
  | 0, 3 => 0xfc0fc3ff03c0f0ffc3100000000000003ffffffffffff0000000038e003f0038c00fc0d00f1e38e38e333ffffffffe32dfffffc00000003ffffffffffff0000000038e003f003ff00fc0dfffffffffffffc0fc3f0f003ceffffffffc71ffc0ffc73ff03f2
  | 0, 4 => 0x3fffffffc000000000000fffffc00000003ffffffff000000f1e0000000000000000000000000000038e003f0038c00fc0d00f1e3f03803000fc380c003cc00ffffffc003fc0ffc00ff03f000fffc003ffc000ffc00ff03f000000000000000000000000000
  | 0, 5 => 0xf1e3ffffffff8e338ccce32d00f1e3f03803000fc3f0f003cc0000000000000000000000000000000000000003ffffffff000000f1e3fffffffc0fc380c003cc0000000038e003f0038c00fc0d000000003ffc03f003ff00fc0f000000000000000fc3f0f00000
  | 0, 6 => 0x3fffffffffffc0000fff0fffffc00000003f0000000fc00000000003ffc03f003ff00fc0f00000000000003ffffffffffff00f1e3f03f03c00fc380c003cc000000003ffc03f003ff00fc0fff0003ffc003fc0ffc00ff03f0000000003ffffc0003ffff000f
  | 0, 7 => 0xf00000003ffc000fc3f0f0000e000000003ffc03ffffffffe00d00fffffff8e3ff8fff8cffe3fdf0fe03ffff03fc0fc3f0f003ce00000000000003f0000000fc00ff0e1c00071ccc0000000000020000000038e00380038c00e00d00f1e3fff8e333ffff8cccfffd
  | 0, 8 => 0xff0e1c0000000071cc73331cd200f1e3ffffffffffff8cccfffdffffffffff03c00fc3f0f003ce00f1e38e38e333ffff8cccfffd00ffff8e38e3338fff8cffe3fdffffffffc00003fffc0000fff000000000000000000000000000fffffff03ffffc0fc3ffff03cf
  | 0, 9 => 0x3fffffffc00000000000000f1e38e38e3338e338ccce32d00f1e000000003ffffffff0000ff0000003ffc03f003ff00fc0fff0e1ffffffffffffffffffffffffffc003ffc000003f000000eff0e1c00000003ffffffff1cd2ff0e1c00071ccc000073330002
  | 0, 10 => 0x3fffffffff0000000fc0000f1e00000000000000000000000f1e000000000000000000000fffffc003ffc03f003ff00fc0fff00000000000000000000000000f1e3ffffffffffffffffe32d00000000000003fffffffffc00
  | 0, 11 => 0x3ffc0380038c00e00d000003f00000000fc0000003c000f1e00000000000000000000000000000000003ffffffff0000ff000000000003f0000000fc0000000000000003fffffffffff000fffc0000000000000000000000f1e38e38e333fe338cccff2d
  | 0, 12 => 0xff0003fffffc03ffffff00ffff00000000000003f0000000fc00ff0003fffffffff003ff00fc0f000000003ffc00000000000000000003ffc00003fffffffffff000f1e3fff8e3338e338ccce32d00f1e3fff8e333fffffffffffd0000000038e003f003ff00e00d
  | 0, 13 => 0xf1e3f03f03c00e0380c0030cff0003ffffffffffffffffffff000000003ffc03f003ff00fc0f00f1e3ffffffffffffffffffffff0000003ffc03f003ff00fc0f00f1e3fffffffffffffffffffff00000003ffc000003f000000eff0e1c71c71ccc000000001cd2
  | 0, 14 => 0xf0ffffffff03fc0ffff0ff03feff000000000000000000000000ff0003f03f03c00003f000000eff0000003f00000003f000000e000003f0000003ffc00000ffc0ff0003fffffffc0003f000000ef0fffff03f03c00fc3f0f003cef0fe03f03f03c00fc3f0f003ce
  | 0, 15 => 0xf1e3fff8e333ffff8cccfffd000003f03f03c0000000000000000000003ffffc0003ffff000ff0fe03fffffffc0fc3f0f003ceff0000003ffc03f003ff00fc0ffffffc0038e003f0038c00fc0d000003ffc000000fc0000003c0f0fe03ffff03c00fc3f0f003ce
  | 1, 0 => 0xf1e3ffffffffffffffffffff00f1e0003ffc0380038c00e00d000003fffffffc0fc3f0f003ce000003ffc00000000000000000fffffc00000003f03c0f0ffc3100f1e000000000000000000000ff0000003f00000fc3f0f0000efffe03f03f03c00fc3f0f003ce
  | 1, 1 => 0xf1e3fe38e3338ff38ccce3edfffe03fffffffc0fc3f0f003ce00f1e38e38e333ffffffffe32d00f1e3fe3fe3f38e338ccce32d00f1e38e3fffff8e33ffffe32ffffffffffffffc0000000003ff00ffffffc003fc0ffc00ff03f0000003fffffffff003ff00e00d
  | 1, 2 => 0xfffffc003ffffc0003ffff000f00f1e3fffffffffffffffffffffffffff03f03c00fc3f0f003ceff0e1c71c71ccc71cc73331cd2ff0000003ffc03fffffffffc0ffffffff03f03c00fc3ffff03cfff0003fffffc03fffffffffffff0ffffffff03fc0fc3f0f003fe
  | 1, 3 => 0xfffffff8e3ff8e338ccce3fd00f1e000000000000000000000ff0e1fffc00003fffc7333fff2000003f03f03c00fc0000003c000f1e3fffffffffffffffffffdff0003fffffffc000000000000000003ffc000038e300000e32000f1e3fffffffc000000000000
  | 1, 4 => 0x3f00000000fc3f0f003c0ff0e1c00000000000000001cd2fffffff03fffc00fc3f0f003ce0000000038e003fffffffffc0dff000000000000000000000000000003fffffffff0038c00fc0d00f1e0003ffffc00038ccc000d00ffff8e38e3338e338ccce32d
  | 1, 5 => 0xffffffc000000ffc000003f000f1e3ffffffff8e338cccfffffffffff03ffffc0fc3f0f003cff0fe03f03ffffc0fc3ffff03cf00f1e38e38e3338e338ccce32d00f1e3fff8e3ff8e338ccce32d00f1e38e38e3338e338ccce32d00f1e38e38e3338e338ccce32d
  | 1, 6 => 0xf1e3ffc000038e300000e32000f1e3ffffffff8e338ccce32dfffffffff8e333ffff8cccfffd0000000000000000000000000000f1e3fff8e3338ff38ccce3ed00f1e3803803000fc3f0f0030c00f1e38ff8ff3ffe3f8fcfff3df0fe03fffffffc0fc3f0f003ce
  | 1, 7 => 0xff0000003ffc03f003ff00fc0f00f1e38e3fffff8e338ccce32dff0000003ffffff003fffffc0f00f1e000000003ffffffff0000fffe03f03f03c00fc3f0f003ce000003fffffffc0fc0000003c000f1e3ffc00003fffc0000fff0000003ffffffffffffffff0000
  | 1, 8 => 0x3ffffffffffff00f1e00038e3300003ffff000d00f1e000000000000000000000ff0e1c0000000000000000000000fffc000000000ffc00ff03f000f1e38e3fff33fe33ffccff2f00f1e3ffffffff8e338ccce32d00f1e000000003ffff8cccfffd
  | 1, 9 => 0xff0e1c00000000000000000000ff0e1c00000000000073330002f0fe0000000000000000000000fffffc000000000fc3f0f003cef0ffe3f03f03c00fc3f0f003ce000003fffffffff03c0f0ffc31fffffff03fffc3ffc3fff0ffcfff0e1c00000000000000000000
  | 1, 10 => 0xf0fe03f03fffc00fc3f0f003ce00f1e3fffffffc000000000000ffffffffffffff8e338ccce32d00000000000003f03c0f0ffc31000000003ffc038e338ccce00df0fe03f03ffffc0fc3f0f003ceff0000003f0003f003f000fc0ef0fffff03f03c00ffff0ff03fe
  | 1, 11 => 0xfffffffffffffc00000000ffff000003ffc003fffffc0000fff0f0fe03f03f03c00fc3f0f003cef0fe03ffff03fc0ffff0ff03fe00f1e3fff8e333ffff8cccfffd00f1e38e3fff338e338ccce32dfffffc00000003ffffffffffff000003ffc000000fc3f0f003c0
  | 1, 12 => 0xf0fe00003ffc000003f000000efff1e3fffffffffe33ffccff2f00f1e3ffc00003fffc0000fff0f0fe03f03f03c00fc3f0f003ce00f1e3fffffffffe338cccff2d000003ffffffffffffffffffff000003ffc00003fffc0000fff0fffffff03f03c00fc3f0f003ce
  | 1, 13 => 0xf0fe03fffffffffffff0f0fffeffffffffc0000000000000000000f1e38e38e333ffffffffff2dfffe03ffffffffffc3fff0ffcfff0000003ffffff003ff00fc0f000003ffc003fffffc00fffff000f1e0000000038e338ccc0000ff000000000003ffffffff0000
  | 1, 14 => 0xfffffffffffffc000000000000fffe03f03f03c00fc3f0f003ce0f01fc0fc0fc3ff03c0f0ffc3100f1e3fff8e3ff8fff8cffe3fdff0003ffffffffffffff00fffffffffc000000000003ffff000f00f1e38e38e333ffffffffffff000003ffc003fc0ffc00ff03f0
  | 1, 15 => 0x3ffffffffffffffffffff000003fffffffc00000000fffffffffc003ffc000003ff00000fffffffffff03c3fffff0f0fffe000003ffffffffffffffffffff000003fffffffc000000000000f0fe03ffc000000fc0000003c0ffffffffc000000fc0000003c0
  | 2, 0 => 0xfffffc00000000000000000000000000003ffffc000000000000fffffffffffffff003ff00fc0ffffffffffffffffffc0000fff0fffffc00000000000000000000fff1e38e3fff33ffffffffff2ffffffff03f03c3ffffffff03ce00ffffffc003fc0000000003f0
  | 2, 1 => 0xffffffffffffffffffffff000000000000000003fffc0000fff0fffffc003ffc03fffffffffc0ff0fe03ffffffffffffffff03ceff000000000003f003ff00fc0f000003fffffffffffffffffff000fffc00000000000000000000fffffc003ffffc00000000000f
  | 2, 2 => 0xffffffffc00003fffffffffff0ff0003fffffffffffffffffc0fffffff8e38e333ffffffffe32dfffffffffffc03ffffff00fffffffffc003ffc00000000000000000003ffc003fc000000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff1020927ffc03f243ff00fd4f3310209279e403f2439c00fd4ff0fe03f03f03c09fc3f0f027ceffffffffffffff6dbf6fffdab9cccd9b6db6dbffffffffff0000222247ffc92403fffc9000fff6ff1020927ffc03f243ff00fd4f11f1e38e38e3338e338ccce32d
  | 0, 1 => 0xf8ff13f93f93e89fc3f0f027ceaaab57ffedb6abfffc9000fff6f8ff13fffffffdbfd7f5f56fce888913fffffffd24952555480044448924924957ffffffff0000ddddb80036dbfc00036fff0009fffffe492492aa492a4aaa92b9222247ffc92403fffc9000fff6
  | 0, 2 => 0xbb1020927ffc03f243bd00fd4f5554abffc9240124964aaa48090700ec0000000240280a0a9031fffffff93f93eadfebfafab7ff111020927bec03b243bd00ed4fbbbb76db6db6a800000000ffff000001b6db6d55b6d5b5556d46eeefdf6d8413fc4dbc42ff12b0
  | 0, 3 => 0x6c06c1520140505480000000000000000924090002546bb1020927df403f2439c00fd4f55f5ebaebaeb77ffffffffe32d7776ec00000002db6adaaab7ff771020927bec03f243ff00fd4fffffffffffffffffffffffffffccefdf6d861bfc0dbc63ff02b0
  | 0, 4 => 0xeeefdfffffffff6dbf6fffdab0ffffff6db6dbffffffffff92b9fffffe492492aa492a4aaa92b91110209279e403b2439c00ed4f33f3e7f9398322dfeb98c8b7ff00efdf6d8003fc0dbc00ff02b08866cc927ffc01292925aa4ab0888912492492a8000000000000
  | 0, 5 => 0x99f9f3ffffffffaeb7adddeb2d77f7eff93b8362dfebfafab7ff444489249249576dbf6fff0000eeefdf6db6dbffffffffff92b0bbfbf7ffffffffffffbdddffffbb9932db7df6abf2439c00fd4f551020927bec03f243ff00ed4f44448924924957ffffffff0000
  | 0, 6 => 0xaaab57fffffffffffdb555fff6fffffedb6db6abfb6adaaaffff331020927bec03f243bd00fd4f888912492492a8924090002546bbfbf7f93f93eadfebb8d8b7ff991020927ffc03b243bd00ed4fff102124a4915644964a559009222246491249564929255592b0
  | 0, 7 => 0xf85401b6fffd55bfd7f5f56d4edd54a9b6fffd57ffffffffe90d11ffffefb8e3ff8fbf8cffe3bdf0ff13fdbf03fc9fd7f0f527ce222246db492403fb689000fff6880810000410880000000000003110209279e403b2439c00ed4f33f3e7fff9e733ffff9cccffff
  | 0, 8 => 0x66060c000000005148522214d2bbfbf7ffffffffffffbdddffffffffffffffb7ebfffffafaffff33f3e78e38e333df7b9cccf7ff11f7ef8e38e3338f3b8ceee3bdffffffffedb6abfffedaaaffff222246490000024928000092b0fdffbbf03fdbfc9fc3ffff27cf
  | 0, 9 => 0xaaab57ffffffff6dbd2555dab077f7efcf38e333cf3bceeef3bd77f7ef6db2cb77ffffffff92b9ff9932db7ffeabf243ff00fd4f66060db6db6d55f7ddf7777dd6fffffedb7ffeabfb6bffaaffff66468d24924957ffffffff14d2cc0c18000618cc000063330000
  | 0, 10 => 0xaaab56492492aa4928000092b0aa8913fffffffff6d5b555fd4633f3e649208222492a088892b977f7ee49208222492a4aaa92b9fffffedb7ffeabfb6bffaaffffff9932492492aa40024a009009ddfdfbffffffffffffffffeb2d664489b6db6d57fffffffffd46
  | 0, 11 => 0x991020927ffc03a203ad00e90d222247f9090002dfe89000b7f699f9f2492492aa0822088882296666cf6d924957ffffffff92b0ff1020926db403f242da00fd4f6666cd24924957ffffffffb7f611fffe492082aa092a08aa82b933f1e39e79e733fe739cccff6f
  | 0, 12 => 0xff3267fffffc03ffffff00ffff22000092492403f2409000fd46ff9933fffffffff6d7ff55fd4f880000927ffc012001250048006666cfffdb6d57fffffffffff611f1e3fff9e733aeb78ccceb2d77f7effffbef77ffffffffffff551020823ae803f243ff00e10d
  | 0, 13 => 0x99f9f3f93f93ea8ea3a8d8a32dff1021b6fffd57f6d7ff55fd4f000000925b6c01b241b5006d4633f3e7fffbef77ffffbdddffffffbb76db7ffeabfb6bff00ffff11f1e3befbef77bef7bdddef6ff81000927ffc01b243f5006d4eaa0a1451451488000000001cd2
  | 0, 14 => 0xf0ffdffdbf03fc9ffff0ff27feff54a800249002492a4aaa9009ff9933f93f93ead6c3fa50b54fff1020903f9002d243fa00b54f222247fb492403ffe89000fff6ff9933fffffffff6d7ff55fd4ff0ffdff93f03e89febf0fa27fef2fe47f93f03c2dfebf0f0b7fe
  | 0, 15 => 0xbbfbf7fffdf7bbffff9cccffff888913f93f93e804812050000000000000124954000125550000faff57fffffffffffff5f5fffeff3266db7ffc03fb6bff00fffffffffedb7df6abfb6bdeaaffff202203ffc92401bfd490006fc6f0fe03ffff27c1bfd7f0f06fce
  | 1, 0 => 0x55f5ebbefbef77ffffffffef6f99f9f2db7ffeabaa23ad88eb2d000001b6db6d55b6d5b5556d46000003ffc92401249400004800fffffe492492aa492a4aaa92b955f5ea08208222492a4aaa8229ff54a9b03f9142dfebfafab54ffffe23f03f93c2dfc3faf0b7cf
  | 1, 1 => 0x33f3e7ff39e333dffb9cccf7ffffff33ffffffffffd7fff5ffcf77f7efefbaeb77fffffffff3bd99f9f3ff3ff3fb8eb3acdce32d11f1e38e3aeb778e33addde32d99bb76492492a80000000002b90066cd248001540dbc00ff02b0dd9933fffffffff6d7ff55e90d
  | 1, 2 => 0x5554a80012495400036fff000999f9f3ffffffffbef7bdddef6ffdffbbf03f93e89fc3fafa27cf66060c30c30c4471cc73331cd2ff54a9b6fffd57fffffffffd4ff5feabf03f03c09fc3fafa27cfff76effffffd57fffffffffffff0ff57f93f03e89fc3f0f027fe
  | 1, 3 => 0x11fbf7cf38e3bb8e338ccce3bdbbfbf6492492aa492a088892b966264fffc92403fffcd222fff6aaab57f93f93eadfe9b050b7f6ffffffffffffffffffffffffffff9933ffffffff64976f55d809002043ffc92403aeb48000eb24ddfdfbffffffff6dbf6fffca29
  | 1, 4 => 0x6666cff91b0142dfebfafab7f6220204000000000000000014d2fffffffb7fffebffebfffaffff7754a9b6fbed57fffffffffd4fff10200024900240024a009009bb9933fffffffff6d7bd55fd4f99d9b00036dbfc00032ddd000911ffffcf38e3bb8f3b8ceee3bd
  | 1, 5 => 0xefdf6d8002a80dbc00aa02b011f1e39e79e7338e338cccef6ff9ff33f03f93e89fc3f0f027cff0fe03f03f4bd49fc3f5f527ce99f9f3cf3cf3bb8e338ccce32d11f9f3efb8e3ff8eb78cdde32dbbfbf7cf3cf3bbcf3b8cccf3bd33f3e7cf38e333cf3b8cccf3bd
  | 1, 6 => 0x99f9f3ffedb6abaeb68888eb2dbbfbf7ffffffffefbfadddfbbdfffffffffdf7bbffffdeeeffff6666ce49000002492a4aaa92b031f3e3fff9e733bff79cccefef55f5eba83a8362dfebfafaa32d11f1e38ef8ef37ae378dcdeb2df0fe03f6ff6fd5bfd7f5f56fce
  | 1, 7 => 0xff76eedb7ffc03fb6bffaaffff99f9f38e3efbff8e33addde32dff1020927ffd57f243ff55fd4fddfdfb6db6dbffffffffff8229fffeabf03f93c2dfebfafab7cfaaab57fffffffffffdb555fff677f7efffe9a623fffedaaaffffcccd9bffffffffffffffff4800
  | 1, 8 => 0x44448924924957ffffffff254655d5a80032cb7400036fff0009ddfdfa492492aa492a4aaa8229aa0a14410410880000000010900066cc00000000092800aa02b011f1e39e7bef33be73bdccef6f11f1e3befbef77aeb7adddeb2d3372e400000002db6a9888b7ff
  | 1, 9 => 0x66060c0000000041084222109044040800000000000042220000f8ff12492492a8090240a002887776ec00000002db6adaaab7fff9fff3f93f93ea9fe3f8f8a7ef888913fffffffd249525554800fffffffb7fffebffebfffaffffcc0c1800041088000042220000
  | 1, 10 => 0xf8fe03f27fffc1bfc3f5f06fcebbfbf7ffffffff6dbf2ddddab9ffffffffffffffefbfeffffbbd000000000000000000000000009950a1b6fffd57aeb7addde90df8ff13f03fdbfc9fc3f5f527ceff1020927fb403f243fa00fd4ff0fecff03f03c09febf0fa27fe
  | 1, 11 => 0x999930926db6a8000000006d4f22ab57ffc927fffffc9055fff6faff57f93f93eadfebf0f0b7fef0fe03f4bf03d49fd7f0f527ce11f1e3bef9e733bef79cccef6f99f1e39e7fff33ae33adcceb2d5554a8000000009242daaa254f606603ffdb6d55bfd7f5f56fc6
  | 1, 12 => 0xf8ff12db7ffea9bb43f5a06fcefff9f3fffffffffef7ffddff6fbbfbf7ffedb6abfffe9888fffff6fecff93f03c2dfebfafab7febbf9f3fffffffffef7bdddff6f222247ffdb6d57fffdb555fff6000001b6c92401b6d490006d46f7feeff03f03c2dfebfafab7ff
  | 1, 13 => 0xfaff57fffffffffffff5f5fffeffffffffedb6ab6dbe4aaadab977f5ebbefbef77ffffffffff6fffff33ffffffffffd7fff5ffcfff9930927ffffff243ff55fd4f222247ffc92557fffc9055fff699f9f36db6dbffaeb7addd8229ff54a924b6d957ffffffff9009
  | 1, 14 => 0xbbbb76db6db6a800000000dab9ffff33f93f93eadfc3faf0b7cf0700ec06c06c17603c0f0fd83111f1e3aeb8e3778eb78cdde32dffbb77ffffffffffffff55ffff5554a80000000000024aaa000911f1e38e38e3339e739ccce76f00000124800154049400550000
  | 1, 15 => 0x444489b6db6d57ffffffff6d4600000092492400000000006d46ddddb80036daa800036faa0009ffffffffffb7ebfffffafaffff888913fffffffdb6d5b5556d46000001b6db6d55249525554800f8ff13ffedb6a9bfd6d0a06fceffffffffedb6abfffedaaaffff
  | 2, 0 => 0x7776ec00000002492a4aaa92b98889100036dbfc000125550000ffffffffffffffffffffffffffffffffffffffffffffffffffffddddb8002492a800024aaa0009fff5ebbeffff77ffffffffff6ffffffffdbfdbffffffffffb7ff00ab56490002a80000000002b0
  | 2, 1 => 0xffffffffffffffffffffffdab922224400000002db689000b7f6fffffffffffffffffffffffffffcff9bffffffffffffffff6fce77102000000002d242da00b54feeefdffffffffffffffffffff600efde490002a8092800aa02b0999930002492a8000000000009
  | 2, 2 => 0xffffffffffffffffffffffffffffddbbfffffffffffffffffd4fffffffefbefbfffffffffff3bdfffffffffffeabffffffaafffffffffedb7ffeab692b6faadab90089136d8003fc049400550000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 104 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 104 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 278 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 278 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 278 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 278 then wireAt i else 0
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
  | 5 => 3
  | 6 => 214
  | 7 => 1187
  | 8 => 767
  | 9 => 36
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x87d984d0633471731fe663c4
  | 6, 0 => 0x4c1e566349f10186483f27024751962146e03019466328b545b406ff44ad84c2433ce21e41b8b7e93ea349013e0b39bc3cf39c9f395c42e53887385d382d9d2937c774c1374a80133482503134480bfe32fade3432ebeb0f2f40cc002cc0f24d2c516c032a2b8170292a12a52924fbd7283c5e9024f8020024c3036a24a89ec024772e7921b11b4a207ec37d1ee966ba1b9ba1ba1b6cbf431a7088f819a157d91914031318d08fb71697420c1596b80714d8d62013df903c137e030612bec8fc110d284b105879710f6cfaec0ab928630a27e45f08175e02077d5e33076e9b6e0666d209053d825404e3e72004382ea102c25bdc01afa98301528d5a009c1dbf
  | 6, 1 => 0x99ba2f889987b0dc9855c577980b42eb967649b9954361a093f671c693da41a38ebae8008a764f4788ae79e588169cf987b3a6ec8688673e8647793485b5bffc84897241844fdc0783ffc6c9839f0c807ebc6d057d963a3b7d3ab78f7d0b07b17c88f4c87bff4cd57a90706e7a3b044178aad96f786a6ca97540c42d75026df27419b07c73d382db70d9e3796eef22886e4c30f76b6d12106a8b06d9692aadab676a836c674139a9654e72d263b00b9862b5ebc261e3f17d61b6f72060abfac46083d9e0602d2cac5f48f3fc5f3eb9725def481a5bee423e5b7d5d1d5910660453c3abde5302f55b5248c60351cbd1554fc3a6404f3b36a54f26c2714df21ff7
  | 6, 2 => 0xe7fb1037e4bd9f21e4a4aa8fe3577f2ee307f2fee18098c9e0faa10ce043ab3cdff6a52fdeb702a7dbd0d86ad9ce0a43d8a9f0f8d883713ed7d3e598d58e11abd4ab8191d3b9cc5cd288ff04d20d86ddd0c708b2cf963701ced46fdfcdc72a6ccc835641cbb707a0cafaf866ca2bf7dbc99e58eec725a5c0c6e64333c4e6aa82c1809358c1077b21bf8a669bbf87dc49bd857977bd4f6853b9d21d47b950e19fb8f756e3b48073d6b3bcd150b2a7c5bdb19bac48b081973daf88469eaf740a71ae36e2c0acacef26abfb8dc8ab8c60d0aaca58e6a7591efea5edb44aa539bb35a4628d7aa36e0842a30371a7a2ce1711a2cc6d9d9f9b28ce9a93059099e75352
  | 6, 3 => 0xfde4b463fd68569efb369e6bfa8213b1f959667cf8876c37f7be7622f75b44eff626f1b4f43e5c13f3d2d48df2aa53b7f26e8c91f1169a96efe1f420eef2e724ee843f1fee0a9ba3ed65135dec46a98feb34aa38ea711cab
  | 7, 0 => 0xd2eb4f20d1410b50cb37f490ca807f80c902a490c51f0e90c18f2de0ba5e8ac0ba052fb0b691bf30b6823d50ae9daa00ae66ab50ab151050a731c6f0a44ae240a35e04f0a1a357c09e905690990f8f6095ced4b08cc92b408c604af085e96e2085d631f080ed28007a8ecb8079d593f067b72fa06702c4b05f4b6be05e56fe5059368410531292b052e909a04c274a2047e33be0472b37b0439375004311bd2042626ef03b4ae7b03afe77803490a2402f1115b02d6b59702c735ee02b5072002af43b60285c8da0218019b0217f6ea020c792f01f65bcb01b3d98b0184448501701e9d00e7463600e3454100bde8f600bd337000957acb005a07ef002483ea
  | 7, 1 => 0x19edad7f19d25a4c19574436193f4ae419269e71190d62d619011df918fa936918ee90b7187aa23a1874ded018696a6818639dcd185335d2181c0ca31749637516d5435716aed34e16658c1a166030cc162a77ff160f47b915bd1ec4158a5a4a157ca56d1536f5a0152a4a5f1513d52b1475d86e14675938143cdd4213cdcef5137d159a13525e141300b68012b0971f12a87f78124f981e12473506120d0f3e11ef46d711949130118e29a21164664f1101aadf10f0ded70fe8f2f00fb2c18e0f9bb3750f951dac0f944e600f8792400f819e870f03be340ed0b87e0e9dc66a0e02eb100e0131d90dd76e550dcbec5d0dac57240d943bdc0d69f8b30d587794
  | 7, 2 => 0x27daf619279c0d67278bc27427658a0527085b0226cf67d32616ccf426041914260300c025c95478255ab8c625463403251c5c6425165e1b24dc2bde24bed15324b64aa32490f6362409cb5223d89a072378220f233d998e2303c0fb226f8be6224850102246f0472239875a221de1df22029992215300b12141864720ed85b020bfad6f20be443b208cfc25205b4efb203fc949200418631fc4db351f989a2d1f83d1e61f70d5fc1f4dbdd41f111cbb1eeae19e1e89ccb61e7de7211e6a217b1e5721a61e502afe1e142fe71d9d66c01d6063d91c9097a41c71e4881c4774511c3db6211c1b4f211bf5e1041bc4a2331b8667f21acd78dd1a46bbe71a1bdaef
  | 7, 3 => 0x339b81943384e0b7336560ba33444f00332632b233153461328d461d3283eaf03278888632607e9c325632be3238bb093229cf8a31df1fd531aae3a531a30c973164e7e830fc9c9530ea050630e7574830c2c5b130be633530ba657c308ace0c3084f21b3065364c30166e862f30353c2f0206e32ee83a8a2ea2529b2e51cea52e2d98992d8598e42d85558c2d5eedfb2d457aa52d4018832d3c4e342d36a8552cdd6e902cbf2b5e2cb24ee02c9b14692c6000622c0a6fb12c09cb8b2bf013192b87e9732b46e2812b2ee6b12b0759e62a974a332a7dbc5d29ffda8d29c92c4f299da0842993a3d42970dfbe2962a4fc28e734462892993b28727a44283e1289
  | 7, 4 => 0x40cbc70d407db9dc3ffb2f713fd65ae43f8ec7693f61959f3f0ca2f23f0b15ba3f0028873ee490dc3ed82e5f3ea0d5ee3e8a9b433e4be91d3e365d9a3e0eeced3e0c274e3d6d90453d3b064c3d1524cf3cc63f523ca71c6e3c0ba7ee3bc25cb53bb7bdcc3b9803ac3b41eb9b3b38293d3b3596cf3ad32eb03ac8ab9f3ab1f0823a9d51493a67699539e9ddb239b6d1513969f3d6395d73d2390d6cb538fe7c8638dddf4337ffac0337c70983375008ca371ada343714f1c436e9b4de36d57e933674f5543652973f3636526735d2ac5935a094a8356e6ab735544d14353cf9ff3511e8b534fd8f9434e232f434b1ebf234b07cb834625988343c79b933a2557d
  | 7, 5 => 0x4f6d14b64f27baa24ee0a3f94ec86d5b4ec417a04ea8df604e50438c4e4689044e04f6154d95b4044d8ff10f4d752e8a4d3e1ed84d3320ad4cdeec904ca8ccdc4ca2c4404c73c2354c5c6bea4c39fd774bfa48af4bf6ce9c4bda97b44b7d54014b79f9ff4b4b224f4b39864a4b1ddb444afb74aa4af6c6034ae764b14add0e754ad4bf8d4aa28d594a77870c49fab5e949c8cacf498de1cf4966a7df49489e2a479248a74763d51246b293ca463f03244634331746168c2a45c7f056459003fa4539ae08447316384434ab2043f6006e43eda43a43c3903843c02be1435eeaeb4345535f42e4dc3642d1484942b7951a42aa2aba429614b64207394040ef33fa
  | 7, 6 => 0x5d1647795cb9cc0e5c8581a55c1a795b5c19f3645bf9ce315bce6d9b5bca7e095ba7b3515b3fd6e45b2f385c5ae63bb05a744f4e5a5319465a3f1ea5596ccb5f594ea5405913636a587d303458712b435821f3d657e148c1578f333a57896fd0577b60b05760a783575895045756bf3656d087e556996fef5682f50d5627727b55e5f96d55d15a345595cf5455645e64554ac3b754c5c3a154bedd2254ac18085476faa353da855c53ba1c8253877f18531d9966530a146a52f9014652f5349d529eb812528bda6c526e55635263eb315258715f522f72ed51bceae6515f6346514be8835127d968511dc9e0510786b550163bdf4feffdfe4fbbe0534f9b58fd
  | 7, 7 => 0x6ba88bf96b828e3b6b7f01cc6b5988376b04a4196af45aa56a2a681b69fc764669031bbb68e33480686cbb42681828b067d1b34a679e9220679d2e7c678eeb5e678286006770f194676a836c672a9d2f67274c9366dbb401661484f86602c52a654c0fd9653df48664bc79c5646f49c6642bfda963e0daa3637fdd1c63686534632f3cb5630a18df62fb681962f2ad8e62d1bbfe62ccf2c4629bae85628292d9615a5d3761434150611354e860c2b5c860c1d9315fe2f2035fd6473d5fc444005fa49b895f4173ee5f2c42f95ece81bf5e84028c5e5638f35e21f32a5e1e3d015e0501665ddd122b5da342965d81b6995d6411ef5d4a518f5d448e255d378f39
  | 7, 8 => 0x796f77757938e23978c7fc71789a9bef789757187856e1017814fb147753c4ef771ff85176f5b2c976ec3a3b76abe47e769aab27768628ac767c4a65765476527646d89f75cc7af77567283f74846fdc7447234b743d0d7a741abbac73ec8ea573dba24373c50db873a2ad457318b350731551ac72378e61722e46e571f2eda571e3825271bb6861719afeef718e1014716ac3be71483d0f71258e1071153f2870abd6ca709b34bc708c04e070833a4e705776056f61bd9c6f4ed3d16ec6e9996eb3f09e6e36c65d6e3170506df680d76de78ef06d5c33046d25bd346d1c5fc06cf638bd6cd6c8606cb6ebe16c84b2156c5f0b096c4707fb6beef1b26bb3172d
  | 7, 9 => 0x87ef607b87d9d2238775b44a873f709d86d2dcde8698f625867a8758864f6fe9861c2e0f860a47fc8608a67785416ee384b54a5f848f9194847892e484677fe9845e76be842f35f48418d0d183fff40483bdb7d7836a57f88303c5de82c4879382649a2082483f6781c5efae81a401858114976580ffc97880c9e8bc80b9fb4580a62af7809a2239808fa23c806297bd800a23d07ffcc4f07fefb15a7fcfd85c7fbbfeb07f6a15a97f43c67b7f1aac2e7f16c98d7ea358697e9f91a07e8f65687e4ebd5e7e36f1407deab6337ccf0fb37cc47f257caee35a7ca5710b7c8e66227bf5e21c7b71c0b17b4d9d897b22aca07b2246947b16cca47a33cbf2797c1875
  | 7, 10 => 0x97457b0a9711120196f5d517963681c8960ed42695d7360a9582e9cd953cfee29509619594a40e8993e5cbe993da54a19393c6f59329b4689316a5b692c8db40929de29c9254013c9210642891ef0dee91b217d391a5c6ba91a1805b91a06b6c919a97cf913ddb9f9127c9dc90fe0fbe90fc68cc90e1406c90c20f4b9063591e901e67d3901c17b58fb77d0c8f7116658f4736618f2cd8398f0fd9888ef38f198e441ff08da787ef8d38fc838cd964bb8c41e57f8c27b2438bd8affb8bc33f108bafc4db8ba4d5568b4205528abe55c88a6c67b38a2888ea89b93b5d89a81592898c180c8985c13e89736377896ab4c888de689b88d3e42b8896af0c880948ff
  | 7, 11 => 0xa654f32ba651fbc7a5df2d46a58c3994a5577d20a544fc09a543d05ca5414124a4e4364da4dddfcfa4cde5cda3fbf24ea323c780a30fcab5a2d4b0bba1bba7cca0c97d86a02c928a9ff356169fd19a899fd130d69fd0e7a39f78bc5b9f6208409f5f43ea9f3403d49ef1634f9eefbd1d9ee8402f9ee33ce79ed2da6d9e40d3f99d693aad9d6834e89d577f529d46d0fb9d3b690a9d1eedb49d1992669d16f8909c30737d9c1426b59ba3edcc9b92527f9b75d31c9b0e5f319b0709fd9a847f429a71029c9a552cae9a2a8d2f99d39a8b998be164998905879969f8b998c5d5839831800497d4481497c2547497bb0c7997b27a7e979656a29791c134975b89c1
  | 7, 12 => 0xb2df2d80b2c32d25b2b73e45b2451aecb20a6775b1f69d32b1ea7882b12eba5eb112c5bab0eb5c7fb0e010e0b0b93c27b050b63ab01a02feafc067caafbc9eafafa095e0af9c5338af52cb6aaef18a41aeac7f4fae98a93cae96334eae5f719fadf88a58adcaebecadb2e3d5ada14042ad4b575dace5c93aac9d4b7eac8c4250ac65e7a8ac5bd2c7ac523555ac2d1129abfe9dd5abe451f8abe09f9faba21d90ab739c09ab4a57d0ab1f00feaafa63baaa24efd1aa1d5a1ca9de97f6a9cf8fa6a9be5ca7a964a337a8cdcb30a8c8c70fa84df81ca84c7657a82dbc4aa7f7c580a7d8b92da7d3d57ba7beda6da6c3aad8a6b6a45ca6988a60a6971700a6563c48
  | 7, 13 => 0xbd339cbebcb9d0f1bcb499b3bc9c0c5fbc4b637fbc1796e1bbfe3380bbefa7a6bb45ae94bb34bab4bb3418a8bb3314deba700658ba4cdd92ba45ad4fba28122bba1b9cc9ba0d184db9b84eddb9042b79b9012b50b8f8d12bb8f1c043b8bbdcffb8adcae5b89f86c5b89a4bd5b88be143b85cbcd7b846c6edb8326cf4b819a5a7b80069d2b7b5fe2fb7abe818b78e6097b78a7264b777c4cfb754e947b745e89db72f2cf1b7223e37b7071ed1b700eaffb6c626e1b684474bb665f7e0b6348951b60cddb8b5e76f9bb5a4d64fb58526fbb55bb435b530286ab51290e2b48a66c7b42bb93eb3839ff3b35d4953b34acaf8b30c7f63b30675b2b2e6f780b2e488ce
  | 7, 14 => 0xcc63f5ddcc2a1858cbc5e90bcb56767fcb214f4fcb03894ccabd3711cabc25a9ca9d48a3ca82e4d1ca3efc4eca3a5173c96865f5c95e9bf6c952a32ec91f39abc8f82e7bc861f688c831047bc81f2730c785e859c7778c84c737093cc6ac3bd8c681d85ec67ed741c57678aac56630fac51195efc506b13dc498f55ec465a25dc43be9b6c403ad38c3d27677c33e592bc320bfdbc3013315c2ad4645c28f7a3bc2032c1ec1ef4465c1dcdf04c1c6a856c1bea4aac19d0f9bc18604b2c1609695c11c134cc10ff2eac0e45179c0b3447cc04b1454c03691f8bff9f808bfdf6843bf7ad17dbe958af2be3080c9bdf972cbbde778f5bd816734bd67066dbd343ab3
  | 7, 15 => 0xdac79d07daa0fb9dda9b2f8cd9ec8cf9d9a827dbd969bdaed90dbaecd8c55910d8726130d860e58bd85c32a3d8034276d7c0e84fd79fc674d74b9fccd723b091d682427ad66f72fcd654ba97d61f72c4d57f5945d496b3a4d4872c3ad42cda16d411b917d40d082cd4035e0ad3e17c61d3d6489fd3984e2ad393ee78d34f0269d2f411f7d2b771aad2b1965ad234f3ead227c0c0d1b7c9a9d1b7081dd1a91410d168923cd14c61b5d126340dd11194d4d108534dd0922614d069b9cdd008803ed001ffc4cfe00e55cf47edd7ceb2c227ce9ae0cdce85770ace849c83ce4da72fcdf784aecd955fcccd89e1dacd7b9949cd3d5fe9cc731cd4cc669e25cc6437cc
  | 7, 16 => 0xe7911db5e6e25abfe6904ae3e65dfd23e618b202e5d83bd8e5d3c32de5d309aae5ca3d2be5c79adee59a7714e56d3d5be5661d35e53cb0e6e4d7559fe42b15fce403b329e3e75bade3ba8fd6e38d8ceae2e238b9e2d72b5fe2a2270fe2534f7fe24d3f82e2409462e20e9720e1db0a1ce18ef674e157204de0f8803fe0c3e70de0b26669e08e32fbe05786c3e0511735e00806dadfd6b952dfc005fcdf6f9a27df5a293cdf4694d9df2f56a6dedfcd84dedefa8adec90c15de97e035de8d753ade0c226bdd6ea5dadcd3eb1edcc11cffdc9f5b07dc8abbcedc71d6f2dc185a64dc16dd87dbc6a5abdb8b9fa6db640746db321b75db126aabdafe5c63dae8fa02
  | 7, 17 => 0xf7cea0c2f7b43823f7aedcd5f766e720f7361cbcf7215584f707a615f6be1b59f66e5f27f6598d22f62094b1f6016e92f5cfbdb3f5cda1f4f5c285e8f4e6690cf4e2068bf4cd8230f4ab13bdf4959a9af40e2feef3ff4328f3e928d1f3e65ab9f3634fc7f306711df27a756bf264f621f25056e8f2426102f2411646f239e115f116c312f0f52b22f0e53804f05a6807f042d506efc75da9efc2e8cbef875debee9f484bee5c41c7ee587d50ee573222ee4424d3ed10be9eed0ec2bcecfba301eca9b022ec953893ec93cc24ec1a55b1ebd00131ebba8284eb935a2deb9028f0eb5b6847e9d2a346e95de944e8d5c756e875cb50e85a06bfe85339ade83190e8
  | 7, 18 => 0xffdf9f6aff5e4a71ff3d0c90ff3a2508fe9888c1fe880d49fe172c6afde20363fdc961f4fd11cba7fce43c25fca4eae2fc23983dfb531aaefb48ea22fb3c0fc5fb31832ffb2c27e1fb0e9d19fac55874fa4d8e88fa4b8925fa0e9511f9ecf24cf9ceb346f9c94e43f9a9375ef905cab7f8e60afef88a64e1f873e710f85763bff7fd7f57f7e68bdcf7dbd554
  | 8, 0 => 0x127e084312621fea121250461203cd3d12034bf411aa665d1134d98b1133706110fb98ac100673930f3fa5900f3ad1d20f0eb80d0ea43b7c0e6e27760e2d22880e0815b50df8ccb50dc3730b0d82bce40c773f860c5d09e50c0d30c80bfe0a830b15f2c70b0609310ab35a530a7b81a90a6e173a0a4627ff0a2c15650a165c0409de22d109362f25091c8009090539cd089092cb07db97c8074f5184072f7f9a072b442106f85203069910f8068a022605dedabf05576b5804da411704d9263804c06354048b09aa04782a16030285c302b2e7c00207384501dbcf080163536b012c952501203cb5011ae94c00e490f200e34df100ddf2a30067243900274461
  | 8, 1 => 0x299e18fb298a64c9294fefd22946da27292cd5a028f77bf628e371b927dc96a02770017726e82b0126e769e82629e4ba254a64ef25050bbd247c3e7f2406283b23d4433c23c8f7f1237cdf7523771c9922e9472922e5603922cbe4a5223364cd216a7a5e209f6777207f55312073dbac20413c611f6c42e51f598dcd1f233dd11f1de2f31e4a28f41dedaf2f1d29cf891cf51ab41cb620801c726da01c4f9d401c4f95081c21cf931b5837d81aea0a4d1ab0bdc01a80a4a919cec221198c7073194af0fa19056fde18d249fc18841622179e92531795e8971783eafc168f19c1165c071914d87607143b447a13e066d313d5d6711398ef5013741cbf13172ba7
  | 8, 2 => 0x3e95daab3d6725923d4653de3d421e443d0801793cecc7523ceb48163c82caf53c72e43a3c1a0eb13bef7fd43b6409d33a93fdb63a3de66b394fb8b4392c4c5d38bf936637839df3375cae6736749073367039433665029135d77e8e357b370535758c3a351f4ba5351f28e73517af4534f241283415ef49340a2dc333fa8a6f3380ffa732d3b4783271372f326090e2322fe9df31cd2cc231aa84b7316461b03157935130f8a76830290db42efb36e42ee480802ecb0af82e5e87332e5ad0f42e33970b2d9c2f0a2d4e2c012d3e919c2d3767d92c6d94d32c54b4db2bacdc4f2b7606152b6edaf12af013f42adb030f2a709c152a134ad92a03bd0c29c14690
  | 8, 3 => 0x54acda40547a381d53ad0ab1536d36bc52d9dbb352c7434052bb119b5288adbf528778155259d3f651e8ca485193eedc5169f3c24f47666b4f3dc68f4f23b3f54d654bd94d60ad1d4d1f0d0a4c976bcf4c3413564beff0934b9d19a84b8bd0864b1a6c94498803884982a83a48f2133348c49ed04881287348729a8748262bfc47e83f4847aa8650479eb2bf4747e7a847311ff74729fcca4719203d460f732745c4a49d455186bb451cc42c451304ac44bce07c44542e9c4424224d43cc671743007ac44273a13c4210a9cf41bedf38416b83fa41579f7d40fbaa5140c24e17404f1c0b4005044c4004bb263ff68f7c3f96d4a93f6bf1183f3c68383ef80327
  | 8, 4 => 0x69f7689d69f4777369a020e96990f250696c7d4d68cac957689a8b93687be4eb686b79bd67c3833567226952670c27f9668492776673a3f3661c891c65c297b66589e6d0657e3cb1650d0185648b31c7641f140363e0daa3637cf86f62e4a82461f6fab761ef8f4561cbcfb861c4ca0961ba2ea661aab76f619d587e61705634615cecf9611f4c9560de9ed75ffebdc45f42f66a5f2c42f95f0070025ec4e5225e76f40d5e46c38d5dfdfb1f5df356535d9313835d2251fb5c09abb45bb510a95b9300ff5b642e405ad63cb15ab1743c5aa362225a9e160e5a3189ca58d9d41757f54dac57b36da45709eed656f6dacc56d70d6f5628883b54faa4b654c439e7
  | 8, 5 => 0x7d8efbe07d6c23487cd1c3137c6b15987c493b477c29ac4f7be224367b34b1e67b0410d47a915ed17a73dcc57a72d5957a4a86af79eac4a4789c2ad6775fe21d7703944876f5200b76ce8273769239d87646b1b37610422375f5044775a3384475835276757c98e9757993917524f88674a1af3c74a06e047433b9e774202eff73f2d57473e2a59b73c806ee739aba4d737eae2a731551ac722f1a6071e3484c712eded3709007b3701382ee6ffb47d66ff842d26fe334a96fdeeb236efb5b9c6ecdba586e6463096def1a866ddf9bf86d097f346ce1db266c7230226c3fb0cc6c21c35c6be59fe46bdfc9916b6945db6aad1ab56a971b296a37b7066a376932
  | 8, 6 => 0x8f50254b8e8a72468e53f6198e51afca8d6196138d1ef3018cf9d90f8cac0e998ca08ee28c711cae8c39ef2c8bf8ef468bd5dd3d8af104c38abc432d8ab1aaa88a80765f8a2c30a98a1e349e891d8b73890870db88f3d1a288d9bf0888d988be887d9a7e87d44ae6878f7c00878bfb77873abcfc869920c38679d8ee863e8dca85f394f385a5fba685618e7785096e7584cb225e848e733984515c62843c7a358429fe2383a7510f83a2a3aa8338b34d8326c83f82bdd06b82912c538245fc6c81825f1681609163814eb243813494a080f8674380bf2f2980761e00800163fe7fd0a08c7f4e6f717f3218677f19460a7e66cd0b7e64327c7e439ce07e190295
  | 8, 7 => 0xa7325707a6ccf1cda6c36e48a693bdeea641cd3da637c91aa6132c8fa595d4a4a570bcdca4c972f6a46d1040a44f8f04a437b696a4219285a2bcd0bba2856c09a1f93924a1798e48a08a9f8f9f7083209f697f699f665d639ee876949ed6f20d9ea809f79e80c2f39e7fde839ddc40279d99e6009d74f3089d5b548d9d4346a79d1eedb49cc2dcc39c702a6a9c2db8489af4a61499f3538199e605dd98a02c33988a940b9856c76d9838f144971576b396c7ac3d96bfd52d95f6170295dafd7595a5e4029575775e94228548936e5d7d92c712f792b76c1d9292db56924c0e44916cbbed90bff9e99073265d906cc8fd9052b663904481bd8fd5b8278f7b7f1a
  | 8, 8 => 0xbc493651bc2f8825bc25a7b5bbfe3380bbe65413bba1d803bb004d94baf6b536bac7e909ba6412eaba193071b94a71c2b917cd8fb91526ddb8fca74cb8d96746b8a6039ab873dd03b7687b7fb6e1f9a3b6ad522db5f3d32ab5c96880b521d7e2b428e0a8b3a73663b36f1e86b359fd8cb2c3d893b270e6dfb1835a13b02a5e0aafe6373aafb0dd90af1e1cf4af18598aaed3962eae97cbcaadeac070adb40031ada8e087ad0ecbffac905a35ac857047ac36fad4ac03c689aba72f48ab8343f3aaab0016aa8f5ebaaa0ea173a9dcb0daa9167427a8f285a3a8b166afa8a06769a8836763a87d0737a86d7689a854886da7b45779a7a52599a787170ba7451c10
  | 8, 9 => 0xce88a557cdfdc547cd8669b3cd75390eccf611f9ccb1442eccaea0ebcbeb459bcb9ed109cb56f0a8cb53f772cb4a5d35cb0bf4d2caea6e3dcaada87dca5fb61aca247a61c9a9074bc8f9ad78c8df9adec88e04d1c8056c20c7ca2bc0c7b2b977c77f12c8c74fc98cc749d4ecc6961c3bc665ab70c5d12534c5bd75a7c5abd77cc5abd254c57e8c6bc57678aac51ebd74c4724e40c42f1e97c404d970c401c7bcc3c94e1ec3b2d527c33e8f23c30c1d85c2938dd3c28895cfc25b793ec1c961a3c1c7c6d9c1a17268c1666d39bffa6377bf932072bf6fd654bf344d4bbeaa9bedbe46a967be447e4cbe3cff8dbd29a123bcfc50b1bcb2b5c1bca76cc7bc61b383
  | 8, 10 => 0xe7f270b6e7b46f4be7ab016fe7919837e6c9add1e6b6c017e646e807e5b9d19ce5b3348ae59bb07ae591dc4ae567925ae4f1973be4c3df4fe48b24f7e2b31bb3e2699555e1b418c1e17f6a1ee11b01c6e079795be052c65fe02ff8c6dffc3c88dfdc66f4df80c0bcdf7e4a35df632782df3041e7dd4e61d9dd2676c2dcae7700dbed03a1db9620ccdb22e5a3db194a79da67937eda40aaa2da3e4308da3bba91d980a4dad8bf007fd8a058a1d85ec19bd76b586dd744e4e4d7202886d6324223d5785759d56e1b5dd553ab03d513ef94d422d79ed4029aa7d3261dd9d2ffd68cd220727dd18f0176d170931fd134612bd0c5d5bfd0a04b2ccf2bfc21cee4c0d7
  | 8, 11 => 0xff86af3aff42f187ff1600c5fe4a5a22fe2600bafe120a71fdae81a5fd7c02acfcfd74c7fc481500fbfa4a8afbd7cab9fbb7c077fb7f6cb6fa8ae9a3fa46cffdfa3b72c5f98187cef8213c27f7e6f7f4f7e43a7df6ba45b7f6b1a46cf65a6128f5cfbdb3f589f083f4eb2b32f4ea3e47f4d53b27f4a87c20f42ebc7ef3af6996f2cdd8a2f29d48ebf16dda4df1551f9cf110d2ecf0fa02bdf0cb414af02010b5efced22eefa70086efa22a00ef7f5168ef56e089ef463ff4ef20aaeeedaebc5ded4cb68cec49cb77ec02065ceb9a0147eb693e5beb387d72e9ece1f0e9c11186e9b49d18e98d012ee955a311e92f5526e90c618ae8b74285e8083267
  | 9, 0 => 0xfbb07c3ff98822def4ea3e47e2409462dec9a6b6ddcd7784dac79d07d292fa8ecd087d4bcbc2a3a1c56e85b2c2f82f95be137c31b398956eb2f317faaa179779a31aba40a11191f49222e77085e9baae7b9511f56aa6156163e0daa35c4f4d0e5c19f364586cdc5d4328eb013f2081f13dd5d1c1343d60ba2efa4227227957f71acd78dd15d5932113753dcd12859ef0
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x8a9302a98171081048c0e3ac2102606c53248430382b088098185984404c08000000820ec526055302caa2a421810008404880b884081c60600620c12046ca2a8a18187984204c0c2cc2102607d56108130300000000018000000001c000a908404002100e2026ca2a8a18137584204c0f88c0a2a605c4604c9303e210205181f1181058c0c000000000ac561101302e230284981c1584204c0c00000000020000000000
  | 1 => 0x6eb0880981c1498154c080000000005c44040e3034e0aa0918100016210808aac2202607c4464153020a9302a98127055038c0a32c21026060025484202002024210141584404c080000000011c4404123026cb084098185595210c0bb0808aa6041661101303ec20262981f1101038c08aac2102607c8605153020b1302a98172119054c08000002420c0000000004003080b10132584204c0e024c0aa6059561081303
  | 2 => 0x420810001601880c000b0144040021484203000000708100059250808008c902406006050820300192031018010125480c00c2202406006050820200328809018000a04880c0082814404004250820200000808820000041040c000a81c404001545420300302821018018430480c000301c4040000000006e220209181c2584204c0f0ac2202606002601520262b0840981e1584404c0baac22026049561081303
  | 3 => 0xb08100000304410004080c40600605092030001c09101000c5154808000b182406000581220200192629018011905480800c082c40600404c5203000342a90100101058808000b01c40600064062030018203101800060488080000000014002605520200328609018008104880c002c02a404006201620300000828820010104880c000301c406000690120200212841018001621080c00000000120041504203
  | 4 => 0x2028290180181454808008a814404002140e2020003203101000c935480c00608144060061081203002324a10100019150808000501c4060060484203000b28a101000d921080c00ca102406000690120300000050820018425480c000b0244060005905202002020b1018008103880c0000014204000640a202000140910100000038410000d18a4060005412202002028490180101454808000d1024060045514202
  | 5 => 0xaa0710180015150808004092a406000000a10300000090810000e04880c004a81c4040006815202002022a9010000e150808006c9284060045455202000000b082000d945080800c212a404001540620300302649018010102880c000302440600324122030012a031010001a30480c008aa28406006050d203001b24a1010011925080c000a90a4040061416203000b28a10180000154410006492a4060000054103
  | 6 => 0x2024290180006028808004082c406000651420200102849018001640480c004282440400054d52020018a0510180099450808006ca2840600605042020000009082000d920480c000000c206004040a202001b24210100000050410004098a40600611012020030a8090100055028808000b22a40400354062020002a031010009502880c00c298240600424c9203001822a901800c5210808000a92a4040030412203
  | 7 => 0x1020510180000018408000b18a4060026055203003280510100095250808000b202404004248420200202071010010502880c00c4982406002651420300182421018005504880c008098a404000540a2020002c2a9010008403880c0040a0a406002541220200202031010000041040800001282060045484202000242a10100000450408000501c40400058952030002c051018010531480c0064908404004240a203
  | 8 => 0x20264901800851548080082824404004540e2020031080901001150188080000192204000580e202000324a10100101048808000b18a40400058062020002c409018008404880c002c0244060006494203001320a90100015058808000b20a4060041504202000328a10180000250408000aa0a404000001610300000040820005925080c008281c40400154542020002c84901800c5028808006a8244040041406202
  | 9 => 0xb20a9010009504880c008281c40600204c92030012a4a1018010501880c006082c40600404552030032a80901000c142480c008481c40600650122020032a409018010901880c008a82440400068c92030002a2a9010019105880c006280c406001540e202001824a9018005804880800c282c404002540e203003080b1018001621480c004a80c406004040e20300000090818000042040c008080c4060005515202
  | 10 => 0x312809018018d05880c002a81440600404d52020018a09101000c121480c004a81440400204552030010a071018018540480c00628aa4060041412203002024a90100101150808000b192406000010910200202421018018905880c008482440600404852020020a2a9010001531480800628244060015406202001b20a90100195210808002a824404003240a2030018a031010000602880c00429084040030505203
  | 11 => 0x828810000015440c000012a20600000c1103000008a08180000404408000022a204000009510200000648818000021440c000010a2040000015102000004208180000154408000018a2060000081103000006a8810000040440c00c622a40400405052020002c6a9010008504880c004c02440600058552030002c4a901000c521080c000b0a84040000115103001aa05101000c921080c000b10a4040041484202
  | 12 => 0x5410200000868810000035440c000018a204000010810200000848818000041440c000001c206000010d103
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x40000
  | 6, 0 => 0x2c220a080001e0e06818000c0002c1409000200207008040c05018000803000080000
  | 6, 1 => 0x8000c1d0e06c1c0101868120e0c81402180b8002816030202a01008502601090040601
  | 6, 2 => 0xa0200c0e1300c00000b0942a240888c26220a00000220c8040001108803e010c824221e
  | 6, 3 => 0x8041c00008002a2c0c818282b088a852010c8383c0a078a0020e14050000e000001027
  | 6, 4 => 0x14048701e000dc6c3504000681e030006606000c8020e188001c3017800162e000005a11
  | 6, 5 => 0x5904803f0a00428061f054023d1e0ec1c000383800001d00412090a8207201030380a01
  | 6, 6 => 0x901e1404c22230091c8c450307800440010c8424140f43c11
  | 7, 0 => 0x2b96400012c154020e2b95862552a004a6522883ca04f070389c0518934984b028049449
  | 7, 1 => 0x1e9c0460f379b8da6c009acd4693419c0a6632838c86326864c46107180be5e2e970b65a
  | 7, 2 => 0x401fcfc313e838f87b3d004000e3c0c41c7900148f0013b814ec753a1cc1c00071c80071
  | 7, 3 => 0x318001c90349751e0047235188b450151231440c50e6e430510a8400a0c1c823e0f50200
  | 7, 4 => 0x4fa793a9c2f8c5368418a681c884ca381e314c01402974b2546294001ec0a933703d2491
  | 7, 5 => 0x5519d363d028f41ea90a2a11aa74c298fa84301ec62a55228d10013a9f9440050a60f6a0
  | 7, 6 => 0x5cae16e245b0001e6c002d41e5e002d11ab3592c560af4515558ae18800020556ab1563d
  | 7, 7 => 0x3ab10dac32c21800981883ce25f1eb09828824b017ea25f1ec7a985eaf01ebb251f9743d
  | 7, 8 => 0x26805986d4401596ca328913098079a87a0018b2488c836850320e008398ec63c8398a01
  | 7, 9 => 0xc890c2696d201b2d86bb3048d635260dad56a34da4d16815000b802b3ca46f673341ea2
  | 7, 10 => 0x44805c898070c5c66a7109130e17037c48de6e911b86b2a8381e0e00a041c524c1b5b67c
  | 7, 11 => 0x78804c8f0779b8e074123b9da3318a01d8eb4f005d4e97439dcc0007394d20102800005a
  | 7, 12 => 0x699ec9e0500bf400a918bf0620f7801402fb7d3e5f0f707005ecf53e3d0028d373cc62f2
  | 7, 13 => 0x722208011ec0c62a3278040b024f0060200420011aae6f2115b0033a616e0f00bfd54fe
  | 7, 14 => 0x851d44805650f41c77780381c3184801623d601fa110736aa002692eb954c0e832ea0a01
  | 7, 15 => 0x88c40480e47815748787c38624c07000004a8683cbe000003c1d0c5aac936ad000f41d0b
  | 7, 16 => 0x120c4006d328047b168ab39c60e00839260f1d36802318a2bc1e00008f5aac089c495e58
  | 7, 17 => 0x18c6c1ccc77b58029b8700400d1443e9a05c02802340102a8a3205189be308f5dc5cd831
  | 7, 18 => 0x70399e7e1201400f48f805ae9b07c86406d8f801b91e029fd2c878ea041c018e334027c
  | 7, 19 => 0x47a600294028387a5b1896930ff7e2180a0e9248c1e0e58941a80159805b4314c488fcb8
  | 7, 20 => 0x36ab598d39449d54310081553267c83c1e0e2c9d47afe1e806083d9283d304400838c831
  | 7, 21 => 0x4bc1c0e972e800017e83cdb2d9613d240e189e216313ab4256eb3f83944ae36caa5231
  | 7, 22 => 0x1e804002407225bc93001541c5318cca269800ace21310012c0200601a6605d123e95af7
  | 7, 23 => 0x4c3c0e0149c4ddaa75070c562719b199ca319a80003347b83800247e38c0a971ecccc25e
  | 7, 24 => 0x18b4e7a01321b0004f3eb96790c004ec000e00c101e011203c02c75183c02da0729e7539
  | 7, 25 => 0x8a38c934548014028a578141f44440028601a10140341a04fe260e9f0c49a9890c210d3c
  | 7, 26 => 0x2a66900e02a1d1c0e8ba60020d009b28ec78b0c41c704a815286da3031f83d18c91225d
  | 7, 27 => 0xb50dabb4dc3a464d008c403165c5319e3d07806963d865281c0e338f6303d7a5241c01
  | 7, 28 => 0x8015e88221b11b50a78040a01492590e0107c625f4e008f4fc6da6a6236544c182583d
  | 7, 29 => 0x8255402eb38d501c55858f4ea5307000000e4c1409753000c6a4870a544fe5ea8d060c01
  | 7, 30 => 0x1ec400216ac1980157373e8cef7002601c4c7f9a81c00ab20002311e838ec793c000ea84
  | 7, 31 => 0x1ea101cb3b023c493b3f57d980171cecf07baf186ba0fae038e15b0294ab43100d662631
  | 7, 32 => 0x480c4d9627822862bc07000483184038cd23440053c6b43394f14518a7ac23d000f40063
  | 7, 33 => 0x8f5649900c8566884c44c023d36b411cfe4aa5d29640000144141e83d260148a62c63d
  | 7, 34 => 0x7a0f62f6a690062c05074101c31000c4be3127c52d3680003a48a71ea36cf66b28c60c00
  | 7, 35 => 0x68394936db62a0016b530141c9b07c3802000080002a32f0168201070395eb38c000b801
  | 7, 36 => 0x4c3f8d4b5078393031071e52c3d43bc18e750003925076621ce2d6000c69214188163601
  | 7, 37 => 0x1fc7adc
  | 8, 0 => 0xb98c6dc31078007abc3fdc8b6890017edc0f7f3fae370b7c8cb64f750c6463d1ebfadc01
  | 8, 1 => 0xbc1f9cc00bba26100f0748c1e3d2dc20020e005d2e8fe3fdd81f2333891765b3f96eeb74
  | 8, 2 => 0x18db800018417ee07fba5b8003dbd0c4486d072f0b66d0283c9e86125c0637a125e610fe
  | 8, 3 => 0x120f462245daeec8313f97cce895ddf6f8febb8381efe44dea3308bcaf1417bbaaed120e
  | 8, 4 => 0x59e02dc86368f6e0bc070901d50bfc2112d13f5f86374b809167718c891a36f5d892145b
  | 8, 5 => 0x5b81e893383efe0e18838fe057f2eda60100aec7a3dbe42178891e93cfebb18e04ff6f
  | 8, 6 => 0x75be460584421a372c2802e24f1e9f8ff74076130624c1091a2012d9b4623175004483d
  | 8, 7 => 0x7226fa245e48ee8d1be8c7036e002f0b775120c57824bc5ca10feb80f5fd7002a1976b3
  | 8, 8 => 0x96f0031274217787bf2cc1d7a1e83da377bd3f8620e33df30c0ebd16dcc00b70c64574
  | 8, 9 => 0x18804497b44892fe3d0046462897f0f50d6e0083a1005be0f5a308189fb1181b75d86364
  | 8, 10 => 0xa85f11f81122ec7a7e1209304315d8147b0a5daf176d1bd038485bc2090be8fb899ee770
  | 8, 11 => 0xbe5d0ff700761167817f4204889bbd42100ebfc8c1c0f91a1af9781e801a37751039fd87
  | 8, 12 => 0xbd5c81c00c43a87b74845c244fe9183d780e74dbcfc0ec096e463d5d8c4fe3db9dc2fc0e
  | 8, 13 => 0x125c2f8241edf9780e18dd2fb8259aef0ad1125c001851216eeb863faf2f20f47e1b06d1
  | 8, 14 => 0x44dc8480f00df646bb68c22f64e00af01d7007a2400e9be2f2e12344b994581bb1fda631
  | 8, 15 => 0x3f89310a2c40f40a5f123faf431bd346f22468c66f4bb07800ce000781402a0840c51f71
  | 8, 16 => 0x44a26463d9193c0201a85cdfd08be225a60e91892f981125de1582b74200a7fc0aec0031
  | 8, 17 => 0x18c8945237f2f0488f07006e4a0c3838020f120c4637400bf80b83448c40a0ebd0c462e9
  | 8, 18 => 0x3fe0cff74c2a880a5b005e9a2241203c487f6996f0c00078141c3d7f3a912011897c6286
  | 8, 19 => 0x188c6f07f1edb80171c0092f8017323cfe05120c7037691814000fba0c4483d918009d7e
  | 8, 20 => 0xba039782418de9fc015e090020f68e08016e0748ee171511fe142418dd84805bd8011323
  | 8, 21 => 0x505e646d1188c5fc8900dcc9f723fdf002bbc083aee0fc42ec1d0818df048d39103f02d1
  | 8, 22 => 0xbe61c1f78c08f70a245d802f96eba34e100fc1e05765b6883ef57f7f0381d75bd225d36e
  | 8, 23 => 0x5d178002703c48bcc2591a20191890fe0fc0592e0245d8141c891203c0a6d2d8f512bc
  | 9, 0 => 0x1203c7a3d078f41e241e83c7a0f1e8f47a0f1e8f47a3d1e8f41e0f1e83c1e24078f47a24
  | 9, 1 => 0x783c480f
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 1 => checkCutEntry dom_112 roots_112 4 s ws hint
  | 2 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 3 => checkCutEntry dom_125 roots_125 9 s ws hint
  | 4 => checkCutEntry dom_111 roots_111 8 s ws hint
  | 5 => checkCutEntry dom_79 roots_79 6 s ws hint
  | 6 => checkCutEntry dom_124 roots_124 7 s ws hint
  | 7 => checkCutEntry dom_117 roots_117 6 s ws hint
  | 8 => checkCutEntry dom_95 roots_95 7 s ws hint
  | 9 => checkCutEntry dom_109 roots_109 7 s ws hint
  | 10 => checkCutEntry dom_110 roots_110 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_112 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_79 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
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
private theorem z6_80 : ∀ i, 80 ≤ i → i < 90 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 80 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 90 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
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
private theorem z7_448 : ∀ i, 448 ≤ i → i < 464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_464 : ∀ i, 464 ≤ i → i < 480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_480 : ∀ i, 480 ≤ i → i < 496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_496 : ∀ i, 496 ≤ i → i < 512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_512 : ∀ i, 512 ≤ i → i < 528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_528 : ∀ i, 528 ≤ i → i < 544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_544 : ∀ i, 544 ≤ i → i < 560 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_560 : ∀ i, 560 ≤ i → i < 576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_576 : ∀ i, 576 ≤ i → i < 592 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_592 : ∀ i, 592 ≤ i → i < 604 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 592 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 604 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 (range_split z7_192 z7_208))) (range_split (range_split z7_224 z7_240) (range_split z7_256 (range_split z7_272 z7_288))))) (range_split (range_split (range_split (range_split z7_304 z7_320) (range_split z7_336 z7_352)) (range_split (range_split z7_368 z7_384) (range_split z7_400 (range_split z7_416 z7_432)))) (range_split (range_split (range_split z7_448 z7_464) (range_split z7_480 (range_split z7_496 z7_512))) (range_split (range_split z7_528 z7_544) (range_split z7_560 (range_split z7_576 z7_592))))))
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
private theorem z8_48 : ∀ i, 48 ≤ i → i < 64 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_64 : ∀ i, 64 ≤ i → i < 80 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_80 : ∀ i, 80 ≤ i → i < 96 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_96 : ∀ i, 96 ≤ i → i < 112 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_112 : ∀ i, 112 ≤ i → i < 128 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_128 : ∀ i, 128 ≤ i → i < 144 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_144 : ∀ i, 144 ≤ i → i < 160 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_160 : ∀ i, 160 ≤ i → i < 176 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_176 : ∀ i, 176 ≤ i → i < 192 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_192 : ∀ i, 192 ≤ i → i < 208 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_208 : ∀ i, 208 ≤ i → i < 224 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_224 : ∀ i, 224 ≤ i → i < 240 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_240 : ∀ i, 240 ≤ i → i < 256 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_256 : ∀ i, 256 ≤ i → i < 272 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_272 : ∀ i, 272 ≤ i → i < 288 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_288 : ∀ i, 288 ≤ i → i < 304 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_304 : ∀ i, 304 ≤ i → i < 320 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_320 : ∀ i, 320 ≤ i → i < 336 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_336 : ∀ i, 336 ≤ i → i < 352 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_352 : ∀ i, 352 ≤ i → i < 354 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 2 352 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 354 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160)))) (range_split (range_split (range_split z8_176 (range_split z8_192 z8_208)) (range_split z8_224 (range_split z8_240 z8_256))) (range_split (range_split z8_272 (range_split z8_288 z8_304)) (range_split z8_320 (range_split z8_336 z8_352)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 30 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 14 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 30 → Z 9 i = true := (range_split z9_0 z9_16)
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
  scr dom_127 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 6 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_127 goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_127 roots_127 goal_127 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_127 goal_127 := by
    have h0 : isConstB dom_127 goal_127 = false := by decide +kernel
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

end S_127

theorem low_127 : Lower dom_127 roots_127 goal_127 11 := S_127.noCircuit

def target (x : Fin 7 → Bool) : Bool := (340282366920938461710933902840396038144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [5, 13]⟩, ⟨.or, [10, 14]⟩, ⟨.and, [1, 12]⟩, ⟨.or, [15, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_101481__k11_aux

theorem PEqualNP.Outside.V_meta_101481__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938461710933902840396038144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938461710933902840396038144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_101481__k11_aux.upper, PEqualNP.Outside.V_meta_101481__k11_aux.lower⟩
