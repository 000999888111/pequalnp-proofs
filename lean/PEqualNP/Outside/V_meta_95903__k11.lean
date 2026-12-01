import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_95903__k11_aux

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

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x377577707777777037757770777777703775777077777770377577707777777
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0x757777707577777077777770777777707577777075777770777777707777777
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xf5f5f5f0f5fffff0fff5fff0fffffff0f5f5f5f0f5fffff0fff5fff0fffffff
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x357575707577777037757770777777703575757075777770377577707777777
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_63
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (7, 6), (11, 9), (11, 10), (28, 12), (15, 13), (29, 13), (45, 13), (15, 14), (30, 14), (19, 17), (19, 18), (28, 20), (23, 21), (29, 21), (23, 22), (30, 22), (28, 24), (27, 25), (29, 25), (27, 26), (30, 26), (58, 26), (35, 33), (35, 34), (39, 37), (45, 37), (39, 38), (43, 41), (45, 41), (43, 42), (58, 42), (45, 44), (60, 44), (47, 46), (62, 46), (51, 49), (51, 50), (58, 50), (60, 52), (55, 53), (61, 53), (55, 54), (62, 54), (58, 56), (60, 56), (59, 57), (61, 57)]
def r1sG : List Nat := [3, 3, 7, 7, 11, 11, 28, 15, 29, 45, 15, 30, 19, 19, 28, 23, 29, 23, 30, 28, 27, 29, 27, 30, 58, 35, 35, 39, 45, 39, 43, 45, 43, 58, 45, 60, 47, 62, 51, 51, 58, 60, 55, 61, 55, 62, 58, 60, 59, 61]
def r2sG : List Nat := [1, 2, 5, 6, 9, 10, 12, 13, 13, 13, 14, 14, 17, 18, 20, 21, 21, 22, 22, 24, 25, 25, 26, 26, 26, 33, 34, 37, 37, 38, 41, 41, 42, 42, 44, 44, 46, 46, 49, 50, 50, 52, 53, 53, 54, 54, 56, 56, 57, 57]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [51879698563329]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 2
  | 6 => 7
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xea4b3d73a72c9b13
  | 6, 0 => 0xf61649e1ee12c54db03b1c5f6e42438269904ec95dbd09883e51fe3b
  | 7, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5555555555555555ffffffff00000000ff000000ff000000ffff0000ffff0000ff00ff0000000000f000f000f000f000ccccccccccccccccaaaaaaaaaaaaaaaa
  | 0, 1 => 0xff00ff00ff00ff00000000ffffffff0000ffff0000ffffff00ff00ff00ff00f0f0f0f0f0f0f0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x652105432105
  | 6, 0, 0 => 0x64810c649810b669810a64938106649810664921066498176
  | 7, 0, 0 => 0x6498106
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x38ca806312103ffffff000200faca807f52503ffea01fff940facff44000802aa3c90ad4fc05d7cdbf5af2ff1cd5fe73b7bf
  | 0, 1 => 0x14c02e02b00f0000003fff7fc0015fe0006bffacff47f53fc2be3cb8afcfcc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3cefc9739b1abfffffe000000f000007e00003ffc001fff000f00ff00000000003c00000fc00c6cc9718b0ab0c40da319395
  | 0, 1 => 0x3fc03e07f00f0000007fffffc003ffe000ffff00ff07e03fc03e3c3807cfcc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 13 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 13 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 13 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 13 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 7 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 0 = true)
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 8 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 8 := S_63.noCircuit

namespace S_95
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (7, 6), (11, 9), (11, 10), (28, 12), (15, 13), (29, 13), (15, 14), (30, 14), (19, 17), (19, 18), (28, 20), (23, 21), (29, 21), (85, 21), (23, 22), (30, 22), (28, 24), (27, 25), (29, 25), (27, 26), (30, 26), (67, 65), (67, 66), (71, 69), (85, 69), (71, 70), (75, 73), (75, 74), (92, 76), (79, 77), (93, 77), (79, 78), (94, 78), (83, 81), (85, 81), (83, 82), (85, 84), (92, 84), (87, 86), (94, 86), (92, 88), (91, 89), (93, 89), (91, 90), (94, 90)]
def r1sG : List Nat := [3, 3, 7, 7, 11, 11, 28, 15, 29, 15, 30, 19, 19, 28, 23, 29, 85, 23, 30, 28, 27, 29, 27, 30, 67, 67, 71, 85, 71, 75, 75, 92, 79, 93, 79, 94, 83, 85, 83, 85, 92, 87, 94, 92, 91, 93, 91, 94]
def r2sG : List Nat := [1, 2, 5, 6, 9, 10, 12, 13, 13, 14, 14, 17, 18, 20, 21, 21, 21, 22, 22, 24, 25, 25, 26, 26, 65, 66, 69, 69, 70, 73, 74, 76, 77, 77, 78, 78, 81, 81, 82, 84, 84, 86, 86, 88, 89, 89, 90, 90]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [87202046476545]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe43647d8
  | 6, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ffff0000f0f0f0f000000000f0f0f0f0ff00ff0000000000ff00ff00f0f0000000000000f0f00000cccccccc00000000ccccccccaaaaaaaa00000000aaaaaaaaffffffff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x34a886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffa88fffd40afaf9cafe7ccfd0fe0fca7f0afaa88afe540d65d77d65ebf72f77f73dbbfffffff010000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff000fff800078f9c07e7ccf80fe0f807f007800007e000c64c52c6162a30332d31c995ffffff000000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_95 == dom_95) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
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
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_95 goal_95 := by
    have h0 : isConstB dom_95 goal_95 = false := by decide +kernel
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

end S_95

theorem low_95 : Lower dom_95 roots_95 goal_95 7 := S_95.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(28, 12), (29, 13), (45, 13), (28, 20), (29, 21), (85, 21), (28, 24), (29, 25), (45, 37), (101, 37), (45, 41), (45, 44), (60, 44), (60, 52), (61, 53), (117, 53), (60, 56), (61, 57), (85, 69), (101, 69), (92, 76), (93, 77), (109, 77), (85, 81), (85, 84), (92, 84), (92, 88), (93, 89), (101, 97), (101, 100), (109, 105), (109, 108), (124, 108), (117, 113), (117, 116), (124, 116), (124, 120), (125, 121)]
def r1sG : List Nat := [28, 29, 45, 28, 29, 85, 28, 29, 45, 101, 45, 45, 60, 60, 61, 117, 60, 61, 85, 101, 92, 93, 109, 85, 85, 92, 92, 93, 101, 101, 109, 109, 124, 117, 117, 124, 124, 125]
def r2sG : List Nat := [12, 13, 13, 20, 21, 21, 24, 25, 37, 37, 41, 44, 44, 52, 53, 53, 56, 57, 69, 69, 76, 77, 77, 81, 84, 84, 88, 89, 97, 100, 105, 108, 108, 113, 116, 116, 120, 121]
def mpG : Nat := 0x3fffffffff
def pool6G : List Nat := [137977922325516]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000cccccccc000000033330000333300003333000033330000cc00cc00cc00cc00cc00cc00cc00cc0303030303030303030303030303030308888888888888888888888888888888b3333333333333330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc12ffc13f0fb7f0fbe739cdf77ffffffffff9be7bb3edbffffc8220
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc00ffc03e0f83e0f8c731cc731cda37cfb3f8963bb1edbffffc0000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 38 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 38 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_125 == dom_125) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 7 := by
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

theorem low_125 : Lower dom_125 roots_125 goal_125 7 := S_125.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (7, 6), (11, 9), (11, 10), (28, 12), (15, 13), (29, 13), (45, 13), (15, 14), (30, 14), (19, 17), (19, 18), (28, 20), (23, 21), (29, 21), (85, 21), (23, 22), (30, 22), (28, 24), (27, 25), (29, 25), (27, 26), (30, 26), (58, 26), (35, 33), (35, 34), (39, 37), (45, 37), (101, 37), (39, 38), (43, 41), (45, 41), (43, 42), (58, 42), (45, 44), (60, 44), (47, 46), (62, 46), (51, 49), (51, 50), (58, 50), (60, 52), (55, 53), (61, 53), (117, 53), (55, 54), (62, 54), (58, 56), (60, 56), (59, 57), (61, 57), (67, 65), (67, 66), (71, 69), (85, 69), (101, 69), (71, 70), (75, 73), (75, 74), (92, 76), (79, 77), (93, 77), (109, 77), (79, 78), (94, 78), (83, 81), (85, 81), (83, 82), (85, 84), (92, 84), (87, 86), (94, 86), (92, 88), (91, 89), (93, 89), (91, 90), (94, 90), (122, 90), (99, 97), (101, 97), (99, 98), (101, 100), (103, 102), (107, 105), (109, 105), (107, 106), (122, 106), (109, 108), (124, 108), (111, 110), (126, 110), (115, 113), (117, 113), (115, 114), (122, 114), (117, 116), (124, 116), (119, 118), (126, 118), (122, 120), (124, 120), (123, 121), (125, 121)]
def r1sG : List Nat := [3, 3, 7, 7, 11, 11, 28, 15, 29, 45, 15, 30, 19, 19, 28, 23, 29, 85, 23, 30, 28, 27, 29, 27, 30, 58, 35, 35, 39, 45, 101, 39, 43, 45, 43, 58, 45, 60, 47, 62, 51, 51, 58, 60, 55, 61, 117, 55, 62, 58, 60, 59, 61, 67, 67, 71, 85, 101, 71, 75, 75, 92, 79, 93, 109, 79, 94, 83, 85, 83, 85, 92, 87, 94, 92, 91, 93, 91, 94, 122, 99, 101, 99, 101, 103, 107, 109, 107, 122, 109, 124, 111, 126, 115, 117, 115, 122, 117, 124, 119, 126, 122, 124, 123, 125]
def r2sG : List Nat := [1, 2, 5, 6, 9, 10, 12, 13, 13, 13, 14, 14, 17, 18, 20, 21, 21, 21, 22, 22, 24, 25, 25, 26, 26, 26, 33, 34, 37, 37, 37, 38, 41, 41, 42, 42, 44, 44, 46, 46, 49, 50, 50, 52, 53, 53, 53, 54, 54, 56, 56, 57, 57, 65, 66, 69, 69, 69, 70, 73, 74, 76, 77, 77, 77, 78, 78, 81, 81, 82, 84, 84, 86, 86, 88, 89, 89, 90, 90, 90, 97, 97, 98, 100, 102, 105, 105, 106, 106, 108, 108, 110, 110, 113, 113, 114, 114, 116, 116, 118, 118, 120, 120, 121, 121]
def mpG : Nat := 0x1ffffffffffffffffffffffffff
def pool6G : List Nat := [122524394389761]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 3
  | 5 => 84
  | 6 => 578
  | 7 => 1781
  | 8 => 1006
  | 9 => 54
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf54a215cb7d185b87b3e044b
  | 5, 0 => 0xc442ab6bc35fb224c30d12c9bdbea426bc1f6b87bb352687b3d7a363b25b5fc3acc34bbea97998929c3f149e9bff5d119b0877579918137098d6d99e963c05f88e658d4c7ea6cfe37916be3e78a43d797641abc37130dfa56c9875e46895647e673878e466090d2362fa43d262f7dde95ff7657d5f028d755e903d505e89aab95d5ebc115c34968c5a4f7db059dff0a759aed90d59aa264058ca3a1b57ce92dd573dcade4f9c1d904e5596a84dfd20ee494263ae47661c43472322c6399ab80337c78c2836b1d59c333b9b2c2f0a6c6a2b3d967027b4e51e2668c7af254088ae242ad22220985b88195b2ea2142a8c740d6d58b20bd1cff309f26b7507d45385
  | 5, 1 => 0xf5edf032f543c573f4d64e0ef48fb871f2802e5eeb76eb97eb66eb10e8958ed0e855a66de7ee35e0e4dedc1de37f2d94e2bcc1f9d6e76661d6cff407d4f14512d312b615d04159d5ce67465dce16e2d0
  | 6, 0 => 0x1e54c4981d92e2bb1d2ce5181d28324b1d0230361cd26ad41bf0edde1bbb183f19f5bffe19f2151e19e1192f19426cb0190e9bcb190551a617f6bf5a17bb5bf0176180421729bb08159c4ccc156392751471549f145241e1133958aa11a8ad35119ff85f1176453c116f108710d2ae3610b7a6331081137b10511d110f3b3dbc0f311a410f2c7e8e0f2a71010dc81d7c0dafb73b0cf95e9b0b7527bc0b260f9d0ad2ac050acf9f900aa12ed109f26b7509dc0f52090724d20799517a07156e1306fced6606e8a22a062d2c28060f554b04bccf63044411d3040edd7003eb20ac03985e7a038cb85c02d2952d0299841201b1e652018ccfcc00580363004c2aa2
  | 6, 1 => 0x373cd87d36cb45703677c241365cbcf0356a5857355dae25341454b2337a7ad13370b8aa3367f44a331bb1023287811d317e7ec43178f54930d6b87e30be0bae2fcd4af32f48961b2f231ee72e1410a22de5d67e2dbb13be2c81572b2c479a4f2c0753bf2b56641d2ac41ed029cf8dfd29cd28142981c3752980f387291cc08c291bdbb5290bdb2e27fbd77d27d54362275e69d926f84cef26d8008a26ab3920263f789f25ba42192590edf12482f56223f6140123b5a1e7235a633022d444f12283f6a4226c9be22249b27121e26eac21e02f512156e5562094bde4202a83c2202a5c06201f53b32013a4311f9fc9d51ee98bde1ed8a2fb1e8c747f1e57d4a2
  | 6, 2 => 0x559e585655965a5d55393a7f548bc94e53a6895253501945532b221f530eba4652d084f752c24143512f500a50ac99ed50a982c650604fee5005bfb04fc9e9b74f9439744f7c6c604f2f7af24e5a66e24e273c2b4dfe75e24dbc4c074d94faf04d421d034ca9788c4c4582524c1127494bc88bd64b21eadd4aad65c34a9a95364a219f004a0ecb6247e9646c47e4b19f4480167d441ee503440a350b43e4cff4439f99a242d1a81642912947428c92c641b1774c413c2175411f85d840c915cb40c2d88b4092e2213e6f4cd03e2596733e0c10933df6fe0a3df523733df17c4b3c9443da3c6c91143c48907a3b0df7763a5f48cc38a99414388eb94437775b7d
  | 6, 3 => 0x71add96d718ca1637173953a71439ddd70e1feeb70ab32226f6addbe6e9510936e7b3dae6e44d61c6dda2ad26db657486d8f802b6d86dc0f6d6ee3a96cde43066cc474466cb49f676c0d2b0b6c08a08d6b9e39476aed15976ae4fb086abdffbc6a51646869d75f0b697e389269235209691bf7e7686c4f7966d43321666e1c8366403ae366271cb6647fe55863687870636591d662c1a542624f590860b94a685f8b92585f7a69c25f54fba55f1bc0d55ef7ab545e5afb715e0cd01e5df43c545cb52d155c54e5a95bd443f05a9edb825a574d0459e52cd259287db8591270ca5866121d5865fd8257968c6057505b91573688a6563d2e805616980455f1f0d7
  | 6, 4 => 0x902e7e978ff2f8948fbcc4ea8f4b78358f1376b28de616cf8dda3a178dacde3e8d8533408d7a7f078cf978fa8cdb9e198cc8a2378a271b6c89a495ae88be1805886939b1884e3aa98738841d871164fd86f33c4286a13e468673aa63861a8cca85eb21b584c5d386833e377b8332359c8291d713828e81d2826a8dd18267af5681b8b460817b2017813c6c1b809c82e17fe3d9637fd89d1f7d6276557d2b6ce47d0fb9477cbf41307c67ed1d7b9cac1b7b5ee1c47a93c0177a2454aa796f190b789afcba77a28deb76d7085576222fb8756cf263754d5b897548a8bc74ee827774ce26d77495b9c6745144be72bb8d007236fcef72016d3c71fb1f4671ae4772
  | 6, 5 => 0xadf4fb33ad77a497ad5d51ddad5401d0ad48c68cac5fe4cdac5b25c0ac3433d1ac0974c0aba84fd1ab6c41ebaa30d4c1aa28064daa0a2f83a96a85dea92bc5cba8e4eb50a892b419a7d9fea1a6592b6fa5e32786a58c0aa8a54f7793a523e4aaa4960ca8a48c4a81a46ff283a27eaedba279fc0ea24983e3a19db51ca11be1c8a08a3eb39f819d5a9f31061d9f2fa2799e871e8a9e1fabe59ddb295f9cc390869c9ef1519c3723319c2b4bb39baaf8cf9b698c799b3b0a129ab1dd709aa0f1cd9a5e02539a4e001299d42246992e9692992b99d797a5ff769641cfab9609f6df957c4e979418ea259368ac5b932ec011929ce13092601fbd915a94a69042e273
  | 6, 6 => 0xc5ba3d42c53009ffc5285f18c50a7f66c4075ba7c405e489c4009e3ec3a8afb8c3a67112c34db6c7c290ba86c26402ffc21d4909c1e713d8c169c5d5c1301a99c13002d2c12b5005c001035dbfc28e64bfa0eb31bf557c39bead69c8be9e3ab3be94c087be60f530be40317cbdf677bebdb60670bd59dd6dbd0f6c67bd0b7ee0bb328356bab22c89ba9aa786ba746958ba61021bba5e154ab94a7d7db8128378b7d30a9db703495fb6d6647fb69fd05cb65e3cb6b50061cbb4d3453cb4755c1ab41b32f9b33ead7fb3234b72b2b15729b23a23a1b2263d9fb21b0322b17f6901b1793bd1b14539b8b0bbdb88afc26309af792c0daf5a339daf38661caea44c8b
  | 6, 7 => 0xe1772a0ce114cdbee0810917e01eb352dfe8d52ddf836cd3dece6c6ddd5535a0dd31b72edc6059cada9b1fb9d9b1eb60d96a81b3d89f2879d84d46b3d79f6534d65aad40d628c13fd46e1752d43e5936d427c325d405cc96d3bd228cd2b9c773d27f5b41d24e44abd24991ded1c62f6ad1952f93d108f44fd0eb64bdd0cc5719d0a8005fd075e70cd058c271cf5678bbced7ef07cec49cddce738a3fcdf94892cd707780cd0891afcd060337ccf98d49cbe6713ccabac8b7ca544679c9d749dac9b7ff74c9918187c9618f67c9439cb4c926d3d6c8d2903bc8a248e8c8917927c80a0d51c7ffa026c7f38939c7b62255c7611707c75a48b6c6f1f521c6e19fb2
  | 6, 8 => 0xfe9a7d26fe874ccdfddd4025fd99d9c2fd63a88afd18c40efc7c308afba7e411fa69fa54f900f8d5f8da16a5f89468a7f82cf6d4f80ece19f7c8b4b0f7af0f06f765388cf516768df4be8d36f4527a40f44dc773f448b819f3c6aa25f2c68ca5f2a32687f26e7683f1556fe7efdb81b5eeec1011eee75d44eeb4615deeb13891ee12e1cdee07ccb2ed822078ecdf0fc2eccf9a7eec78778cec426be1ec21580eebdfdc51ebb47b3febb22eadeb552e7cea8e05dce987e51ce97ab44ee858795be80fd15de7d29980e704dad0e6fd2cd2e6fa1ad1e66639b9e541b136e508611de488f18be4798838e2928f24e2549bfbe1c6c3f9e1c12e11e1a6af6ce18779ff
  | 6, 9 => 0xffa7c844fed3f6a6
  | 7, 0 => 0xb81e4470b7efc6a0b7c04c20b7620ce0b5ddb490b530f2b0b39e2650b30cb8d0af3449f0ae7b09c0aa9374f0a6f002f0a69e8c10a4f13c70a43a2c80a35e04f0a15f3e709ec86170975d7d209380fd408f275e108ec678308eb2c8808c240fe08b20ca80822b4a307fe228807f6e6810760e25d072f7f9a06eb86ba06702c4b0657949e064302cb0623b7b7060a6a3f06088b0005d6b1d205bbb0bd05af99e50564eca40562d82e053cbe9105016f4504efe592045ad5920410ee2c03f1578503eece8703ba195503ad619a03985e7a03804ce3037e4be0037872b202f6ee5302c3a51a02a8b17401c0a2e701a196cd013492f700fc454700f4df2200ddacaa
  | 7, 1 => 0x14445eca141ce8fe141844ef14094de51404a73313fc81bd13ce7c27139d02e913482c931312457f12c994d312c28b2f12705f9c1268587c124f85dd1246b2cf12462bd4123c6cf712373fbc122f385d1227a3eb12244500122014f91217d218120d0f3e11b81b0611b1fe86117c81ed113d029c1132116d1129b4bb1102a2d110ffcc9c10cdc72d109c18c8107773cd102a1e841019c3b40fbda5f70f9f0bbe0f4e2c5a0f41c54a0f0ee0ba0e8866b00e4e2f900e4c1ac50e150fb00dbdaf500d9d8bf40d3580300d1cb5990d0c48db0cdfc4ef0cd582ae0cce2af80c77d5a60c51f0e90c50b1400c4eb3f30c4ce6190c3741000c0c7f810bfe21200bd197cd
  | 7, 2 => 0x1cc6a2d91cbdc7791cbc460c1c61bdca1c546f011c2f00e41c1e1b201c1b4f211bf5e1041be51b771bdeb73d1bda33fb1bad90161ba8c3501b56186d1b5428471b355acc1b2390681b02b2151ae869901a7c3e521a2fb7381a1fa4401a1f54ee19f6988819e4564719dea58d19b0e46b19a37236198e6699195bc1fb193520121931313f19230430191c6461190ee44f19011df918a9740018673aa51827dd851805d5a417f7008517f369151791d5471776e90c1771e3811705552616e1723716dbe84116db87d516bd0a59166030cc165ad6cc1647ca5c1603e69b160282f715ff762c15c9631715568145152fb4ee14f8265414f40738146ac20b14643699
  | 7, 3 => 0x238d974f2354caa7233efb53233bb589231151c222f2e18522f0ad7922ee679722d0405f22b6e41b22b084412281c12e227764612249b271221fe48121fa3f0921cb556f21b0ac8821af3d4421a30c4a2195525021833ea12174f91121519ff5213bbbe8212a4420211c5a1e20f4c86620d31e3f20ce2b7620bc343320a9d5a320a3afea206a95232065fc5a205f05c3203a617c201b7f3d2014f6c620139eec1fc761ff1fc12f9d1f9b0b161f84e77c1f5c86281f3b29621f295e471f21f6831ef55c2e1ed7b4ba1ed5b76d1ec5cdd51ebb6f221ea275271ea09f651e82a9891e38922b1df092531dd253aa1d9e8e231d9e8e0a1d85e8be1d72857f1d3c2d0e
  | 7, 4 => 0x2ba69a342b8c9e672b57f9062b30777a2b1d94122aee3e1f2ae907422aaf75172a9d14172a994cca2a9103df2a8cd91e2a831bd92a69856a2a64f31e2a4d2dfa2a30658a2a1d15ee29cea10f29b34711292dc61e29018c1128f4c9af28e7fda328e7c89828e7344628e2a5cc28c747de28ab0abf28a985ec284d6d5f27da2af8276891f827680e912763609f2733fa0826fcf1a226eefae126d8138526bde4b626a3ec782650a4c82632174b2631db7925d2ce6625c8aff625b8ea7e2590edf1258e4f99258bd4d225828054254d36b024f4c5d324d5e58a24b24da0249ed5922461f7992460eddc2429b0c72422503323f828bc23f4142323daaaca23981680
  | 7, 5 => 0x36276278361b784d360fe99035ba2fc7359f704c356f47ae356cfdb334b43a3d349c32e3347febe2347ab70e346bc05c3437b00233a2557d337a7ad13374073f335a973e32f7a62632baa1dc32abf5b632a63d7232836293328181fc32794d973268fb343263c0e532420eb3313e1e96311bb38731081e6730e893b330773b9f2fee56932fa440a72fa1bc442f89bf642f6120fd2f2ce4cc2f1646cc2f0fa6db2ee22eff2edb727b2ed47f692ed0eb082ecd6d802ea2529b2e93880f2e6c087f2e50538c2df7d7e62dcb302e2d72b0da2d64f8e22cd3970b2cd197e92cc663a72c9c45bb2c5edd722c44e2fd2c0bc31d2becf9ce2bc41b672bb7946e2bac6215
  | 7, 6 => 0x3e4b990c3e4b1ee13e43a00d3df523733dcec4d33dbcd7213da1925e3d7f43633d6d90453d0d03423cf995223cdba6723ccac63d3cafc4243cabcc2d3c7aba583c763adf3c65ae443c3901413c1db8d93c1464d73c0edef13bf207ad3bdd40a63bcb07e53bb226ad3ba96b083b94d43b3b51d3573b401ba83b2099f63b1b967c3b09ebd63b0067963ac20c3b3aa9afbf3a9dbba63a3fb75d3a3d54e339ef957239db9451399693b2395d73d239529d45390fc926390aed18390150a338e90b2438d0a8e5389c29f9389842de3859d1e03816df63376dc556375336a03741a3fd3720881d3687b6ea367e3a47367c448236724301366f70bd364414c636412658
  | 7, 7 => 0x48ce69e54896ed0a487700a248649b08484f633148471d16483e998a4831d79c481e3e98477ff63c47690df24713196346d8366846ccef2a46163cbf45f81bf045ec0c4145aacf854598f8e745845f184537fad144d475f4446036eb4433d44b43d8e3b543850a5e4361a93f4356a92a434123f742f5547542aa1d8c428bfec142843a224263204342502cdc424d1e5142315828422a4e42420d3704420c42fc41d2ae97419162c1418fb1e9416d4502413315254128b85840dff8544097adca407d2a90407c8821406ff8b64062af3140383abf3ff9b4543fdd1e233f710af23f6e0bc53f66c3a93f6100963f2839c23f1f06a93f16db183edcedcf3e89cc55
  | 7, 8 => 0x52c2414352a82ea9525156fe5239140152313ac0521644bd520f154d5205269551fa356a5194edea5143c95d5138b716512e1e7d50984c775046531d5042b19a50145d9c500991ba4fd735c54f76e66f4f746b474f3dc68f4f0792e54ebea1d94e906f374e60f9c54e520b5f4e3b135b4e2603994e1cfbd54e04f6154dfe51f14deb8f024de5543d4dda9c4a4d8676594d706c1e4cd6719a4cbe08404cafc42b4ca055284c761c6b4bd606374b96cca04b8b7beb4b2f01044b2e6d954b0558164abd17144a9e4dc54a9b4b264a5f2ddb4a4e73654a107c4049f82b9949eeeabe49dd75b749da3a1a49ba6bd24982a83a494d308d494257d648e1b98148d1af47
  | 7, 9 => 0x5c615b075c4c48145c31649d5c09abb45bf685265bf3cfaa5be9bf4c5bcfa0de5b73dee65b12130b5b0829275ab0ddec5a7fbcf45a7c5bdc5a56edbf5a25d2055a1db2ef59ff99ab59f28e5759c7dc1a59b50b9859b2f5d359acfde3598ffec75987d017595f39e2593f69f95934d8125923a626590550f258d6503158a1a9d1586d1739585a78fd583bc269580087c357efe95c57e712f657acf5a357500c3f573807925719d89556fee7b2568ac52656089bd155e8acb955e5f96d558e6c9d5567869b5547f4aa54a9655254907275548918885428944e542658d053e84be753e2c52953ba0d83536ed50f533ad0f553333a48531b31dc531112bd52eae2e9
  | 7, 10 => 0x66b11b4b6697757f668cb624668c651666448b1d660b6b3d65e4323565dd194a65cc2a0565bef08f65ba3dc265a3f96a65977d33653b971b65397e876524d4b4651dc5fb64e7d4c564e4a61b64b2fce364a4d6f0647e4f74641bf16463fc04fc63d279b5636292ca632e89fc62e9a1cf62822e596267e5246236c44d61fde9e961fb5dc861f39bf961c4ca09617088556145a55360d8fb8960d8711c6076af1b606bfc4160504ce8603bb373601e98f95feac0205fe8db155fbd65735f8d480d5f722f0b5f2e7e875e4f994f5e1597525e0501665dfc1d035dd1ec855dcc6e765d81b6995d514b225d3e69435d2738d75d1d49095ca36af55c977fba5c81875f
  | 7, 11 => 0x6f33a72b6f0d31046eef22646eb8d1a76e7d88a06e295eb96e13287e6dfc4d186def1a866de910696db63f1a6daee0cc6d72657a6d53d52f6d4c68a26d2061316d035f566cf2dada6cda83836cd8ee756cbf2ee56cb71ca06c8a5b1b6c3955c36bf038816be95e2c6bdbbe3f6b86e9bc6b7f01cc6b7def1f6b47fde96b47c2456b32bbf06b1180626ab70fe66aa947506a6ccfd86a61d7f46a5d6d8d6a33f91d6a31dc9469ed824b69d70fb969d59c8969a23d03699cf85e69996d23698cf3af6989bf9f695fc0e7691db11f68e379ff68afb552689172456863a4fe6805d10f67fb20c567dc0ae8679e922067938b906769073667608054670a92a766cf928f
  | 7, 12 => 0x778c31c87787a42877775028777509ea77564bb977322ee876e5fd0376d9ad5d76c387017696915a76448d11762482bc7601603675eb62dc75dbf21975d861e675a260a67595b231758df98c758401bd7570a549754dee3874f292bf74ad0fdc7480cfe8747cc2827473effc74558c9373f4cb4673dd4e9e73bf77c173a42ebe73a361e8738128247318b35072edbd66729db5047290e2c9725cb801722023d07205036b71f93285719c77ad7197f3937173953a715faa2e715367b1714a5644713cdad270e28eb770d056de70c409cc709007b3708c04e0705ddad5705d79147049a688703d20ac6fc74e8e6faf742c6fabdfc36f9c4b736f6444456f5756c0
  | 7, 13 => 0x7fb9bcc77f7740317f620f797f5d47f37f47980f7f1d50387f0d5c5f7f0541c27e8b03c67e67c8a97e36f1407e0a1fd87e09bf007df750497ddf8e827dd0fff87dc6b32f7dc0c5337d98ab6a7d65569f7d5f779a7d58310d7d4c2e8a7d4a313d7ceb60327cc6eb497c10c3197c0e26227bfdb00e7b92d5907b8e61bb7b783ff27b72c8097b4e07a07b3f20127b31f1ee7a3220cc79e783ce79a807f8796f190b7959983a795538f8793f96427911f3f07907e91678d64f7c78c9a32478a24d637886a7e878515147783db8df7839165b782b5af07817b8337811e06c7802883377e9741d77e4a88d77dab3ce77d0a06477be808d77a28deb77911035778f12e8
  | 7, 14 => 0x8812eded880cee8687e6404787d78fd787cf051687c5dd0987b53e8387a8d5708794cdf6875bae1687501d518694873c868e9052865b182685f1d43285aee6eb85a43d05856b7e668533bff685325e868524b87e85186648850c99b984edd7e784b65c878496e31e848f9194846045eb84554d6183e9d2f583de1d0683d8973a83d55b4e83b3d10983ae36ac83a7999a8395fa12834c6f42834634998323c835831cc39283134f6282f22bd482af60f18291d713828103d2820cd18282052d458202645781fbde8781f6410c81c9447781ba4da881ab1ba0816145a280fed93180b0623380a0f21680980f6f8083d2c280761e00805cd3f88021231d7feff27a
  | 7, 15 => 0x91c34b2891b24d659199fc1391945fd99184ceeb9165c45d91560a88913362cd911ab68b9113a2ba91132d5b910a85a690faa97290e9361a90e37b6190cc33c790bcace790992a6690779954901df0a68ff1716e8fe67b148fae0bb98fa5c91d8fa3fecd8f156fc48e6a9e758e4a8ecf8e44e05a8e40bde18e40b9f28e112fb38df3f5888ddaa6388dda7e7c8da15e9c8d4fec4b8d44168d8cea8bc68c88c5718c6793118c4fa5918c384a368c2d62ba8bc699bc8b4ec28a8b21f0158b21d3018b018e928ad854c189b927fc89a4f14a8962b7ef8953f03689524669890870db8903e7df890152ee88f87a6688dc4f828896c6c1888863b08839f47e8822531b
  | 7, 16 => 0x9ba2e6b59b771f9b9b6c60a19b02a3d69a5a1d339a552cae99f209fd99f0740999d33e48999fc4e39982f66d995bc4f1993a63059931892e99220e62991a769d98b30fcf98825a89986b602098640f4297b68f5e97acbdb1977d4a8a97457b0a97332a14972d3dcd97047a5c96fd644096ce4bb096c277739687521c965daa89964f252a961fefa2960465df9602e4ce95c8425495a3c70c95738f3a955ff46d94b41c9b94a6097c949cb6d3948c30bf943088ac940b710d93c5aa7593c53f13938c4e49937441ff9347b7de934384e79341106792ee7fad92ac29d292a8f0ed929ce1309250f5f59248a4349240c041920424a691e912f391e8810f91c827d0
  | 7, 17 => 0xa450281ba44f2b4aa40cdf66a3c9ba3fa39bba2ca345b2d6a31a7acda30dd09ba2d4b0bba29e7d11a2939595a28a4511a20951b7a1e8076da1e61a0aa1c4a359a1bb331ca19db51ca13bc272a133486ea11191f4a0ffb441a0c6a2d0a0801229a07ca705a0418552a00816c69fe9fdb59f64a5209f2fa2799f2ea13a9f2cd8c89f0023059ef5815a9ec982f99ebf4db09eb466349eb422719e9479cc9e6e2e249e3dc2b29e36c5729e237ed99e1ba9719e155d0d9dfd3cf09df8ec069dede79d9d8b78239d30928d9d2ff76b9d1992669d047f139cf8b8919cbca1149cbc98229ca0039b9c8253ef9c542b6c9c39a28a9c1dcc969bfd82819bfb85349bab27c5
  | 7, 18 => 0xae322b3fae1cc239adc0bf04adadd4d7ad89a750acab0d94ac9d4b7eac52b293abe58abcabadc4a9aba17a17ab5b4766ab1a4f76ab00f988aafa63baaa6898b7aa446650aa193f6aaa0b4670a9efa2cfa9de45e6a9d30acea999d69aa994f206a961c74fa960d11da923d7a4a89574a1a890d603a88549cea86f5cd3a8564541a852ecffa84eb3eaa82e5aaba8140be6a810f9e5a80d0559a7b2a6e5a7a34756a783613da7800d76a77c7965a73b2015a70b66daa6f49d95a6ee7dbfa6b5c5a1a5e2d217a5c41861a5b70c88a570d984a53f3a1ca5368860a523e4aaa4e6f120a4cde5cda4960ca8a47e6736a47b67e6a46f8489a46c77f8a4655b54a454e127
  | 7, 19 => 0xb7a1f54db78e6097b789dcafb777c4cfb7599c14b754e947b73af671b7156339b6f9d4eeb6f5ea46b6b87180b6a7b82db67ef4bbb678c9cab6595b28b6586a49b5b41ea3b5a043ffb594d415b57f9fa7b55bb435b550db35b538a613b4e7fc18b487030ab4837ed1b45d2689b44c6f97b4493837b393fd6bb36ec44cb3540f91b33ac233b3048b6cb2df2d80b2de4f3db2d4fcb7b2b24227b218955db2115aa0b2053b79b18643e4b17be717b15d7dc9b0e4f8c7b0b8af4db0a26912b099d506b07dc9feb07466e9b06b73f1b023b70cb0121dedafb58d06afa095e0af9ecb6daf6e00deaf6199c2af5c0aa0af489187af16551daf153b88aec08c48aea20834
  | 7, 20 => 0xc1745c1dc168ad6cc1609695c08a4902c07bc497c07263b9c05b6139c0584cebc056b5e7c04b40b8c047c27ec038cd43c02a5132c01e00cec014774ebfc77b96bfba1f23bf8a0a7fbf6be1c4bf5a0d45bf2e94b3becab730beaeeb6fbe93cc87be8e421abe642babbe59a53cbe55ac8bbe107264bda6d551bd816734bd6c5ed6bd4df2ddbd280bd1bc9c4843bc4a43fabc320cb3bc2d3522bbc58c82bbb7422ebb7b86f0bb70eca8bb3418a8bb2066aabaf17c84bab74564ba879447ba7e2584ba7197a8b9ff00ceb9af5be2b9a02ccdb9958695b934e840b92198a4b91b8eaeb9181a8cb8b7c9c7b89a4bd5b864182bb84bc6d0b840ab8db7d3b3b2b7ae08a2
  | 7, 21 => 0xcbb32b5bcba89c1ecb807fa2cb77d926cb5fe99bcb3ecd41cb214f4fcaed35e5cac62f30cab28e00cab0b24cca9be243ca9a1f83c9c08c47c952a32ec94df1b1c945605bc8d006c4c8bc9a67c8a872edc893a476c861f688c81d73e1c80901c9c7ec76bfc7bf2e41c7adb006c7a5d554c74f970ac74d9a5bc72e71cbc70e0684c70007e1c6d4cfb4c69eecb3c69de180c671ebdfc639282cc60be4cfc5cf573dc5bcbad1c5b6bb8ac56630fac5464492c470df7cc45af3f8c42eb792c40d475ec3e25d53c3bf7ce8c3a172ccc3936b41c320d880c306eabcc2f19c4ec2ed5498c2bb79ddc2906b34c27e8ab3c2394fe8c1ef4465c1d4f210c18604b2c17b807e
  | 7, 22 => 0xd4a25d6ad46da0e1d43e5936d41e3ef9d40d082cd3e51f19d3b8e41dd3afc822d39d0fdcd39a8a9ed317b4a8d30e7a80d2d81975d2a0df49d23007ced185c77ed17678aed157af5fd1154594d0d7dc28d071c7b8d06dac55d05be421d03b8d8dd02833bacffbb970cfddd77ecfd173f1cfb82fdbcfa4cb5dcf9b1b1bcf87cb7fcf81ad46cf58c6c0cf007eb0ced50b03cecab364cec118a2cebc9fcbceb9b6ddce860bb7ce696cdece5a0111ce2a00c4ce143b7dce0d0bd6cde34b8dcddbf9b7cdd53e1bcd97494dcd8a3fd3cd88a925cd787ffecd707780cd679067cd446402cd2b2250ccfe52ceccf20270cc6544b9cc5c9d4fcc1c8a0fcc026b57cbe02928
  | 7, 23 => 0xdf0e1470deed5ac8deea97d0de97ca1fde865fe5de6b731ade672ca2ddf1c139ddde13f9ddb4b1aadda7b50cdd568e15dcf96077dc9f5b07dc58bf9fdc3e8f5edbf4f892dbe4d9c2dbaf558cdb6756b3db6679bedb57c61adb5596eadb4c28afdb2d59dedb20a56cdb1f061fdb15adefdae8fa02daa88586daa84752da853ce9da412c30da3465aada208f12d9fa87a1d9ec8cf9d9bd4d81d969bdaed94e5bbdd92f797bd8c02ba6d8951d7ed85bfd9ed7b7110dd79a6020d74b9fccd72631afd722c14ed6ec31add6e6c563d6e26f86d6d07c34d6cc1a5dd6985167d692fa7dd68507a9d61c71efd60f97a1d5723b89d4f474f5d4e71ac7d4e4170ed4ca1e94
  | 7, 24 => 0xe6f19e3ce69c1567e6758d83e6036a68e5f53b92e5e7e021e58bbf71e575d4bfe560b635e53bde67e52a800ee5166de4e514bc35e508af4de4d3fea7e4cb9d88e4a1cf69e488179fe4872acbe485ba91e47ff537e479324de47254f9e3fe676ce3d9d697e3d2522ee3d20e2be3cfec45e3cd5a8ae399324ee391b03ce362e40fe35265bbe33f186be33bace6e2f8cb32e2e00b89e2a5312be2944758e2712dbce26dc46ae25def8be25b2778e2465c03e208b0c0e1cd4721e1c6c3f9e184f547e1843e2ce15cfaa1e141bf2be135bd76e123dac1e0e3f5aae0886f6de0466f40e02ea024e0277a65dfc789acdf8152ffdf752a01df5dfbe3df23b7b0df186f9b
  | 7, 25 => 0xee936416ee8ec002ee5d2287ee5af4e4ee587d50ee42a838edd6913fedc5d298edb1d2a7ed88f429ed6a2874ed4b5bdbed4ab6f7ed458c3aed3bcb7bed1a1a08ecb31947eca7257eec951fcaec92f241ec5e6aeeec470c6eebfefb4eeba35667eb7d6d97eb38e9ffeb13721aeafa1bbceaf3ab7deadb8f5aeaccc97eeabfdbbdeaa26e6eea9f905bea88206bea86bbddea4e01d6ea4dbb54ea3b138cea37daa7ea2a57a9e9f04f17e9d2a346e9a9c4c8e9930e60e97c109ee9724730e96737fde94cce91e931f401e8a21715e89fd68fe8980fc5e86c532be8281420e7e61875e7dad2e7e7d0b3c8e7bdd7efe7876fb1e759c6e4e75686d0e73c13c8e6fcdd80
  | 7, 26 => 0xf82cf6d4f7e7fcb5f7aedcd5f778a92bf771dbe4f75b0221f6ce3927f6a5a9c6f6955893f6819ca5f5e18264f574474bf55246cef5506ddcf50fedf3f4dc82a0f4a87c20f494a606f48dc47df477ebd1f4527a40f45160bcf44dc773f417d57ff3fe4d62f3e928d1f3d57e77f3bcc0f0f3a849fff3991c26f3667e36f35e7998f35013a3f33ec79ef317eeccf300aa8ff2f00546f2eaf353f2b7d6bdf2967310f2840f3ff264f621f1eb37aef1a7323af19517eaf1910b3ef1860749f17aa4aaf1290ec7f0efa983f0ee59f1f0c94cbff0b53a11f0af8180f0a2ede2f09c7637f09ba2f8f0980234f05d8cc3f041f989f008d9a9ef707ef7ef1f004cee9f484b
  | 7, 27 => 0xfff47b90ffd52eb8ffc69c85ff744fa0fedaab08fec8ae36fe93e255fe4105c2fe36e6a3fddea10dfddd4025fdc43424fda31b0afd6d0455fd6ce760fd5fb08dfd28e004fd0886c5fcfcd349fcef2995fce1d441fcbac1d0fc699d43fc5978d2fbea10dbfbdf11d5fbb3eaeffbaa49f4fb8a5c8dfb763187fb3a3182fabc287efa89f122fa7ade33fa6b5027fa61d661fa57b742fa0eb0fff9ff19d6f9fe96e8f9f5ce4cf9deadd5f9882daaf9632c00f95044caf93690e0f920c278f8db926ff8d30d21f8c4a614f88a6de2f87c35dcf8458c3c
  | 8, 0 => 0xfc3b1df0fb337cb0f0eb80d0f06994d0e6d5e210e0815b50dcb36fc0dadfa5a0d82bce40d552f9b0d4abfac0d3268a60cdfc4ef0c773f860c5d09e50c51f0e90bec28f30b0609310ab4a1890ab35a530a944c7d0a7c280e0a7b81a90a6e173a0a39349c0a332f510a1fa6d609de22d109d68ccf09bf261d09a77f1708f35af20819403207db97c8078c2302072f7f9a06d230d8069910f8068a022605dedabf05a2ea15053879fc050fba7704dcbd2404c063540449746d03b7b653039fa6b5030b9f2e02c61e3b029f3d030262d47701f7827101dbcf08012c9525011ae94c00ebb03300e490f200e34df100ddf2a300cfb35b00be36b10028e6e600274461
  | 8, 1 => 0x224ab559211ed87820d44a1520caa210209f6777207832041f598dcd1ec5cdd51dedaf2f1de7d8d11d4ba48b1d29cf891cf51ab41cb620801c4f9d401c429a3b1b7a5e6c1b5837d81b3c53961b23c1681afe2ed51ac0a6871a97e4a01a7c3e521a69146e1a23b7671a1f54ee1a05425419cec22119adf713194af0fa191da051190b69dc19056fde18d249fc17200d3a16d17ef2168f19c1166637bb160282f715ecdf7b15d593211526407d14e4c6381464369913d5d67113b9b299137f559c13741cbf13172ba712afea60128e6dbe128c14af12859ef0127e084312462f1e120d0f3e12034bf411f2fca411aa665d10fb98ac10cf47f7100673930fd78a7a
  | 8, 2 => 0x31e4c1ee31cd2cc231a90883316461b03157935130f8a76830f503c130be63352fb62c572fa0f73f2ee480802ecb0af82eaf12402e5ad0f42e4d59812e1d54c32dbc729b2d85324f2d0125432c59084e2c54b4db2c07c3d52b7606152b1fd4852adb030f2a92cbe42a8b9da72a709c152a6313172a4c6ab92a4383fa2a2fc9032a134ad929fa667029d9da5e29cf964b29cf5f9a29c1469029bd37e2299e18fb298a64c92946da27292cd5a028e43b1e28c93b4a2866c5e2281f543527b71d7427700177263c19f42629e4ba2617efd525b8ea7e258b0893254a64ef25050bbd24ebbc0224582c8424088cbf2406283b23c8f7f1234f5f7922a83ace227957f7
  | 8, 3 => 0x41bedf38416b83fa41579f7d4129e34b41063c8740fbaa5140f5ba4240c7e70740bb737440883beb404f1c0b404bf1993f3c68383ed463d33eaffdf93e95daab3e5b36bf3dd5d1c13d5b38783d421e443c82caf53c5a87423c32dd5e3c1a0eb13c0edef13b7a38d33b6409d33b2099f63ac240543a93fdb63a91b2743a5d6d8d3a18cd323958a0f3394fb8b4392c4c5d38e1339038d0a8e5379bce513794f8c737839df3375cae673758d8c136c21e2336c157f036b8da2f3665029135d682b235758c3a356cfdb3353ad8eb351f28e73517af45345e83af344f0f29342ef2dd3415ef4933eafd3e33c660013396ca9332f7a62632a511943255c9aa321af598
  | 8, 4 => 0x51e8ca4851b693ab51800ebb5146eedb4fd860234fb656414f76e66f4f7001984f47666b4f3dc68f4f23b3f54f0792e54efcab694ef8d9b44ea4dd984d8b8bdc4d1f0d0a4c976bcf4c197ce34beff0934b8bd0864b7de2204b3b30b14aa6d8864a65c9ba4a46c8134a3e12424999d4f84982a83a48dc8e6448c49ed0488128734858a7fc47eda46b47aeab8247aa8650479eb2bf4747e7a84729fcca4719203d466ebc01462e36a1460f732745ec0c4145e81771455463f4455186bb454ab35b44fac76444fa1db344d475f444bce07c44a1f9124328eb01431145a44291700b428905764273a13c426fb33d426ce242423f6bc2423158284210a9cf41dca50e
  | 8, 5 => 0x607f220d5fe8db155faa0f485f42f66a5f0070025ec4e5225e7a70745e76f40d5e48a0085e46c38d5e10b92b5df314645dd1ec855d9313835d5d45e55cf92bd15ccd19515c99a7b05c4f4d0e5c09abb45be9bf4c5b642e405b104e755af5aeb05abc8ed05ab1743c5a85d80d5a3189ca5a2a1e475a0e8d6458e90c7558d9d41758afec9558804da1587cebf4586cdc5d5843cc1457897d18573356b756f6dacc56e4d51856cab3625648323b562090c755eec6f455cccda355b56957559dd18c556c29df555817c95530597054faa4b654e8561754b7c9be549db724547a381d53af9a6d53a138d5536d36bc53064a7252f4ce4052d9dbb352c743405288adbf
  | 8, 6 => 0x6dbc2b046d3d86646ce1db266ccba2d86c9dac1a6c78d0ac6c7230226c6fb5386c3fb0cc6c2af9786c21c35c6c0355d96bf320536be59fe46bdfc9916ba28d866b6945db6aad1ab56aa6156169a020e9696c7d4d68cac95768745794686b79bd6822534b67fd978d67f4ec4c67c38335679d2e7c66a00faf668492776673a3f3661c891c65dd194a65b7cff065a9e55465a3f96a658d4dec6589e6d0657e3cb1653f837665241277650d0185650b718164fe0ced648b31c7646192be640b0b2163edca6b63c0dad36310ce0162e4a82462d211796256236e623d59bb61fde9e961c4ca0961aab76f615fcb7161586c7561437d3a611f4c9560e2837260de9ed7
  | 8, 7 => 0x7b71e4607b6dd1c67b6994847b560a617b4f81ea7b34b1e67b0689127b0410d47a7d51517a73dcc57a72d5957a4a86af7a27f81c79eed83c79eac4a4796de2c7796cd8a379413ee2790dfdbf7761408c775fe21d77564bb97703944876f5200b76e81b3a7610422375ae762f75a33844757c98e9757993917506df3b74a6dd50748f851c74558c93744b2fc67433b9e773f2d57473effae773d3da2d73c806ee739aba4d737e3fee73691db572f0848b72b85b117276fc04724cc6ed723112c2716e180b715d84107159ccc0712eded37124643070c409cc709f29e0709007b36ffad12e6ff842d26fe334a96ee24f846e9f6f316def1a866ddf9bf86dc9ac69
  | 8, 8 => 0x8b313f378af104c38abc432d8a80765f8a59084f8a087668898adeb0891d8b73890870db8836d17687d44ae6878f7c0086ca8c49869920c38679d8ee8655e290863e8dca85e9baae85d3a58185d2e5c48552cf1785096e7584be5e83848e733984833e2e847d64f584554d6184515c6283f95bee83a757a58379858d82912c538245fc6c81a96b4a80f8674380f84f0980ce378f80bf2f2980808c4180761e008059a2527fecd8c47fdacc907fd0a08c7f3218677f07cb617eb1fcf27eb028c67e66cd0b7e439ce07e29b6107e29734e7df89e587ddf8e827dc0c5337dbe67387c6652a27c64cf447c0430ef7bf0e1537be7163e7be224367be06ce07ba15115
  | 8, 9 => 0x9eb37de09e6b37349d99e6009d7dd3be9d5b548d9d4346a79cbba7049c2c93259b1796dd9af4a6149ac5a49b9a6fb1559a352d209a24df759a1ae87b99f3538199f209fd99e605dd99a889eb9980045f991d9b8b98a02c33988a940b980b9786971b78fa971576b396d0746a96bfd52d96a4d8cf95f6170295beaa369575775e9403e07a93ef512a9341106792e0a5cc925f47ca9250f5f5924c0e4492358d309222e770916cbbed90bdf75290bb5efa9036465c9016997d8fa7fb968f7e85b78eb3789d8eaf71d78eab66738e6174548dfc005e8d9ed34a8d8d8c8c8d7d2b808cf9d90f8c564a1f8c32cbff8c18df7f8bfe1f158bf9ac1f8bd5dd3d8b44b64e
  | 8, 10 => 0xac857047ac0707d9ac040c56ac03c689aba938e9ab8343f3ab623f55ab5143c1ab2cfff0aaab0016aaa0bd87aa9ffc77aa15d0baa9dcb0daa9950cc8a923d7a4a9167427a8f03e1ea8d2b317a850758ba8249728a7ed7759a7d6ccb2a7b45779a7a34756a787170ba77df1eca7325707a707e295a69ea38aa64c4c6fa6132c8fa5b90342a5979a20a54897d8a4960ca8a443ceb6a437d960a4219285a4050625a3bc95ada34f92c2a31aba40a2dc573ea22ad984a2059931a1f93924a1dd5d1fa1af7b6ca1227608a11191f4a0cdf1f5a0580e3aa02f27bea025d6c4a01ea369a0191daa9fe86e8d9fdffdca9fa8003b9f8059509f7083209f665d639efa078e
  | 8, 11 => 0xbd248dbdbceb6dddbcb2b5c1bc61b383bbec2fc5bbaadb1ebb8c1028bb73ec4ebaf6b536baf17c84bac7e909bab74564ba7e2584ba6412eaba5dd02cb995bea1b917cd8fb91526ddb8df237ab8c5c946b8a6039ab84fe4f7b7f3667ab7df36a2b777c4cfb76a8e48b7304f88b6e81122b6b87180b6ad522db640ec43b634420bb5f3d32ab54ee1f2b5416367b4a29fe5b3a83e66b398956eb38bd90ab36f1e86b359fd8cb3491b5db3294770b2eae545b295fdaab2840b19b1fbc708b1c03c6db0ba412eb07cfb78b07988ffafe962b7afe6373aafb0ccd5afa9f389af8570ebaf22ab5caedf1bd4ae13f666adb40031ad50cfe1ad3efc7bad2b887fac905a35
  | 8, 12 => 0xd0deac72d0cad57cd0a58c92d0a04b2ccfe6e6c3cfa4cb5dcf7e006acf539ec1cf2bfc21cf1dfca2cd80cb62cd12eb77cbc2a3a1cb9ed109cb56f0a8cb4cccc0cb0a7545caea6e3dcaa8a944ca5ab8dac95ae30ec926dd4dc894752ec88e04d1c7bf2e41c78ef939c78e6c5ac749d4ecc6961c3bc647bb61c625c1e1c5abd254c577fa23c56e85b2c4c3a943c43ae79cc423cc4ac401c7bcc3c94e1ec397ce49c35c2706c31a71ffc2838668c267a10bc1c961a3c1c7c6d9c0eaf36bc0b1d38bc07263b9c058511fc01f313fbffa6377bf8a0a7fbf043721beaa9bedbe91d0bebe91cc00be9151c1be46a967be3fcc75be3cff8dbe33af47be137c31bdadf2e6
  | 8, 13 => 0xe2b31bb3e2a2b535e290784ce2699555e1daa23be1b418c1e1777f9de145aa89e04b7191df752a01df632782df333469df3041e7df23b7b0def13f23deea97d0ded08536de410a85de2370f6de19c3cdddcd7784dd836026dd5f96a2dd2676c2dd1466bbdcdb46dbdcae7700db9cc1d4db368354db22e5a3db1f1e4fdb1011a3dad51e53daa5403eda3e4308d980a4dad92f797bd909a4cbd8f8205fd8bf007fd8a178c2d8a058a1d83ae811d76b586dd7575791d744e4e4d7202886d70629ebd6ec31add6d9413cd5a17579d5785759d56e1b5dd4e71ac7d4cda1f0d46d5c29d4029aa7d3d4e951d39d0fdcd3360f72d303e22ad2ef6187d170931fd11b6374
  | 8, 14 => 0xf2d80fa1f2d2750bf2721ab8f1d02b41f1b3c92ff18e3f7cf1551f9cf110d2ecf0fd7c3cf0c94cbff09436cef08bbb4af041f989f023cf4befced22eefbcf3f8ef8f5aa1ef56e089ef463ff4ef3b14b5ee9ef714ee936416ee40ed3becc251f9ec3b263cec02065ceba772bfeb9a0147eb6e52dfea52f08fea37daa7e9c11186e9b0e5b2e98d012ee98519f3e955a311e93f53c7e90c618ae8a21715e85b1d81e8509b6ce83dbd95e815afe5e7b46f4be7ab06f8e7484ecae646e807e6156434e60659a2e5dfbd34e5c574c0e5c202e2e5b9d19ce5b3348ae54a75efe5439b84e527729ee4f1973be4ee52bee48b24f7e47ff537e474394ae3bc4c74e39c45fa
  | 8, 15 => 0xfff93da4ff42f187ff1600c5ff12e046fe9a5094fe803dfafe27bbcafe1aa226fdcbb131fdae81a5fd5e2e2ffcfd74c7fcfc83f7fc959272fc481500fbf0e057fbdf11d5fbd7cab9fbb7c077fb8c9ad2fb7f6cb6fb443382faea3f8cfa3b72c5fa227f4ffa15893bf9c60edff9305a69f8df323ff886cad6f7705476f6ba45b7f6b1a46cf65a6128f6434feef5fca222f5d284e5f5c31063f59dd27af589f083f50052a3f4ea3e47f4d53b27f4a87c20f3f7ad9df3b5d1ab
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92fddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c2f82f95be137c31b777c4cfb398956eb2f317faac905a35aa83b7faaa179779a68b9523a31aba40a11191f49222e77085e9baae7be7163e7b9511f56bf320536aa6156163e0daa35c4f4d0e586cdc5d506e1bf94d8b8bdc475dbbe84328eb013dd5d1c13d421e4436c21e23343d60ba30be63352efa42272eaf12402a92cbe4227957f715d5932112859ef012462f1e120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffaaaaaaffaaaaaaffaaaaaaffaaaaaaffffffffaaaa0000ff00ff00aa000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ccccccccccccccccccccccccccccccccffff0000f0f00000ffff0000f0000000ff00ff00ff00ff00ff00ff00ff00ff00fcfcfcfcccccccccfcccfcccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 1 => 0xffaa0000ffaa0000ff000000ff00000000550055ffffffff00ff00ffffffffffffffffff00000000ffffffff00000000ffaa0000ffaa0000ffaa0000ffaa0000ffaaffaa00000000ff00ff00000000000055ffff0055ffff00ffffff00ffffffffffffffaaaa0000ffffffffaaaa0000f0f0f0f0f0f0f0f0f000f000f000f000
  | 0, 2 => 0xfff0fff000000000ff00ff0000000000fff00000fff00000ff000000ff000000f000f000f000f000f000f000f000f000ffff0000ffff0000ffff0000ffff0000ffaaffaaffaaffaaff00ff00ff00ff00cccccccc00000000cccccccc00000000aaaaaaaa88888888aaaaaaaa88888888f0a0f0a0f0a0f0a0f000f000f000f000
  | 0, 3 => 0xffffffffc0c0c0c0ffffffffc0c0c0c0fcfcfcfcfcfcfcfcfcccfcccfcccfcccffaaffaa00000000ff88ff8800000000f0a0f0a0f0a0f0a0f080f080f080f0800055ffff0055ffff0055ffff0055ffff55555555555555555555555555555555fffffffff0f00000ff00ff00f0000000ff000000ff000000ff000000ff000000
  | 0, 4 => 0xf0f0f0f0f0f0f000f000f000f000f000ffffffffc0c0c0c0ffffffffc000c0000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffeeffee00000000ffccffcc000000000f0f0f0f0f0f0f0f0fff0fff0fff0fff33333333333333333333333333333333aaaaaaaaaaaaaaaaaa88aa88aa88aa88cc88cc88cc88cc88cc88cc88cc88cc88
  | 0, 5 => 0xffaaffaaf0a00000ff00ff00f0000000fcfcccccfcfcccccfcccccccfcccccccffff0000f0f00000ffff0000f0f00000f0f0f0f000000000f0f0f0f000000000fffffffff0f00000fffffffff0f000000f5f0f5f0f5f0f5f0fff0fff0fff0fffcccccccc88888888cccccccc88888888aaaaaaaa00000000aaaaaaaa00000000
  | 0, 6 => 0xf0f00000f0f00000f0000000f0000000fff0fff000000000fff0fff000000000fff00000fff00000fff00000fff00000ffffffffffffffffff00ff00ff00ff00aaaa0000aaaa0000aaaa0000aaaa0000ffaa0000ffaa0000ff880000ff880000f0f0f0f0f0f00000f000f000f0000000fca8fca8f0a0f0a0fc00fc00f000f000
  | 0, 7 => 0xf0f0f0f000000000f000f00000000000ffffffffccccccccffffffffccccccccfcfcfcfcf0f0f0f0fcccfcccf000f000ffff000000000000ffff000000000000f0f0f0f0f0f00000f0f0f0f0f0f00000fcfcfcfcccccccccfcfcfcfcccccccccffffffffffffffffccccccccccccccccfffff0f000000000fffff00000000000
  | 0, 8 => 0xf0f0f0f0f0a0f0a0f0f0f0f0f000f000f0f0f0a0f0f0f0a0f0f0f000f0f0f000ffaaf0a0ffaaf0a0ff00f000ff00f000f0f00000f0f00000f0f00000f0f00000ffaaffaaf0a0f0a0ff00ff00f000f000f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c00000ffff0000ffff0000ffff0000fffff0e0f0e0f0e0f0e0f0c0f0c0f0c0f0c0
  | 0, 9 => 0xffaaaaaaffaa0000ff00aa00ff000000ffffffff00000000ff00ff0000000000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0aaaaaaaaaaaaaaaaaa00aa00aa00aa0000000000ffffffff00000000ffffffffeeeeeeee00000000eeeeeeee0000000088888888888888888888888888888888ffa00000ffa00000ffa00000ffa00000
  | 0, 10 => 0xfffff0f000000000fffff0f000000000ffa00000ffa00000ff000000ff000000fcfcfcfcfcfcccccccccccccccccccccffffffaa00000000ffffff0000000000ffaaffaa00000000ffaaffaa00000000fffa0000fffa0000fff00000fff00000ffaaffaaffaa0000ff00ff00ff000000fffffffff0f00000fffffffff0000000
  | 0, 11 => 0xffffffffaaaaaaaacccccccc88888888ffffffffffff0000ffffffffffff0000ff00ff00ff000000ff00ff00ff000000ffffffffffff00000000000000000000ffffffff00000000ffaaffaa00000000fffffffff0f0f0f0fffffffff000f000fffafffa00000000fff0fff000000000ffff0000ffaa0000ffff0000ff000000
  | 0, 12 => 0xf0f5f0f5f0f5f0f5f0fff0fff0fff0ff005500550055005500ff00ff00ff00ffffffffff00000000fff0fff000000000ffccffccffccffccffccffccffccffcccc00cc00cc00cc00cc00cc00cc00cc00cc33cc33cc33cc33cc33cc33cc33cc33ffffffffffffffff0000000000000000ffaaffaaffaaffaaffaaffaaffaaffaa
  | 0, 13 => 0xff00aa00ff000000ff00aa00ff000000f0f0a0a0f0f00000f0f0a0a0f0f00000fffffffff0f0f0f00000000000000000ffffffff00000000ffccffcc00000000ffff0000ffff0000ffcc0000ffcc0000ffff8888ffff8888ffff8888ffff8888eeeeeeeeeeeeeeee0000000000000000fcfcfcfc00000000fcfcfcfc00000000
  | 0, 14 => 0xff00ff0000ff00ffff00ff0000ff00ffffffffffaaaaaaaaffffffffaaaaaaaaff00f000ff00f000ff00f000ff00f000ffffffff88888888ffffffff88888888fcfcfcfcfcfcfcfccccccccccccccccc0ff00ff00ff00ff00ff00ff00ff00ff0f0f0f0f0f0f0f0f00000000000000000aaaaaaaaaaaaaaaa0000000000000000
  | 0, 15 => 0xff88ff88ff88ff88ff88ff88ff88ff88ffffaaaaaaaaaaaaffffaaaaaaaaaaaaffaaaaaaffaaaaaaff00aa00ff00aa00ffffaaaaffff00000000000000000000fcfcfcfc00000000fcccfccc000000000f0fffff0f0fffff0f0fffff0f0fffffffffccccffffccccffffccccffffcccccccc0000cccc0000cccc0000cccc0000
  | 1, 0 => 0xff00aa00ff00aa00ff00aa00ff00aa00aaaaaaaaaaaaaaaa8888888888888888aaa8aaa8aaa8aaa8aa88aa88aa88aa88ff00ff00ff00ff00cc00cc00cc00cc00ffff0000ffff0000ff000000ff000000aa00aa00aa00aa00aa00aa00aa00aa00f8f8f8f8f8f8f8f8f800f800f800f800fffafffafffafffafff0fff0fff0fff0
  | 1, 1 => 0x55aa55aa55aa55aa55aa55aa55aa55aafcfcfcfcf0f0f0f0cccccccc00000000ffee0000ffee0000ffcc0000ffcc0000fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0fafafafafafafafafafafafafafafafaa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a000ff000000ff000000ff000000ff00000000ffff0000ffff00ffffff00ffffff
  | 1, 2 => 0xf0f0f000f0f0f000f0f0f000f0f0f000ff00ff00f000f000ff00ff00f000f00000000000ffffffff00ff00ffffffffffa5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5ffffaaaa00000000ffffaaaa00000000ffffffffffaaffaaffffffffff00ff00ffff0055ffff0055ffff00ffffff00ff00ff00ff00ff00ff00ff00ff00ff00ff
  | 1, 3 => 0xf0f0f0f0f0f0f0f0f3f0f3f0f3f0f3fffffffffffffffffffccffccffccffccfcfc0000fcfc0000fcfc0000fcfc000000550055005500550055005500550055ff00ffffff00ffffff00ffffff00ffffc0c0c0c0c0c0c0c0c000c000c000c000aa55aa55aa55aa55aa55aa55aa55aa55eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
  | 1, 4 => 0xfff0f0f000000000fff0f0f000000000ffffffffaaaaaaaa0000000000000000f0f0a0a0f0f0a0a0f000a000f000a000f8f8f8f8f8f8f8f8f888f888f888f888f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8fff0fff0f0f0f0f0ff00ff0000000000
  | 1, 5 => 0xffffaaaaffff0000ffffaaaaffff0000fff0fff0fff0fff0ffc0ffc0ffc0ffc0cccc8888cccc8888cccc8888cccc8888ffeeffeeffeeffeeffccffccffccffcccc88cc88cc88cc88cc00cc00cc00cc00ffffffaaffffffaaffffff00ffffff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0fffaaffaaffaaffaaff88ff88ff88ff88
  | 1, 6 => 0x55005500550055005500550055005500aaffaaffaaffaaffaaffaaffaaffaaffffffffffffffffffaa00aa00aa00aa00fff0fff0fff0fff0ff00ff00ff00ff00fff0fff0fff0fff0ccc0ccc0ccc0ccc0000000000000000000ff00ff00ff00ffffff0000aaaa0000ffff0000aaaa000000550055005500550077007700770077
  | 1, 7 => 0xf030f030f030f030f000f000f000f000f0f0f0f0f0f0f0f0f080f080f080f080f00ff00ff00ff00ff00ff00ff00ff00fffffffff00000000ffffff0000000000ffaaffaaffaaaaaaff00ff00ff000000fc00fc00fc00fc00fc00fc00fc00fc00fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfceeeeeeeeeeeeeeeeeecceecceecceecc
  | 1, 8 => 0xffff0f0fffff0000ffff0f0fffffffaaffaaffaaffaaff0aff0aff0aff0af0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0ffffaaaaffffaaaaffffaaaaffffaaaafffffffff0f0f0f0fffffffff0f0f0f0aaaaaaaa55555555aaaaaaaa55555555ffffffffffff0000ff00ff00ff000000fffff0f0fffff0f0ff00f000ff00f000
  | 1, 9 => 0xff00ff00ff00ff00ff000000ff000000f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8ffa0ffa0ffa0ffa0ff00ff00ff00ff00ffaaffaaff00ff00ffaaffaaff00ff00fffff0f0fffff0f0fffff000fffff000ffff0000ffff0000fff00000fff000000000000000000000ffffffffffffffffffaaffffffaaffffff00ff00ff00ff00
  | 1, 10 => 0xfffffffffffffffff000f000f000f000fffff0f0fffff0f0fffff0f0fffff0f0fcfcf0f000000000fcfcf0f000000000cccc3333cccc3333cccc3333cccc333300ffffff00ffffff00ffffff00ffffffff00ff0000000000ff00ff0000000000f0f0f0f0f0f0f0f0f0c0f0c0f000f000cccccccccccccccccc00cc00cc00cc00
  | 1, 11 => 0xffff00000000ffffffff00000000ffffff00ff00f0000000ff00ff00f0000000aaaaaaaaaaaaaaaaa888a888a888a888ffff0000ffff0000ffff0000ff0000000f0a0f0a0f0a0f0a0f000f000f000f00ffffffff00550055ffffffff00ff00fffca8fca8fca8fca8fc00fc00fc00fc00fcfcfcfcf0f00000fcfcfcfcf0f00000
  | 1, 12 => 0xf0f0f0f0f000f000f0f0f0f0f000f000ffaaff00ffaaff00ffaaff00ffaaff00fcfc0000fcfc0000fccc0000fccc0000cccccccccccccccccc88cc88cc88cc88f0f0f0f0f0f0f0f0f0c0f000f0c0f000eeeeeeeeeeeeeeeeee00ee00ee00ee00f0f0f0f0f0f0f0f0f000f000f0000000f0f00f0ff0f00f0ff0f00f0ff0f00f0f
  | 1, 13 => 0xffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0fcf0fcf0fcf0fcf0cc00cc00cc00cc00f0f0f0f0f0f0f0f0f0f0f000f0f0f000ffa8ffa8ffa8ffa8ff00ff00ff00ff00fc00fc00f000f000fc00fc00f000f0005555aaaa5555aaaa5555aaaa5555aaaaf0f0f0f0f0f0f0f0f0f0f0f0f000f000f0f0f0f0f0f0f0f0f000a000f000a000
  | 1, 14 => 0xffffff00ffffff00ffffff00ffffff000000ffff0000ffff0000ff000000ff00c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3ffa0ffa0ffa0ffa0ff80ff80ff80ff80fffff0f0f0f00000fffff0f0f0f00000aaa0aaa0aaa0aaa0aa00aa00aa00aa00ffaaffaaffaaffaaff88ff00ff88ff00ffffaaaaffff0000ff00aa00ff000000
  | 1, 15 => 0xf0f0f0f0f0fffff0f0f0f0f0f0fffff0000ffaa0000ffaa0000ff000000ff00fffffffff0f000000000000000000000ffaafaaaffaafaaaff00f000ff00f000ff00cc00ff00cc00ff00cc00ff00cc00ffa8ffa8ffa8ffa8ff88ff88ff88ff885a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5affaaffaaffaaffaaff88ff88ff00ff00
  | 2, 0 => 0x99999999999999999999999999999999ffaaffaafaaafaaaff00ff00f000f000fffff0f0fffff0f00000000000000000aa88aa88aa88aa88aa88aa88aa88aa88a8a8a8a8a8a8a8a8a888a888a888a888fcfcfcfcf0f0f0f0fc00fc00f000f00000000000ffaaffaa00000000ff00ff00fcfcfcfcf0f0f0f00000000000000000
  | 2, 1 => 0xaaaaaaaaaaaaaaaaaa88aa8888888888ffffaaaaf0f00000ffffaaaaf0f00000fff0f0f0fff0f0f0ff000000ff000000cccccccc33333333cccccccc33333333fff0fff0fff0fff00000000000000000ffffffffffffff00ff00ff00ff00ff00000f000f000f000f00ff00ff00ff00fff0f0f0f0f0f0f0f0f050f050f050f050
  | 2, 2 => 0x55555555555555555577557755775577f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0fff0fff0fff0fff0fff0fff0fff0fff0ffff0000ffff0000ffaa0000ffaa0000ffffffffff00ff00ffffffffff00ff00ffff0000ffff0000ffff00ffffff00ff00ffff0000ffff0000ffff0000ffff000fff0fff0fff0fff0fff0fff0fff0fff
  | 2, 3 => 0xf0ff0f00f0ff0f00f0ff0f00f0ff0f0ffffa0a000000000ffffa0a000000000feaafeaafeaafeaafc00fc00fc00fc00555555555555555555ff55ff55ff55ffaaaaaaaaaaaa0000aaaaaaaaaaaa000000000000ffffffff00000000ff00ff00ffffffff00000000eeeeeeee00000000f0f0f0f0f0f000000000000000000000
  | 2, 4 => 0xf0fffffffff00000f0fffffffffffaaffaaffaaffaaff80ff80ff80ff80ff00ff00ff00ff00fc00fc00fc00fc00ff00ff00ff00ff00ff00ff0000000000fffffffff0f0f0f0ff00ff00f000f000ffffffff00000000cccccccc00000000aaaaaaaaaaaaaaaaaaaaaaaa88888888ff0000ffff0000ffff0000ffff0000ff
  | 2, 5 => 0xffffffffffffffffcccc0000cccc0000ffff00ffffff00ffffff00ffffff00ffffffffffffffffff5500550055005500aaaaaaaaaaaa8888aaaaaaaaaaaa8888aaaa5555aaaa5555aaaa5555aaaa5555fafafafafafafafafaaafaaafaaafaaaa0a0a0a0a0a0a0a0a000a000a000a000ffffffff00000000ffffffff00ff00ff
  | 2, 6 => 0xffffffffffffffff0f0f0f0f0f0f0f0fffffffffffffffffdddddddddddddddddddddddddddddddddddddddddddddddd4444444444444444444444444444444433333333333333330000000000000000ffaaffaaffaaffaa0000000000000000ffffffffffffffffff0fff0fff0fff0faaaaaaaaaaaaaaaaa8a8a8a8a8a8a8a8
  | 2, 7 => 0xfcfcfcfcfcfcfcfc0000000000000000f0f0f0f0f0f0f0f0f000f00000000000fffffffffffffffffff0fff0fff0fff0ffffffffffffffffffff0000ffff0000ffff0000ffff0000cccc0000cccc0000ffffffffffffffff0f0f00000f0f0000ffffffffffffffff5555555555555555f0f0f0f0f0f0f000f0f0f0f0f0f0f000
  | 2, 8 => 0xf0fff0fff0fff0fff0fff0fff0fff0fffffffffff0000000fffffffff0000000f0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5f0f0f0f0f0f0f0f0f0fff0fff0fff0fffafafafafafafafa000000000000000000ff00ff00ff00ff0000000000000000ffffffff0000ccccffffffff0000ccccffffffffffffffffc0c0c0c0c0c0c0c0
  | 2, 9 => 0xffffffffffffffffaa88aa88aa88aa88ffffffffffffffffaaaaaaaaaaaaaaaaffffffff0a0a0a0affffffff0a0a0a0aaaaaaaaaaaaaaaaa8888888800000000f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0a8a8a8a8a8a8a8a80000000000000000ffffffffffffffff000000000000ffffffffffffffffffffffccccccffcccccc
  | 2, 10 => 0xf500f500f500f500f500f500f500f500ffffffffffffffff3300330033003300ccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000ccccffaaffaaaaaaaaaaff00ff000000000000f000f000f000f000f000f000f000f000000000000000000fff0fff0fff0fff000000000000000000f000f000f000f0
  | 2, 11 => 0xff0fff00ff0fff00ff0fff00ff0fff000000000f0fffff000000000f0fffffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cffffaaaaffffaaaa0000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f00000fc00f000fc00f000fc00f000fc00f000ff00ff0fff00ff0fff00ff0fff00ff0f
  | 2, 12 => 0x33333333333333333300330033003300ffffffffffffffffcc00cc00cc00cc00ffff0000fafa0000ffff0000fafa00000f0f0f0f0f0f0f0f0f000f000f000f00ffffffffffffffffaa000000aa0000000000000000000000fffffffff0f0f0f0ffffffffffffffff0000cccc0000ccccaaaaaaaaaaaaaaaaaa00aa0000000000
  | 2, 13 => 0xf0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c05555ffff5555ffff5555ffff5555ffffffff00ffffff00ff0000000000000000f0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0f5f5f5f5f5f5f5f55555555555555555fffff0f0f0f0f0f0fffff0f0f0f0f0f0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
  | 2, 14 => 0xccccccccccccccccfcfcfcfcfcfcfcfc00007777000077770000777700007777000000000000000033333333ffffffff00000000fcfcfcfc00000000fcfcfcfcffffffffffffffff8888888888888888050505050505050505050505050505050000000000000000aaaaaaaaaaaaaaaa00000000000000000033003300330033
  | 2, 15 => 0x55550000555500005555000055550000eaeaeaeaeaeaeaeac0c0c0c0c0c0c0c0ccccccccddddddddccccccccdddddddd000000000000000033ff33ff33ff33fffaaafaaafaaafaaaf000f000f000f000030303030f0f0f0f030303030f0f0f0f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5fccffccffccffccff0000000000000000
  | 3, 0 => 0xff00ffccff00ffccff00ffccff00ffccffffffff11111111ffffffff1111111111111111111111111111111111111111ffffffffffffffffffffff00ffffff0000ff00ff00ffffff00ff00ff00fffffffcccccccfcccccccfcccccccfcccccccfe00fe00fe00fe00fe00fe00fe00fe00ffff5555ffff5555ffff5555ffff5555
  | 3, 1 => 0xfff0ff00fff0ff00fff0ff00fff0ff0000005555000055550000555500005555ffffffff50505050ffffffff50505050f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0e0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c0ffffffffffffffff1111111111111111ffffffffffffffffa000a000a000a0000000000000000000fcfcfcfcfcfcfcfc
  | 3, 2 => 0xdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc0000ffaa0000ffaa0000ffaa0000ffaaffffffffffffffffff88ff88ff88ff88ffffffffffffffffff00ff0000000000aaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0af0fff0fff0fff0ff0000000000000000faaaaaaafaaaaaaafaaaaaaafaaaaaaaffffffffffff0000cccccccccccc0000
  | 3, 3 => 0xaaffaaffaaffaaff000000000000000000ff00f000ff00f000ff00f000ff00f0ecececececececececececececececec03030303030303030303030303030303ff00fa00ff00fa00ff00fa00ff00fa00ff00ffff00000000ff00ffff00000000fcccfcccfcccfcccfcccfcccfcccfcccffffffffffffffffff000000ff000000
  | 3, 4 => 0xa0a0a0a0a0a0a0a0000000000000000000000000000000003333333333333333ffff0000ffff0f0fffff0000ffff0f0fff00ff00ff00ff00ff33ff33ff33ff3300ff00ff0fff0fff00ff00ff0fff0fffffff0000ffaa0000ffff0000ffaa0000ff00ff00ff00ffffff00ff00ff00ffff0f0f0f0f0f0f00000f0f0f0f0f0f0000
  | 3, 5 => 0xffff0000fff00000ffff0000fff00000ffffffffffffffff0f000f000f000f000000000000000000f0f0f0f0f0f0f0f0ffffaa00ffffaa00ffffaa00ffffaa00fffcfffcfffcfffcffccffccffccffcc0000fcfc0000fcfc0000fcfc0000fcfcffffffffffffffffffccffccff00ff0007070707070707070707070707070707
  | 3, 6 => 0xffffffffffffffff000f000f000f000f00003333000033330000333300003333ffff0000ffff0000fcfc0000fcfc0000ffffffffffffffffff00ff00cc00cc00ccccffff00000000ccccffff00000000ffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000f0f0f0f0f0f0f0f0c0c00000c0c00000
  | 3, 7 => 0x3030303030303030fffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffffeecceecceecceeccfafafafafafafafafa00fa00fa00fa00ffff0000ffff0000ffff0000f0f00000ff00ff00ff00f000ff00ff00ff00f000ffffffffffffffffcfcfcfcfcfcfcfcfff0aff0aff0aff0aff0aff0aff0aff0a
  | 3, 8 => 0xf5f5f5f5f5f5f5f5000000000000000000fc00fc00fc00fc00fc00fc00fc00fcff00ff00fc00fc00ff00ff00fc00fc00ff00f000f000f000ff00f000f000f000000055550000ffff000055550000ffffffee0000ffee0000ffee0000ffee0000cfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0fffffffffffffffffeeeeeeeeeeeeeeee
  | 3, 9 => 0x555555550000000055555555000000000f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5fffffffffffffffffff00aa00ff00aa00ffffffff000f000fffffffff000f000f00000000000000003333ffff3333fffff0f0f0f0f0f0f0f0c000c000c000c000ffffffccffffffccffffffccffffffccfffc0000fffc0000fffc0000fffc0000
  | 3, 10 => 0xffffffffffffffff00000000ff00ff00ffff0055ffff0055ffff0055ffff00550303ffff0303ffff0303ffff0303ffff0000000000000000ffffaaaaffffaaaafcfcccccfcfcccccfcfcccccfcfccccc000000000000000000ff00ffffffffffaaaa8888aaaa8888aaaa8888aaaa8888ffffffff55555555ffffffff55555555
  | 3, 11 => 0xf0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0ffffffff03030303ffffffff03030303eeeeeeeeeeeeeeeeccccccccccccccccff00ff00ff00ff00aa00aa00aa00aa00ffffffffffffffffffccffcccccccccc00000000000000002222222222222222ffffffffa0a00000ffffffffa0a00000ffffffffaa000000ffffffffaa000000
  | 3, 12 => 0xffffffffffffffffffffffffff00ff008888ffff8888ffff8888ffff8888ffff0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0af0f0f0f0f0f0f0f0505050505050505000000000000000007777777777777777f0f0f0f0f0f0f0f080808080808080808c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8cff55ff55ff55ff55ff55ff55ff55ff55
  | 3, 13 => 0xffffffffaaaaaaaa00000000fff0fff000000000fff0fff0fffff000fffff000fffff000fffff000afafafaf00000000afafafaf00000000f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0ffffaaaaffff8888ffffaaaaffff8888ff00ff55ff00ff55ff00ff55ff00ff550000ff000000ff000000ff000000ff00
  | 3, 14 => 0xf0f00000f0f00000f0f00000f0f0000000000000000ffaaffaaffaaffaafaf0faf0faf0faf0aa00aa00aa00aa00fcfcf0f0fcfcf0f0cccc0000cccc0000fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0ffffffffaaaaaaaaff00ff00aa00aa0000ff00aa00ff00aa00ff00aa00ff00aaff00ff00ff00ff00ff00aa00ff00aa00
  | 3, 15 => 0xf8f8f8f8f8f8f8f88888888888888888fffffffff0f0c0c0fffffffff0f0c0c0ffffffffffffffff0a0a0a0a0a0a0a0affffffffffffffff0f0f0f0f00000000f0f0fffff0f0ffff0000000000000000ffffffffff000000ffffffffff000000ffffffffffffffffffc0ffc0ffc0ffc0ffffffffaaaa8888ffffffffaaaa8888
  | 4, 0 => 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa00ffffffffffffffffff00ff00aa00aa00ffffffffffffffff0505050505050505333322223333222233332222333322220000fff00000fff00000fff00000fff00000ffff0000f0f00000ffff0000f0f0ffffffffffffffffffcc0000ffcc000003030303030303033333333333333333
  | 4, 1 => 0xa0a0a0a0a0a0a0a08080808080808080fffffffffffffffff0000000f0000000fff0f0f0fff0f0f0fff0f0f0fff0f0f0ffffff00ffff0000ffffff00ffff0000ffffffffffffffffff00f000ff00f000ffffffff33330000ffffffff33330000ffff0303ffff0303ffff0303ffff0303ff00ee00ff00ee00ff00ee00ff00ee00
  | 4, 2 => 0xcccccccccccccccceeeeeeeeeeeeeeee33223322332233223322332233223322aaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8afafafafafafafafafafafafafafafaf0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0accffccffccffccffccffccffccffccff00cc00cc00cc00cc00cc00cc00cc00ccfffffffff0f0f0f0ccccccccc0c0c0c0
  | 4, 3 => 0xffffffffffffffffffccff00ffccff00ffffaaaaffffaaaaff00aa00ff00aa00ffffffffffffffffcccccccc00000000ffffffff00ff0000ffffffff00ff0000ffffffffffffffffffffffffccccccccffffffffffffffffffffccccffffccccffffffffffffffffff00cc00ff00cc00f8f8f8f8f8f8f8f80000000000000000
  | 4, 4 => 0xf0f0f0f000000000f0f0f0ffff00000f0f00000fff00000f0f00000afafafafafafafaf0f0f0f0f0f0f0f0f11111111111111113333333333333333ff00fc00ff00fc00ff00fc00ff00fc00f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0fffff0f0fffff0f0ccccc0c0ccccc0c08f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f
  | 4, 5 => 0xfffa0000fffa0000fffa0000fffa0000ffffffffffffffff000000000f0f0f0ff0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0a0affff0a0affff0a0affff0a0affffffffffffffff5050505050505050ff00ff00ff00ff00fff0fff0fff0fff0ffffffffffffffff4444444444444444ffff0000fcfc0000ffff0000fcfc0000
  | 4, 6 => 0xaa00aa00aa00aaffffffffffffffffff55ff55ff55ff5500330033003300330033003300330033fafafafafafafafac8c8c8c8c8c8c8c800ff00ff00ff00ff00cc00cc00cc00ccffffffffffffffff5555000055550000000000000000000055ff55ff55ff55ffaaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a8
  | 4, 7 => 0xffff0f0fffff0f0fffff0f0fffff0f0f0f0f00000f0f00000f0f00000f0f000000f000f000f000f00000000000000000f5f5f5f500000000f5f5f5f500000000ccffccffccffccffccccccccccccccccffffffffffffffff555555550000000000ff00ff00f000f000ff00ff00f000f0fffff0f0ffff0000fffff0f0ffff0000
  | 4, 8 => 0x770077007700770077007700770077000000ff000000ff000000ff000000fff0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0ffff000fffff000fffff000fffff000f55ff55ff55ff55ff55ff55ff55ff55ffffffffffffffffff0000ff000000ff00ffffffffffffffffff00ff00f000f000fffffffffafa0000fffffffffafa0000
  | 4, 9 => 0xeeeeeeeeaaaaaaaacccccccc0000000000000000555555550000000055555555afafafafafafafaf000000000000000000000000ffaaffaa00000000ffaaffaaffffffff00005555ffffffff00005555ccccddddccccddddccccddddccccddddf5f50000f5f50000f5f50000f5f500000000000000000000fff0fff0fff0fff0
  | 4, 10 => 0xff00ff00ff00ff00ff00f000ff00f0005f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5faaaaffffaaaaffffaaaaffffaaaaffff0000aaaa0000aaaa0000aaaa0000aaaaffffffffffffffffffaaffaaffaaffaa000000005555ffff000000005555fffffffffffffffffffff0c0f0c0f0c0f0c0ffaaaaaaffaaaaaaff000000ff000000
  | 4, 11 => 0xffffffffffffffff0055005500550055fefe0000fefe0000fefe0000fefe0000fcf00000fcf00000fcf00000fcf00000fcfcfcfcfcfcfcfcfc00fc00fc00fc00ff00ff00ff00ff00ffaaffaaffaaffaa000000003f3f3f3f000000003f3f3f3faaaaffff0000ffffaaaaffff0000ffffffffaaaaffffaaaacccc8888cccc8888
  | 4, 12 => 0xfffffffffffffffffa00fa00fa00fa00fcfc0000f0f00000fcfc0000f0f00000000f000f000f000f000f000f000f000f00000000777777770000000077777777ccccccccccccccccccffccffccffccffffffffff00cc00ccffffffff00cc00ccffffffffffffffff00cc00cc00cc00ccffffffffffffffff00000000cccccccc
  | 4, 13 => 0xfafaaaaafafaaaaafafaaaaafafaaaaaf0a0a0a0f0a0a0a0f0a0a0a0f0a0a0a00000000000000000fafafafafafafafaf0f0f0f0f0f0f0f0f0000000f0000000ffffffffffffffff5f5f5f5f5f5f5f5feeaaeeaaeeaaeeaacc00cc00cc00cc00f0a0f0a0f0a0f0a00000000000000000f0f0f0f0f0f0f0f0c0c0c0c000000000
  | 4, 14 => 0xffff00ffffff0000ffff00ffffff00000000000000000000a0a0a0a0a0a0a0a0ff00a000ff00a000ff00a000ff00a000f0f0a0a0f0f0a0a00000000000000000ffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f000000000f0f0f0f00000000aaaaaaaaaaaaaaaaaa000000aa000000000000000000000000ffffff00ffffff
  | 4, 15 => 0xffffffffffffffff0000555500005555fffffffffffffffffcccfcccfcccfcccff00ff00ff00aa00ff00ff00ff00aa00ff0fff0fff0fff0fff0fff0fff0fff0f0f000f000f000f000f000f000f000f00ffffffff00000000fcfcfcfc00000000ffffffff00000f0fffffffff00000f0fffffffffffffffff00000f0f00000f0f
  | 5, 0 => 0xff00ff00ff000000ff00ff00ff0000ffffffffffffffffee00ee00ee00ee0033333333222222223333333322222222ccddccddccddccddccddccddccddccddaaaaaaaaaaaaaaaa8080808080808080aaaaaaaaaaaaaaaaa000a000a000a000f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f550505050505050505050505050505050
  | 5, 1 => 0x55555555555555557777777777777777fff0fff0f0f0f0f0fff0fff0f0f0f0f0aaaaaaaaaaaaaaaa880088008800880054545454545454545454545454545454ffffffffffffffff0000000055555555ff00ff00ff00ff00ff00ff00ff00000000000000ffffaaaa00000000ffffaaaaffff00ccffff00ccffff00ccffff00cc
  | 5, 2 => 0xff00ff00ff00ff00f000f000f000f000aaaaffffaaaaffff0000000000000000ffffffffffffffffff00ff00ff000000f0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fc00000000333333330000000033333333ff00ff00ff00cc00ff00ff00ff00cc00f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c000000000000000003f3f3f3f3f3f3f3f
  | 5, 3 => 0xff00ff00fa00fa00ff00ff00fa00fa00ffffffff00550055ffffffff00550055000fffff000fffff000fffff000ffffffffffffff000f000fffffffff000f0000000000000ff00ff0000000000ff00fffffffffffffffffffc00fc00fc00fc00ababababababababababababababababffffa0a0ffffa0a0ffffa0a0ffffa0a0
  | 5, 4 => 0xffffffffaaaa00000000000000000000ffffffffffffffff0303030303030303ffffffff00ff00ff0000000000000000ffffffffffffffff0c0c0c0c0c0c0c0cffffffffffffffffffffffff00000000eeeeaaaaeeeeaaaacccc0000cccc0000ff33ff33ff33ff33ff00ff00ff00ff0000000000eeeeeeee00000000eeeeeeee
  | 5, 5 => 0xaaaaaaaaa8a8a8a8aaaaaaaaa8a8a8a803ff03ff03ff03ff03ff03ff03ff03ff88ff88ff88ff88ff88ff88ff88ff88ff00ff55ff00ff55ff00ff55ff00ff55ffff00ff00ff00ff00ff00ff00f000f000ffffffff00ff00ffffffffff00ff00ff00ff00ff0000000000ff00ff00000000ff00f000ff000000ff00f000ff000000
  | 5, 6 => 0xff03ff03ff03ff03ff03ff03ff03ff030000000000000000ffffffffffff0000faaafaaafaaafaaafaaafaaafaaafaaa0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0af0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfc0000000000000000eeeeeeeeeeeeeeeefffffffffffffffffcfcfcfcfcfcfcfca8a8a8a8a8a8a8a88888888888888888
  | 5, 7 => 0xf0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f500000000fffff0f000000000fffff0f0f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a00000000000000000fffff0f0fffff0f00f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3f00aa00aa00aa00aa00aa00aa00aa00aaff00ff00ff0fff0fff00ff00ff0fff0f57575757575757575757575757575757
  | 5, 8 => 0xf0f0f0f0f0f0f0f0f0f00000f0f00000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0fafafafaaaaaaaaafafafafaaaaaaaaaa000a000a000a000a000a000a000a000aaaaaaaaaaaaaaaa8888000088880000ffaaffaaffaaffaacc88cc88cc88cc88f0f0f0f0f0f0f0f0a000a000a000a000000000000000ffff000000000000ffff
  | 5, 9 => 0xfafafafaf0f0f0f0fafafafaf0f0f0f000000000000000000000ffff0000ffffffffffffeeeeeeeeffffffffeeeeeeeeeeeecccceeeecccceeeecccceeeeccccfffcfffcfffcfffcfffcfffcfffcfffceeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaae0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0eecceecceecceecceecceecceecceecc
  | 5, 10 => 0xffffccccccccccccffffcccccccccccceaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0ffffffffffffffff00ff00ff00ff00fff0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0ffccffccff00ff00ffccffccff00ff00ffffffffffffffff0000ffff0000ffff00000000000000005555555555555555
  | 5, 11 => 0xffeeffeeffeeffeeffeeffeeffeeffee00000000ffff000000000000ffff000000000000000000000f0f0f0f0f0f0f0feeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaffccccccffccccccffccccccffccccccffffffaaffffffaaffffffaaffffffaaffffffffffffffffffffaaaaffffaaaa00000000aaaaaaaa00000000aaaaaaaa
  | 5, 12 => 0xffffffffffccffccffffffffffccffccffff0000ffff0000f0f00000f0f00000000000000000000000000000ffffffff22222222222222222222222222222222fffffffffff0fff0fffffffffff0fff033330000333300003333000033330000ffff0000ff000000ffff0000ff000000f0f0f0f0f0f0f0f0f0f0f0f000000000
  | 5, 13 => 0xfefefefefefefefefefefefefefefefeffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffffffffaa00aa00ffffffffaa00aa00fffffffffffffffffafafafafafafafaf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaaaaaa0000aaaa0000ffffffffffffffffffff000000000000eeee0000eeee0000eeee0000eeee0000
  | 5, 14 => 0xfffffcfcfffffcfcfffffcfcfffffcfcaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0a0a00000a0a00000a0a00000a0a00000ee00ee00ee00ee00ee00ee00ee00ee00ffffffffffffccccffffffffffffccccffffffffffffaaaaffffffffffffaaaaffff0000cccc0000ffff0000cccc0000fffffffffffffffffffffffff0f0f0f0
  | 5, 15 => 0xfafa0000fafa0000fafa0000fafa0000f0000000f0000000f0000000f0000000ffffffffffaaffaaffffffffffaaffaafffffffffafafafafffffffffafafafaff00ff00aa00aa00ff00ff00aa00aa00ffff0000ffff0000ffff00000000000033333333000000003333333300000000ffaaffaaaaaaaaaaffaaffaaaaaaaaaa
  | 6, 0 => 0xffffc0c0ffffc0c0ffffc0c0ffffc0c0eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaafffffafafffffafafffffafafffffafaffffffffcc00cc00ffffffffcc00cc00ffffffffffffffffffffffffaaaaaaaafafaf0f0fafaf0f0fafaf0f0fafaf0f0aaaaaaaaaaaaaaaaaaaaaaaa00000000fffffffffffffffff0f00000f0f00000
  | 6, 1 => 0xffffffffffffffffaaaaaaaa0000000033003300330033003300330033003300fffffff0fffffff0fffffff0fffffff0ffccff00ffccff00ffccff00ffccff00fa00fa00fa00fa00fa00fa00fa00fa0000000000f0f0f0f000000000f0f0f0f0ff00ff00cc00cc00ff00ff00cc00cc00ffffffffffffff00ffffffffffffff00
  | 6, 2 => 0xffffcc00ffffcc00ffffcc00ffffcc00fffffffffffffffffffff0f0fffff0f0fff0fff0ff00ff00fff0fff0ff00ff00ffff0000ffff0000aaaa0000aaaa0000ffffff00ff00ff00ffffff00ff00ff00eeeeeeeecccccccceeeeeeeecccccccc30303030303030303030303030303030ffffccccffff0000ffffccccffff0000
  | 6, 3 => 0xcccccccc00000000ccccccccfaf0faf0faf0faf0faf0faf0faf0faf0fffffffffffffffff0f0f0f000000000aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ffffffffffffffffffffffffffff000000000000ff00ff0000000000ff00ff00ffffeeeeffffeeeeffffeeeeffffeeeeaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0
  | 6, 4 => 0xffcc0000ffcc0000ffcc0000ffcc0000fffafffafffafffafffafffafffafffaffffffffa0a0a0a0ffffffffa0a0a0a0ffffffffffffffffa0a0a0a0a0a0a0a0ffccffccccccccccffccffccccccccccffffffffcccc0000ffffffffcccc0000aa000000aa000000aa000000aa000000fffffffffcfcfcfcfffffffffcfcfcfc
  | 6, 5 => 0xffffffffffffffffaaaa0000aaaa0000fffffffffffff0f0fffffffffffff0f0aaaaaaaaaa00aa00aaaaaaaaaa00aa00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x240702004401c0601404400c02004004
  | 5, 0, 0 => 0x500b0400008940d03c100002250340f0140408540d0501c08000507c140081e0014140741c010005034080100006d41402c100101a50340f040040694190600501000505c160540400141404c050481150340c0400400140f014040000e50340c0200400140b014040000a5
  | 5, 0, 1 => 0x34180b80800142d04c2c0100050ac180200400141402c040002a50340c0140408540d030080002250340f010000a941404c050a42850341809c0400142605002078005050100100003940b03c04000255034100100002942403c050100050340c0200406940d03004000235
  | 5, 0, 2 => 0x340f100040014060600501000500c020fc0400143e050020f40050f0130ec0400142d0083a0e40050e0020dc0400140d0c805010215050360400400140d0d410010005024070d00501140d01c08010335034320700400140d06031010005034140c0040014140bc05010005
  | 5, 0, 3 => 0xf05101404001450060080100050344f0140400144e03c05010005024180200400140d0504d0804c503c100100012d41404c0512849502c0f0400400140d120080100050500b11c0400140d03c46010005034451100400141410c2c0100050340c1080400140b04004000415
  | 5, 0, 4 => 0x15c131100400140d030050804c5034140402000141414c10010005034560200400140c138080100050f0020ec5500140d03c0801000502c0f0140406941d0c805010005030080100012d45403c050100050340c0202000145303008010005034520400400143c00831010005
  | 5, 0, 5 => 0x168140080100140b03c05000225050590400400145802c05010005
  | 6, 0, 0 => 0x50021a0080100060341419c0400066615c14008080100060506500808010006034141900518c2160506014c050104c60341404c40010006034140146200061603413014040004160506013808010006050020140417c2861780d060080100060f05d014040005c60345204c0501000605002108040004b60505b00808010006
  | 6, 0, 1 => 0x34141440501000605002014120447060346f1b80400061603414008080a4006050530d04d0100060b4020b0040006d61b06b00805010006034140400400066605060014041304b6034130400400041603414060080101a60000d030080100050346a0080801000615c0211039010006050020144a12469603414180050804c6
  | 6, 0, 2 => 0x34140082e020006034480d005010006034141d4080100061d014008051cc00603414054200007160ac140080801000603414010001c86160341404c460100060505305404000716050021384201000603414008040682360341404c470100060346003008010006034140d04d0800060341404c4d0100060346b00808010006
  | 6, 0, 3 => 0x34141f4050100060346f014040007c6034140600501021603414060080002260341410c05010006050021ec0801000605060138050104c60505304c0501000615c02010001e861607c1404c0501000603414008040002a60347904c051e00060b4340082c010006034140083101000605077014040006161d81400808010286
  | 6, 0, 4 => 0x1783c04c050100060501302c1001000605013014040004b603414008050108560084e20c040002560341303c1001000603414020042100060346020c08010006034141800801082603414008810100060340c0d00400025600808010001044b60341420010010006034141fc080100060341404c050800061f8020ec04000616
  | 6, 0, 5 => 0x3460030050104c603414180100100060505904c05010006034140100008c906034140140423c6160241404c050100060f814008052380060346a008051cc0060348d04c050100060341404c8c01000603414180080100060341404c8b0108a60341400800088236034140200400089603402020040008860341421c05010866
  | 6, 0, 6 => 0x34140083b1540060342d0080801000603403008080100060340220c420100060341404c052604960341825c040007160b4960b004000616008830140400095603414008042506160080b03c0501000624c020ec04000616024340600501000603418020040003362481402c0501000605013040040004b60349104c05010006
  | 6, 0, 7 => 0x34141fc050104c603414020040009c60340c054040007160341426c0801000605002020040009560341402004068906050130144a01000603414008420100060506c0084201000605013138050100060f0340083b0100060340c0d04d0100060341400808068226034140081e26800603414014042646160084e02004000416
  | 6, 0, 8 => 0x340c0d0050800060340c04c050100060b40228c0400061615c021100406861603402274a2284616034142801501000603414180050104c614c0c0d0050100060341421c0801000603414008040009f60349e030050100060341404c04068256024070080501061605002018050100060346020c050104c60341327405010006
  | 6, 0, 9 => 0x50022a404000616034142a0040002560341401404084906034140200008890603034014040004b6050960b0040006d60341400805084226034141904218c00615c021100400071629c021100400061605002014290a0a6603414008a501000603414180080104c603414008a401000603414014040686660341301404068416
  | 6, 0, 10 => 0x340c01404000b56034140084001000603414014041309c6050b405c1501000603414054042cc0060340c01404000b262c4020ec040006160341404c000882560341401404000b062bc0201429000616034142b8150100060341404c052b4006034142b0052ac0060340205808010006034aa03c050100061501404c05010006
  | 6, 0, 11 => 0x3034138050100060341404cb9288006034141800400023615c44010002406160341401400088666034130140008841603414008052e0496034751100400071605002014290a070603402020040004160343403c0501000615c02110000886160341402004000b7603414020042d80060341320c05010006034a801404000416
  | 6, 0, 12 => 0x34141342020861603414060420100060341400801020006034023004401000603414008bf00022603414008be0100060341404c08010006034142f4040006160501302c050101a60341404c670100062f00220c050100060341303c050101a60b4020b0040007060340204004000416034142ec05010006034142e8a2284616
  | 6, 0, 13 => 0x82c0100031c61603414318040002560347906008010006050a80740501000603402314ad0cc61603414180080101a6034c404c050103362f01400808010006034141140501000605013014040684b630c1404c2c0100060341404c050101160346b00805010216034142d0150101a60500201404308616034c106005010006
  | 6, 0, 14 => 0x340203c100100060340b03c0501000600883020040004b60f81404c05048006034ca008080100060501302c050002260505300808010006034142a00508000632457008440100060341303c05000226050020144a0108660345804c0501000607c140080801000603479008081e0006034c8014040004160341425808010006
  | 6, 0, 15 => 0x1783c00808010006034140080534021605002020040004b60f0020ec04000706034142d01500022603414008420101a60341404c05010a16034141fc05010216050a8014040004b60341433c080100060500202c1001000603414008080800060341404cce010006034143344d0100060341433008010006034cb00837010006
  | 6, 1, 0 => 0x3402014d40006160340c0d0050100060341402004000d3602414008080100060f0020ec040005c60341418005010216034141800800022605002040040004b634818014040005c6008170580501000630c140083a0e40060b4020b03901000603414008d101000605013014000884b615c7511004000616050020ec29000616
  | 6, 1, 1 => 0x34143348b0108a605013014040000e63681401404000666034143640501000605002360040006160340c014d701000614014008080100060084e20c0801000603414008082604960f05d0ec0400061603413014040000a603418020040004160340c0d008010006034d604c44010006008d5110040006160084e20c05010006
  | 6, 1, 2 => 0x500b03c050100060500b014100100060340f01410010006034141080400090603414008420102160340227408010006370021380501000603414008050804c607c14008051cc006034870ec04000616050020204a010006034140084200022605002138080100060b4020e804000616034020100008c4160341404c04000db6
  | 6, 1, 3 => 0x34140080839000603402020040684160340c0080801000603414008e3010006034350540400071603414008053884960341402004068b76034141800513022603414174e10100060981400808010006034023800400061637c02014040006160f0020ec39010006050de0ec040006160341400805010dd60ac8701404000616
  | 6, 1, 4 => 0x503604c0501000605018020040004b60341404c100101a60343504c0501000605002138e90100060341421ce8010006050d239c04000716034143980801000603414008e101000603434014040001b624c1404c050100060b4020ec040006160341404c050101a603402394080100060d835054040006160503605404000716
  | 6, 1, 5 => 0x3414040042ac00603414054043b80060340220ced0100060340220c08010006034142e8080100060346b00842010006034143b005010a1603414008040842560341417408010006034142a005010826034af04c05010006034a80c8050100061b00220c0501000603414008082b4006034143ac0400071603402014043a8616
  | 6, 1, 6 => 0x341404c0501021603414008053904c60b4020b0040686160340801000240416034023c0050100060000b03c050100052bc96014040006160341404c0500022603414008080100060506c00808010006034143bc08010006034020140408441603402020000884161388306005010006034142a005010006050020100008c4b6
  | 6, 1, 7 => 0x3414008f5000616034143d005010006050020144a1247060b4020b0040007163cc021100400061603414010000946660341404c10000226034dc008080100060341301000094416034ac03c050100060504e060080100060340c014080100060341418005010f26034143c4050100061d01404c050100060341811008010006
  | 6, 1, 8 => 0x34143ec080100060340f014040004c6034143e80501000603414008043e46160500213804000236034143e0050100060340501000198416034142d04d010006034c400808010336034f7060080100060b4021a0040006160340202004000f66034141080421000615c34008440100060341402c1001000605002020040684b6
  | 6, 1, 9 => 0xf814008080480060346a04c05010006034143ac040010060f002010003fc6160b4020b0000886160341301404000fe60341404cc5010006050de01404000fd6050131a00501000615c1404c05010006034143f0050100060084e20c050101a60341433408010006034141900818c0060340c0d0050101a60341418042010006
  | 6, 1, 10 => 0x5002014040844b605002020000884b6034140080541c61605002138080101a6034144180501000615c02110040010560341404c050110460341404c050a40060341400808010a1603414008050110360b42c010002406160341401c08010006034143180501000603414009020100060502404c050100060501301404001016
  | 6, 1, 11 => 0x34144341501000605036054040010b60ac1404c0501000605008010002404b6034340603b010006050020150c00061603435054040010b603414348100100060501302c040002560350a060050100060341303c04000256034140540400109603414008080110360f0020ec0406861603414009080100060341404c3b010006
  | 6, 1, 12 => 0x500b01404000666035120080801000604c0b0140400041603405010004446160084e20c0500022624c14008050108660340f014040006661d81404c0501028603483060080100060ac3406005010006034142d004001106034b4058150100060f0020ec040007160340c0d00500022603414008050110f64380201404000616
  | 6, 1, 13 => 0x34070d00501033604c05010001044b60341445410010006034b4054040004160340220c0400023603475110040010560341404c040002a6035140080801000603414060080100060f0023040501000613883014040009060340c0200400061644c143480801000605013010000944b6050960ec040006160341403c10010006
  | 6, 1, 14 => 0x341401c050104c60504e020040009060f0020ec000886160341400804000236034141fcbe0100063242d0082c01000603460020040004163681404c050100060341400805011176050021380501021605002138080002260500205c08010006034af00805010866034142e804458006034140601001000605005010001984b6
  | 6, 1, 15 => 0x4780211004000616034144740501000603414180050111c60342d04c0501000604c0b03c05010006050020142946c616034142a0050101a605002020040011a603414334150100060340220c080101a605002064050100060340c014040004c605002015190108660f0020ec040011860f03b010002406160349101404000666
  | 6, 2, 0 => 0x1402c100100050500201404489216035200140400061604c0f014040004b60000d03c10010005034141800413025603414008100101a6034020100047c6160349b02004000416050960b00400071624c14008080100060341404c0506822603414008080101a60340c2d00501000603402108040004160e01400808010006
  | 6, 2, 1 => 0x3243c0083b010006050b4054040004b615c021100400070603414494044580060341403008010006034142a01c010006034144900801000603460014041304160506014c08010006034140081c0100060500248c2c010006034af00808010006024870140400061605036008080100061ac02138050100060343500808010006
  | 6, 2, 2 => 0x8440100049c616034142a0050102160341449805010006034140080501021603414008080002260506c00805010216168140083f0100060348302004000906034140400418c00605060020040004b6034142a005000226348180ec040006160340220c050102160340220c0800022603414008c50108660341418008080006
  | 6, 2, 3 => 0x3414009080101a6034140081e2880060341404c040002560084e01404000886034140092a0112960341406004000236034180203701000603414040040009061804e20c050100064a01400808010006034141804d0104c61d01400808010006034140200400090603414008080102160341400810000226034140083d010006
  | 6, 2, 4 => 0x3414008e801000603402014044ac616
  | 7, 0, 0 => 0xd050050100019980d050e60d005010007034140f00202004001c00034130140400041603414014044bc00241c0d0511504c05010007050021a0050101a185c0d050022b400094617034020140400041171c5705002014040686170352e0140400089185c0d05002014040692d7024020600501000185c0d050600140413061700057008440100018580d05002014044b0617
  | 7, 0, 1 => 0x346a008050101a185c0d050ba010000946170f80d0500202004001c0d05002015354d061703414008150100042dc0d050050100024133724c14008c501000185c0d008050100010532703414008151cc04001c0d05002010003fc617034144c40201404001c0d050020143901130703414008c50101a185c0d0505d010000946170341404c1801404001c0d0508701439010007
  | 7, 0, 2 => 0x345d0140400041185c0d0300213404000617034140093801000185c14008052604912c617050021a005010001c5c1400805010004dc4b7034140d002014ad001c0d31087014040cc61703402014ad00041185c57050020140400071705034060050100012dc0d05002015360101a70341404c0501000209c0d05005000222406170340220c0400025185c0d0511505400088617
  | 7, 0, 3 => 0x34140080450000095c0d050ba014040013f703414008054f804001c740500501000240617034144f40202004001c0d0500213404000707324930500201404001c0d4f002014044ec0070341400804000254e9c2d008050b00400061703414008054e41a089c0d050340080008825703414008c5010001c5c0d050341740501000703414008050a41a185c0d0080008825104617
  | 7, 0, 4 => 0x351200805010002c9d460500201404000617034140094501000185c14008050100012ca67034340088301404001c0d050020ec040686170341400944010002c9c0d3101400808010007034140080400025185c0d0500201404069437034140140406890509d410080501000104617034140d0ba01404001c0d0500201404130497034ba0140400041185c0d1a80201404000717
  | 7, 0, 5 => 0x3240d0d40201404001c2b0500201404068617034340088302004001c0d0500201473000497034340080500022105cc3050020b0040006d703414008050a4001c5c0d05002014e20100070341451c04000901c5c0d050050e40008890705002014040008612dc0d0500501139068907034140d00400025241c0d0500205404068717034040002524041185c0d0500202004000227
  | 7, 0, 6 => 0x341425805010001c1c141b03400805010007034022e4a200041185cc90503600805010007034140080501000531c0d0500252c04000617034143bc3401404001c0d0507501404068617034020140400041185c0d050022e4a20013f705002014080100012dc0d0501801404000b27034020140450000105c0d05002014042854a7034140080501000525c0d0514800805010007
  | 7, 0, 7 => 0x3479008051e0001c1c0d0509e008050101a7034140080501000545c0d0d005010002404170341404c0511004001cc9034af00805010007034140080501000541c0d05002014040014f703414008080114e001c0d0501801404000b570089d014040004b185c0d0506400842010007034140d0022e4a2001c0d0500213404001327034140083b010001c5d4d0500201000094617
  | 7, 0, 8 => 0x34340600511004001c2b050020b0040006170505300805010001c1c14008040682512c617034020155500154185c2b0500201404000717034140d0023b404001c0d0503400808010007050021a00500022185c0d008080100010461714c0c0080501000185c570500201400088617034140095301404001c1f05002014040007070341451c0400152185c0d050020e404000257
  | 7, 0, 9 => 0x34140095a01000185c0d0515901404000617050341381801404001c570500501000240617034f70600400025185c0d05002014040690b70341404c0201404069c0d030020142000061703414008051cc04069c0d0500230405010007034145600501000185c0d050750140400071703414008c500022185c0d0515701404068617034140080500022559c0d05002014040011c7
  | 7, 0, 10 => 0x1404c0b0140400180d0500201404001607050020149812849185c0d050050100057c617034140080535c04001c1400805010005786170000d04c0f0140400180d008050e404000417034f701404000d3185c0d3703400805010007050680140400090185c7605002014040a0717034140095d0015c185c0d05002014200007070341421c050100056dc0d3100201033094617
  | 7, 0, 11 => 0x3414008040004c095c0d1a80501000240617034141906300025185c0d008050100010561705034008050101a12dcc3050340082c010007034f70501301404001c02014040684112c61730c020b00400041185c0c008050100012c6170341400805010004a5c14008040002512c717034140540418c001c5c0d050021b804000617034143140400090185c0d0507f01404068617
  | 7, 0, 12 => 0x34f70d01801404001c0d0500201400089437034140140008890509c0d0500213404000617035650080501000185c0d050340080400164703414008050100058dc0d1e4140080801000703414008d702004001c5e05002014290006170505300805010004c9c0d0500201404001097050020142900028185c5e0f002014040007070343400805010003d9d620341400805010007
  | 7, 0, 13 => 0x341400805080004c9c140d802014040010b7034140081e01404001c0d00818014040005c70341404c0505404001c0d05168054040006173240d0511505404001c0d0500201400089677034140080445800095c0d05002014045981a70341400808010004a5c0d0500222c04228707034140083b00022185c0d0d402014040010b7034c40d002014040cdc0d0500230005010007
  | 7, 0, 14 => 0x34140d0fb01404001c0d050020101a4dc2571783c0080501000171c0d05002014045a81a700805010001044b1c5c0d5a4021100400061705002014040004b171c0d050ac04c05010007324740500201404001c00034142d015010006034e60600501000185c0d05002434050100070341400815000221c5c0d0507f01404000717034140088c010001c1c0d050050a400240617
  | 7, 0, 15 => 0x34140083b01000461c2b05002014000886170341401404000905b5c0d0503b01000240617034025b0040016b185c3e03414008051cc007034b40081601404001c3e0500204800094617050021380502004001c0d0500501000241437034141903401463001c0d0080501000130417034640146300041185c0005013014040004b60341418005010821c5c090500201404000707
  | 7, 1, 0 => 0x50020140400174185c0d05002014045cc1a7034020140445800105c0d050020108a5c86170f0020143b01000185c0d050b4008040002570341405404000901c5c0d0507501400088617034140080400171095c14008050100012d3270341400805010005c1c0d0500207808010007034140080400025509c0d050025bc040006173240d0080400025105c0d31002014045b8617
  | 7, 1, 1 => 0x341400805010b5069c0d050a80080501000705002014ad0004b185c2b0500501000240617034140097701404001c0d00805010005d8617034140084d0e404001c760500201428088617034142780201400089c0d05002010a10946170341400805010005d5c0d05002010004e425703414008050101a2c9c0d050130140418c007034142580501000185c000341418008010006
  | 7, 1, 2 => 0x34023380400041185c0d00805010005c441703414008040002556dc0d008050100010542703414008055ec04001c5e0f05d0140400061703414008040017a185c0d05013014040004c70341400805260491c1c14008000882512c6170f8140d00201412001c14174050100012c617034140080400179185c3e008050480010461744c0d0501301404001c0d0500501000241787
  | 7, 1, 3 => 0x341401c3401404001c0d05002014042853f700883014040004b185c0d05002014000890b703414008050117e001c0d0501300805000227034ca0080501000185c142e8050100012c6171d814014040a090185c0d050020157d000617034b40080501000105c0d0500201473000227034142780501000241c0d05034008ce010007034142780201404085c0d05002014040017c7
  | 7, 1, 4 => 0x3414454150100042dc0d050020144961461703414258050e404001c140d002138050101a7035840088301404001c0d050050100060c617034140098201400185c14010000949012c617034140d0023a404001c0d0518101404000617034140d00201404285c0d00805010a1104617034020140400139105c0d0b4020140406861703580008050117f185c0d05002014045384c7
  | 7, 1, 5 => 0x5002014045000012dcc9050021a00501000730c142582c01000185c0d00805010001055b71d80d0501301404001c0d0506001482088617050020144a010001c1c0d05005010002410b7035870140400041185c140d002014000884b7324570500201404001c14008d2014040005c70341404c0501000241c02014000884112c617618140080501000185c0d050051cc04000907
  | 7, 1, 6 => 0x34140098c01000185c0d0500222c0422861705034014040009012dc0d050020140462c007034140080501000629cc90346a0080501000701404000901044b185c0d0089d0140400070730c0d0500202004001c0d050020140400189705053008050e404001c0d0b402014040007173240d0500231404001c5e0348701404000617050022e4a20004b185c0d0500262005010007
  | 7, 1, 7 => 0x34140140459800241c0d05002644050106170341400804068251c1c0d0d08306005010007034140080801000105c0d0500201404640007024140080501000185c0d0506404c050100070358f0600501000185c0d008050103363861705002020040004b185d8d0500201404000617034140080008937095d13050d2010000946170000d050021080400180d050020141a088717
  | 7, 1, 8 => 0x5002014390100012dc0d05002020040004b7034146547f01404001c0d0500201400088b2703414010004dc25241c0d35834008440100070341401404068901c5c0d4483400805010007034140099401000095c0d610140080801000715c141d40501000185c0d0500201404001937034140d00251004001cc903414008050a4007034140140400090649c0d00805110ad000617
  | 7, 1, 9 => 0x34140088b0e404229c0d0519901463000617034140099801000095c0d0303401404000617034140080565c1a185c0d0506f01404000617034140080801012001c0d05002014002d422724c1421c0501000185d13050343480501000744cd20140400041185c0d00805010006586170341421c050101a185c5e0f002014390100073240d050020ec04001c0d050130142c010007
  | 7, 1, 10 => 0x84e20c0501000185c0d05002020042880070341401404000902c9c0d05002054040013f703414008a20019c185c0d0500201404001377034140140400173241c0d0519b014040006170340201404068411c1c0d050600d004000257035140d00201404001c0d0300201404000707034790500201473001c0d0500202004340007034140d01801404001d9a0080501000104617
  | 7, 1, 11 => 0x341404c0501000199c0d0b402014000886173240d0507501404001c0003414180050104c60341401404000b5241c0d050020100068061731002014040cc4b185c0905002014390100073dc18014040004b185d280500201404000b273242b0500201404001c0d0099401404000417034140080501082219c0d05005010002419f703414014040019e185c0d050020159d124617
  | 7, 1, 12 => 0x34026600501000105c0d050050100068c617035a20080501000185cc91d814008050102871d814008050a428185c140d002138050002270349d2e80501000185c5e0b402014040006170340220c0502004001c0d051a1014040006170ac140083b01000185c0d050020141a0893370b4020140400028185c0d3581404c05010007034140d01802004001c0d0508701404000717
  | 7, 1, 13 => 0x34140088b0108a69dc0d0500201000698257024c40080501033185c0d6940201404000617034140080501000219c0d0b40501000240617050960142c01000185c0d4f00220c0501000703414008e7010001c5c0d2786b0080501000730c14008a301000185c0d180340140400041705002014040004c12dc141900518c0012c617034146900201404001c0d0084e20c05010007
  | 7, 1, 14 => 0x34022740501000185c0d0503400804000237050021380801000185c0d051ab008050100070340201404001aa185c0d0500201408010007034140141a08890185c1400805011160004b7050341380501000241c0d051a90080501000703414008050101a1b5c0d05018014d70100070341400804001a8185c0d050a8014040008670340c00805010004c9cc905002010000944b7
  | 7, 1, 15 => 0x5002014040017112dc0d05002000220947070341417405010001c1c14008050100012d427034140080504004001cc900805010001044b7035af0080501000185c0d0500201404001ae70340201404001a6105cc9034141fc05010007034d60084401000415c0d05002014ad00070703414008056b404069c0d6b01801404000617034022e49d28800185c0d0500234808010007
  | 7, 2, 0 => 0x5002014042844b185c1400805010004e44b7050020144a0e404001c0d050ba0140400070724c140080400025185c0d0d00220c050101a70341404c0501000069c140084e014390100076c80201404001b1185c0d0500500022240717034140084e02004001c0d050020101a0946170341400805011b0001c142d002014040004b705002338040004b185cc90341418005010827
  | 7, 2, 1 => 0x34146e80501000185c0d050020e8050e40070341404c8b01404001c140b4020b00400061703414008056e404001c0d051b8010000946170341400805010006ddc0d008051e0006d8617034141740501000171c0d0500400025240707034026d40501000185c0d050870140008861703414009b401404001c0d4f01400808010007008056cc0400041185c140d002014040011a7
  | 7, 2, 2 => 0x34350080400025185c9300805010001046170ac3c0080501000185c0d05034008050101a703414009be02004001c0d008050101a1046170340c0080501000185c0d05002014040693f703414008056f404001c0d050026f0050100070340201400088411c1c14008050100012d5b7034141803413404001c0d0506001404410617035bb0080501000185c0d0089d01439010007
  | 7, 2, 3 => 0xd008080100010580d0511500808010007050021380501000131c0d26c34014040004170340501000240411c1c0d0506005404000717034142001301404001c0d708020140400061703414009c101000185c0d050020e404068257050360080400025185c0d05002015c00108670341400805010006fdc0d050022e4a20007071d814008050111b185c930503400805010007
  | 7, 2, 4 => 0xac14008b901000185c2b050de01404000617034c40083b01000185c0d720020140400061703414008050101a71dc0d05005010007186170341427802014d0001c0d009b501439010007034147140501000185c0d051c4014040006170340201404001c3185c0d0500206008010007034140d00202004069c0d0500201000094697034af0080400025185c0d0509e01404210007
  | 7, 2, 5 => 0x341400805011ca001c0d050020112f000257034870140400033185c0d72418014040006173240d0b40201404001c0d0509e18005010007034140080535c04069c0d008050e404068417050360d00201404001c0d03002014390100070d8020140400041185c0d0500202004000827034350d00201404001c0d05002014000886d735802110040004b185c0d0500500022241337
  | 7, 2, 6 => 0x341400805010111c1c0d3100201404744617034140d12401404001c0d05005010002406d77401400805011cf185c0d050020100073861703414008080fc04001c14180530d00501000703414009cd01404001c0d05002015ad000227730140080501000185c0d050020147328800703414008050100072dc0d2bc34008050100070340201404000411a5c2b3100201404000617
  | 7, 2, 7 => 0x34141803401420001c140084e20c05010007034141801301404001c0d0500200022094617034140084d0101a185c0d7580201404000617034141740501000185c0d0080501000754617035d40500201404001c0d0500274c050e4007034140080501000749c0d0500201000095337034140303401404001c14008050101a12c70730c140082c010001c1cc90341400805068227
  | 7, 2, 8 => 0x3414008050101a415c1400998014040004b70ac2d0080501000185c0d008050112f0004173240d050050101a241c0d050b92e8a2000617034142e80501000185dd80500201404000617034144540400110185c0d31002014040cc70703414015ad01000241c0d0500201404484617034f706005010001c1c000341404c10010006034340088301400089c14008050100012dd77
  | 7, 2, 9 => 0x34140080577400125c0d0503401404001dc7034020140008841185c0d05002134040007170341400805000224fdc0d051db00805010007034141900518c001c1c0d0d083014040009070340201404000414cdc740500201000094617034140080501000769c1418034014040004b70340227405010a1185c0d05004000252406170341421cc501000185dd90500201404000617
  | 7, 2, 10 => 0x34144543405404001c0d1e40201478068617035150540400041185c0d051e0014042dc617034142a00501000185c0d0500277c04000617034140083900022095c0d0505d01439010007778140080501000185c0d0500201139068257034140084402004001c0d05096014040686170341400805010004e9c0d2bc021b8040006170340220c0801000185c0d0503400805000227
  | 7, 2, 11 => 0x4a0140d00201404001c0d0500201404001e270340220c050e404001c0d05002001e10946171d0140d00201404001c740080501000104617034142e8050e404001c0d05034014040009070341418005010b5209c0d0503400805010217034140d00202000089c0d014040009010461707c14008050101a185cc90341421c0501000703414008050e404485c0d05005010002413f7
  | 7, 2, 12 => 0x34140080577404069c0d008050100079861703402014044e41a105c0d0d002010000944170341400804001e5185c0d05002338040007070341425805010001c5c0d0500201404001e47034140e40400025241c0d0500201404001e3703414008ed01000185c140f0020ec04000617034c4008052b433185c1414c02014040686170f81400805048001c1c1400805010006984b7
  | 7, 2, 13 => 0x341418005010002d5c1f05002014040007170504e0600501000185c000b4020b0040006160341400805010a11c1c0d1e402014780007170349b01404001e8185c0d05002014d700022703414008050801a185de70500213805010007034020143900022105d4d050020140400061703414008050105f001c0d0506001404000b27034140d00801000241c0d0509e00842010007
  | 7, 2, 14 => 0x5002014000884b1c1c0d051f0014040006170505300805010001c5def0341400805010007034142b00201404001c0d050a8014390100070500201404001ee185c0d7b4180140400061705002011ec00025185c141b0020143901000703414009eb01000185c0d7a80201404000617034dc0080501000185c0d008050100006c617034f70500202004001c0d051e901404000617
  | 7, 2, 15 => 0x50530141501000185c0d00805010003d86170340220c0501000131c140086801000094617034140084d00022185c5e0f0020140406861703414014d701000241c1416c340080501000705002014040684b185c570500201000094617034050e40400090105c0d05018014080100071780d0501301404001c0d0511535c150100070ac1400805010003f5c0d0501301404000287
  | 7, 3, 0 => 0x50600d04e01404001c14014040009012c707034af00805010001f1c0d31002014040cc617034f70600501000185cc903414014000889070342d008b901000185c0d050027c8050100071780d0d01801404001c0d05002010005906170341401404001f1185c0d05002020390100070341400805080001c5c0d0500248c05010007034140080805404001c0d0500202004268007
  | 7, 3, 1 => 0x1783c00805010001c5df805002014040006170340211004001f7185c0d051f60080501000702414008050101a185c0d0500201404001f57034141340400090185c0d05002014047d0007034140141508000185c0d050020140008905763414008050101a185c0d1a8020100009461700014008080100012d80d0500223004068617034027cc4401000185cc32bc0201404000617
  | 7, 3, 2 => 0x34140088b0108a1c5c0d35802110040007077e8143480501000185c0d050020a400094617034142580500022185c0d051f900805010007034140080801063001c140d0021a0050100070d402014040004b185c0d0500201404000237008680140400041185c0d05002014040004c7050021a005010004fdc570503400805010007050650d00201404001c570080501000104617
  | 7, 3, 3 => 0x346a0d00201404001c14008050100012c69744c0d0500202004001c0d050132e405010007034140080501116001c0d0500201000095fd70341400804000257f1c0d05002230040007170340201404000417edc5e0509601404000617050960140400028185c0d05034008c501000705002014390101a12dc0d008c50100010461730c140082c0e404001c0d0500501000241057
  | 7, 3, 4 => 0x34140080501000801c0d05034060050101a70341400805010007fdc0d0500202004000237050020144a00049185c090500201404000717034140080801000131c0d05002014ad0015b77f8140080501000185c0d05002010004407170341401c0501082185c0d050ba0140428461744c1434805010001c1c000340c0d00501000603414008040002550dc0d0500400025241427
  | 7, 3, 5 => 0x34180140400207185c0d1e4051e000240617034020142900041185c0d03005010002086170341400a0601404001c1414c0201400088617034144940501000185c000084e20c05010006034140080501000815c0d050020140081061703414008050101a4ddc0d008050100080c617034020140400202185c0d3100201439010337034148040201404001c0d3dc1801439010007
  | 7, 3, 6 => 0x50530140400090185c0d050020140400139724c020144401000185c0d824020140400061703414008050101a299c0d050750100009461703402014040004150dc0d01404000901054270346b0d00201404001c14008050112f0004b7034140080577400089c2b050020100009461707c140140400090185c0d0520801404000617034022740500049185c0d05034008050a4007
  | 7, 3, 7 => 0x50020144a0101a185c760500201028094617034140080501086069c0d0509e008040002570340205404000411c5c14008050100012d33705002138050101a185c0d05002014981247171d80d0500202004001c0d1800c0d00501000703414008e901000185c0d050340083b01000703414008b9288a1185c0d05002020040009070341400805010a1185c0d0083b01000104617
  | 7, 3, 8 => 0xac140d00201404001c0d050020160e01000703414009be01116001c2b008050100010461703414494050e404001c0d83402110040006170360c0600501000185c0d2bc6f014040006171783c0080500022185c0d0500282c05010007034140142000090185e0a050020140400061705002014000884b185c760500201404044617034142d00202004001c0d0500577404000907
  | 7, 3, 9 => 0x34140080485213185c0d05005848008446170341404c0501000229c0d050130080400025705115054040004b185c0d050341d405010007034140087301000095c0d050020149812469703402274050101a185c0d1d40501000104617034140080501210001c0d0500222c8a088617000140084e0200400180d05002014040020f7034140088302004001c0d05002014080101a7
  | 7, 3, 10 => 0x3414008ce01000861c760503400805010287050020144a010001c5c760080501028104617024140080500022185c0d2780201404000417178140088c01000185c0d05002016170100070003c0083b0100018580d05002014008586171783c0140400090185c0d050020140485461705005010002404b185c0d05002010000950b7034141900202004001c570500201404001057
  | 7, 3, 11 => 0x34140082c02004001c0d0500251004000617034141800420825185c0d05002014048741a705002014044e41a12dc0d0508c01000240617870140080501000185e1b050020140448800705034008040002512dc02010000944112c6170361a008050113b001c0d0507f010000946170341422c0422890185c0d050028640501000703414008050e404285cc3050020e804000617
  | 7, 3, 12 => 0x34140080459800095c0d0503406005000227034140080501000199c0d00805010001050b7034130080501000105c0d0521f00805010007050020144a010001a5c0d3580211004000617024140140400090185c0d008051cc040004170f82d0080501000185c0d44802014040006170340227405010001c5c14008050e4000884b70341400a1e01404001cc9034140084d010007
  | 7, 3, 13 => 0x341400a2201000185c0d1803420c05010007034141803401404209c0d18005010821046170d002014040004112dc0d4500201404000617034026608301404001c0d0507f0d005010007050050e4040009012dc0d1fc05010001046170340c008050101a185c0d050020101a0947170341400805000224ddc0d0600525c04000617034140080501221001c0d0500201000880617
  | 7, 3, 14 => 0x34020140459800105c0d0500201000894257034140600801000185c0d0500201404002247034140149812490185c0d0500201400088a6779c0d0500202004001c0d05005010004dc90703414008050100075dcc9034142580501000724c1400805010001c1c0d050ef05404000617034140d00501084001c0d3581400808010007034c4008050103356dc0d0522301404000617
  | 7, 3, 15 => 0x3241f0500201404001c0d03002014040007170341400805010008adc140084e01400088617034148a80201404001c0d050340140400089703414008050101a8a5c0d8a00201404000617034d6008440e404001cc903479008051e00070341400804000252c9c0d0d00201404000887050020b00400227185c0d89802014040006170342d00805010001b5c0d05002010005cc257
  | 7, 4, 0 => 0x3241414c0201404001c0d050ba01400124617034141d40501000415d13050d201439010007034141803401404001c0d1e4870140400061703402010004dc25105c0d05002010002d42570000d050130140406980d05002660050100070341400a2d01000185c1400805128000886170362c0080400025185c0d05002014002182270340201404068411c5c0d05002014040685c7
  | 7, 4, 1 => 0x30c140083b01000185c140144a010002406171a802014040004b185c0d0500233804284617034140140400086241c0d0089d014000886170504e0140400090185c140d8020140400070703414008050101a4c9c0d050130140400033705002314040004b185c0d05002014080002270343500805010001c1c0d0300505404000617034140140400090299c0d05002014040022e7
  | 7, 4, 2 => 0x50340084e01000095c9305002014ad000617034140140801000241c0d00805010002d441703414008052b41a185c0d05002014048c06170343406005010000cdc0d050020100008c6170362f0080501000185c0d2bc02014040007070342d0080400025185c0d050600d0080100070340201404000b2105c0d0500223004001007034020140400173105cc90341400805080007
  | 7, 4, 3 => 0x341404c0501078001c0d05060014d7010007034020603b01000185c0d050ba01404068617034141804d01082185cc91783c00805010007034140080501000699c14008050a40012c6170341400805010008cdc0d05002014040023270349d0140400090185c0d0500201404002317034140081a08825185c0d0500228005010007034140080801000069c0d0505d01404068617
  | 7, 4, 4 => 0x3240d0500223004001c0d05002014ad000717034140600501000131c0d0500406825240617034140088b02004001c0d0b43400805010007034140080501234001c5e0f0020ec0400061705002014040011a185c140083b0100012c6173240d0500222c04229c0d0500211004284617178d20600501000185c14008050100012d43705005010002404b509c0d0088301404068617
  | 7, 4, 5 => 0x34f76601801404001c0d0080506822104617324090500201404001c0d03002014000886170341400800088251c5c0d05236008050100070341417405010001c5c340084e01404000417034140140487400241c0d0500222c04229437050020ec0404800185c0d05013014040002572480d0501301404001c0d0500205404001a7705002054040004b1c5c0d0500518c008d4617
  | 7, 4, 6 => 0x34140163b01000241c00034142a00501000603414008b92881a185c57008051100400061703414008050101a185c1404c0202c0501000703414008050101a8e9c0d05005010008e4617034142e805010001c5c0d05002014045001a7036380084401000185c0d04c0203c050100070ac020600501000185c000340220c08010006034140d0020141a089c0d0500201404002377
  | 7, 4, 7 => 0x341421c0400025185c0d05002014000885c70341426c3401404001c1427802014040004b70341401404000908f5c0d0511505404000707050340080501000255c0d0503401404068907034050101a24041185c0d03005010002406170341401000094901c5c0d05002014040a0867034d6008040007a185c1400a3c01404068617034140081501116001c141d4050100012c617
  | 7, 4, 8 => 0x3414008050108e001c1418053014042086173240d0500201498125e400500201404000617034142d01801404001c0d0500201404069e470000d050130140008980d050340084201000703414008080101a185c0003414008080100060341404c0501000125c0d05034014040009c70340201400088411c5c740500201404000707034146e00501000185c0d8fc02010008f8617
  | 7, 4, 9 => 0x8682740501000185c0d0140400090104717034140140400090171c1404c02014040004b70000d050020400400180d01c02014040cc61705002014730100012dc0d0d4020140400061703414258b901000185c0d050ae00805010007034020140400041909c0d05002014000893270340201000094411c1c0d050b400815010007034149049601404001c0d050022e4a2000717
  | 7, 4, 10 => 0x34140d08701404001c0d0503400a45010007034870140400041185c930500201439010007050023483b01000185c5a0341400808010007036440080501000185c142d00205c050100070341400805010b3001c0d0500201429000a6703414008050e404069c0d0506001420208617034141800501243185c0d1900c014040006170341400815010a1185c14008050100012d0b7
  | 7, 4, 11 => 0x340220c0500022185c0d050052b400240617034f7060050101a185c0d0513100804000257034142e80500022185c0d050050100091c617034180140400246185c14180050108212c617324140080512804001c0d0500201404000217034141740500022185c0d05060008080100070341401404000904c9c141fc050100012c61730c140082c0101a185c0d0500200022095337
  | 7, 4, 12 => 0x5002014040024c185cc3050020b0040007170342d2580501000185c0d008050002210533792c140080501000185c0d0d40201439010007034140002209490185c0d050130149801000705002014045980012dc0d050600d0050104c7034140080592800185cc90340227405010007034029240501000185c0d0524800805010007310930080501033185c0d05002010000946d7
  | 7, 4, 13 => 0x34f706005010001c5c0d050020140493c0073240d050020101a095c140080501028938617050021a005010001c1c0d2bc020143901000703414009ad01000095c0d20c050100024061715c1400805010001c1c0d05002014041301a7034141900518c1a185c1400804001370944b705036008050e404001c0d05002010000964d7034750144401000185c14008050101a12c717
  | 7, 4, 14 => 0x346a00805010001c1c140080501000948617034140d00500022241c1400805010002c84b7034050002224041185c0d0d00220c0400025705002014040017312dc142780213805010007034140080501116069c0d0503c04c050100070340201404000411b5c0d0500231404000707034140080594404001c0d0500294005010007034c400805010331c5c7605002014040a0a67
  | 7, 4, 15 => 0x34142e4a200090185c0d0525701404000617034146501801404001c0d0500501000240617034140080501021185c0d0500202000088617034140088b01256185c1400805010002d44b70f80d0501301404001c0d0506401463000717034144541501000185c0d050050114000090703414008080dc04001c0d00805012559506170340274c051e000185c0d0525300808010007
  | 7, 5, 0 => 0x24c40080501000185c0d05002010000953f70341400805011041c1c0d0500201429000707034142d00201404069c0d0500233804068617034140080501171069c0d008050125900061703414008050108a219c0d05002014040694273240d008050101a105cc90340c008050100074a0140080501000185c0d050020140496000703402015ad01000105c3e0500201412068617
  | 7, 5, 1 => 0x34c40501301404001c3e05002014120007171780d0500202004001c0d0500202004000287034140083b010001c1c0d00a5d014040006170341400a5c01404001c0d0500251c040007170341496c0201404001c2d008050100012c617034140200400090185c140080501000968617034140080501139069c0d050340080400025705002015190e404001c0d0080400025104617
  | 7, 5, 2 => 0x340201404000414fdc0d050050e40400090703414008050e404085c9305002014040015b7034029780501000185c0d051150543901000703414008ce010001c5c0d050130140400022703414008050101a56dc0d05002314ad000617034140d005010002ddc0d0519500805010007034140d005010b6001c14008050682212c61730c140082c00022185c762bc0201404000617
  | 7, 5, 3 => 0x34141d405010001c1c0d050b40141501000730c140b00400090185c0d0500201404284717034c4008050cc22185c0d0d00201404000417034140083b01000171e620500501000240617034aa0501301404001c0d0500501000242617034f70600500022185c141a0ba014040006170ac1400805010001c1c3e050960140400061705002014040004b981c0d05002014040025f7
  | 7, 5, 4 => 0x3240d05002014ad001c0d05060008050104c703414008050126a001c7605002014040a070705002014000884b1c5c0d0500213404002697034140080501268001c0d0500235c040002570341400a6701404001c0d0083901000094417034c4008050111b185c0d0088c99804000617034140540400265185c140080501000990617050050101a2404b185c0d0500201663010007
  | 7, 5, 5 => 0x5005010002404b1c5c0d050029b40501000703414008b902004001c140084e01404000b27050022e46828800185c0d358021100406861703414008059b004001c0d050600140801000705002010000944b1c1c0d05002014040026b73240d0500200022095cc903414174050100070341400805010004b5c0d3100501033240617034340080801000105c0d0500201400130227
  | 7, 5, 6 => 0x3240d0500400025241c0d050020140400270705087014040004b185c0d0080535c0400041703414230eb01000185d13050d201404068617034570084401000185c0d05096014040006d703414014040004c241c0d0500231404000617034141743b01000185c0d050029bc042286170341400a6e01000185c0d05002014040015673240d050ba01404001c0d0500201516000227
  | 7, 5, 7 => 0x34d600844010001c5c0d05002014005c42270341400805010009d9c02014040004112c707034149d40501000185c0d05002014000894273240d0080500022105c0d050050111600090703414008054d804001c0d0500201000095057034141fc05010001c1c0d1800c014042086171787e0080501000185c0d05002314040027479cc140080400272185c0d0500201404002717
  | 7, 5, 8 => 0x34149f40501000185c0d05002014a108861715c14008050e404001c0d0527c010009ec617034140080500139089c0003414060080100063240d050022e4a2001c1400a7a01439010007034140d00213404001e790500201404000617034021340400041185c0d0500201404002787036770140400090185c0d050b4008050002270341418005010821c1c0d05002650050101a7
  | 7, 5, 9 => 0x34140099801404069c0d1e41404c050100073240d0140400090105c14008050002212d33703414008050101a8adc0d0500201404001fd70341494c0201404131c0d05002a0404a006170346b0080501000185cbc0503400805010007050021a0050e404001c0d05096010000946170f8140141200090185c0d05002014040027f70341400a7e01404001d13050d201404000717
  | 7, 5, 10 => 0x34140140428490185c0d05005010004e490703414008050002256dc1f0500201000094617034141803401404069c0d008050100010505703414008050100059de0a0500201400088617034790087800025185c0d050b401404000907034140080501000a0dc0d0500231439010007034140080501000a09c0d050020ec04000617034143380400090185c0d05005010005c4907
  | 7, 5, 11 => 0x34c4008c501033185c0d05002016840006170000d050020100008d80d050342580501000705005000222404b185c0d2580501000104617034140080510804001c0d05013014042ac0070ac140080501000185c0d05064008050102170341418005010824c9c14008050100012c6d7034140080801000229c1414c0201000094617034790d01801404001c0d2780220c05010007
  | 7, 5, 12 => 0x3414008050101a699c0d0509e00805010007034140080500285185c142786c0080501000703414008050101a8c9c1f05034008050100070346b008050e404001c1f008050100010461705002015ad0100012dc0d1e434008051e0007034140088b010a1185c0d050020800009461703414014040009056dc0d050750140400061703414008052e004001c0d0500277404000257
  | 7, 5, 13 => 0x341455c0501000185c0d05002016860100073240d31002014040cdc1400805048000446173240d3dc1801404001c3400883014040004b71783c0080400025185c0d328340080501000705002010000944b185c0d3580211000088617050530d00201404001c530080501000104617034140083b0e404001c0d21c051100400061732414008050101a12dcc930c140082c010007
  | 7, 5, 14 => 0x34140d0cf01404001c0d05236008050101a70ac14008050e404001c0d05002014040028b7034140d00201420001c0d0528a01404000617050020140400289185e1c0500501000240617034020142000041185c0d0b40201404000707034143303401404001c0da20050100024061744c143480500022185c0d0509e00808010007034140140400287185c0d0080577404000417
  | 7, 5, 15 => 0x24c14008050101a185c0d050020100009593700805010001044b185c0d05002014040028f703414008040027b1c5c14008050100012d3f7034140099401400089c0d0528e05404000617024140080400025185c0d050024a8080100073240d0506401463001c0d050020141a088707034141d4050e404001c0d3584401000240617034140080501000a35c0d0500201404a30617
  | 7, 6, 0 => 0x3414a500400090185c0d050340088b0108a7050020e4040002512dc0d050050101a2407070340222c0422841185c0d050cd014040008a70341400805010003c9c140086801404284617050020141200293185c0d05292014040006170341400a91010001c5c0d0500201404002907034141800501082185c5e0f0340080501000705034008050100012dc760500201439010287
  | 7, 6, 1 => 0x34020140400041a59cc30341404c050100070340220c05010002c9c0d050600d00500022705034008080100012dc0d0080501000220617034140d00223004001c76050020ec040006170341404c0204004001c0d0501302c05010007034022300400041185c0d0519401404000907034140099801400089c0d32c14008080100070000d050020200406980d0529517405010007
  | 7, 6, 2 => 0x50021a04401000185c930500201404000717034140d0050100034dc143480501000a6c617034140080400137095c0d0529a2e8050100070341400805010005a9c0d0500201404a646173243e0500201412001c09050340080501000715c140084401000185c0d0500202004000337036980084401000185c090080501000104617034140d01801000095c0d0503401697010007
  | 7, 6, 3 => 0x500201404002a0185c0d0529f014040006170341404c0501000105c140d80201404068617a78140080501000185c0d0519801404000907034143780501000185c0d0080501000a746173240d0500233804001c0d05002314040015b7a70143480501000185c0d0500290405010007050530084d01000185c0d050020149801086703435008050101a185c0d0500226049094617
  | 7, 6, 4 => 0x34340600501000105c0d052a1008050002270341400805010002c9c0d0500201000094a67034141800801000185c0d0508701404000707034140080501000895c0d050021342000061703414008050101a1a5c0d2bc02014040686170341400897010001c5c0d050600143901082705002014d70100012dc0d0509e1900518c0073240d0500201404285c0201439010001044b7
  | 7, 6, 5 => 0x34140080400086095cd615c02110040006170341400a9a01404001c0d00805260491046170343500805010001c5c140084e01000094617034020140400137105c0d0500201404000b570340201404000c7185c0d0500201404a8800732414008050002212dc0d0500201400089a670362c0080501000185c0d05002a54050100070341404c050100012dc14008050b029000617
  | 7, 6, 6 => 0x341434815010001c5c0d0d405054040006170d8350080501000185c0d0500501000242a570341400808010002c9c0d00a4901404068617034140080400025a91c140084d0100012c6170503600805010001c5ea303414008080100070341404c0501012001c140084a01000094617034148341501000185c340084e20c05010007034140080801078001c0d0503400805260497
  | 7, 6, 7 => 0x342d0080501000185c0d1200201404000617034022740400025185c0d0080501000104a67aa81401404002a9185c0d052a801404000617050360141501000185c090500201404002a7732414014040009012dc0d05005010006989070341401404000908cdc0d0500201404002a67034af00805010001c5c0d05002020040002570341404c05010a2001c0d05002014044bc1a7
  | 7, 6, 8 => 0x34140080501000ac1c0d0500201404abc617050340080512804001c0d050020141a088617008051280400041185c0d05005010822706170341400804000256b9c0d0500501000ab86170341401404002ad185c0d0500501000ab0617034020140400086105c140d002138050100070084e0140400041185c0d050020140406933705002014040004b415c0d052ab01404000617
  | 7, 6, 9 => 0x50530080508000185c0d0500201000ad0617034140080487400095c0d008050200400041703402acc0400041185c0d0500233804228617034c40500201404219c14258050100012c6170341421c052b400185cc9034d600844010007034029980501000185c0d0520b1d40501000724c140080500022185c0d05002016b2010007034147348701404001c0d05002ac404458007
  | 7, 6, 10 => 0x34140140406890185c79008051e00012c61732513050d201404001c0d0500201404ae06170000d050020140408580d0d002274050100070000d050020200008980d052b701404000617050340084e02004001c0d0511505404068617050d2014e701000185c0d0500500022240707034140080801000125c0d0089d014040013f7ad80d0500201404001c0d05002ad404228617
  | 7, 6, 11 => 0xd050080100024180d0503400804068257034020101a09441185c0d0300201000094617036bc0500201404001c0d0d402014000886170341404cd201404001c0d0b40201439010007034140080501000aedc0d050021080400061703414009b901000095c93050050100024061703414014042daba185c0d05060014040004c71d014008050101a185c0d052b901404000617
  | 7, 6, 12 => 0x34d61d44401000185c0d05002af404000617178b10080501000185c0d050180540400071705002014200004b185c0d05002014045388670341445415010001c5c0d050020140400242705002015dd0100012dc0d050022e40445800703414008050e41a089c0d008050121d0004170acd60084401000185c140d8020140008861730c2d0082c01000185c0d050eb01404000617
  | 7, 6, 13 => 0x3414014390101a241c140d805010002406170f00201404002c0185c1400868014001246170341421c0501000185c0d0500291404000617051150d81501000185c0d0503401404068b770341400abf01000185c0d0d405010002406170341400805010ee001c740500201404000717035150d41501000185c140080501000af86170341400805000221a5c0d2bc0201400088617
  | 7, 6, 14 => 0x34140080826004001c0d05002108390100070341401404000901a5c0d2bc0501000240617034140d002014e4001c000341404c04000256034140080501000b05c0d0d00201404068417034140080565c00185c0d030340080501000703414180b401404001c0d0080400025104717034140080400025171c0d0501303c05010007034140080501130185c0d0501301410010007
  | 7, 6, 15 => 0xd05002010000953270500222c042284b185c0d0509e06005010007034140080501000b0dc0d0500201404b08007
  | 8, 0, 0 => 0x341401c02014040006180341400805010006d86180f80d05002014040686180341400805010002087080000d05002014000893370340201404954001046180341400ac501404000618050020140418c0012c6181780d3100201404000618034140080501000b10618034140080501000ae861803414008040001a094618035ac0500201404000618034140080526004000718034140f00201404068618034140140400025240618
  | 8, 0, 1 => 0xf80d05002014040007180341400805020040006180341400805b20040006180000d0500500022240617034140d002014040001a803402014040001a1046180341401404000492406180341400805b1c04000618034140f0020140400071803414008050100021861886c0d0500201439010008034140080526004000698034140088b0100009461803414008b9014a20006180341400805b180400061844c14008050100012c618
  | 8, 0, 2 => 0x34d605002014040010580340201404000416c4618034140d00222c050100081d814008050100012c61803479050020147800061803414008050113b0006180340222c0501000104618000c903414008050101a703414008050101a0886180341400805b280400061805002014040009012c6180341400999014040006180341400805b24040006183109305002014040006180000d05002015ad010007034c40500201404068618
  | 8, 0, 3 => 0x3414008050114e068618034140080501000088718034020140400041950618034140080511004000708034c4050020140400071830c14008050b00400061803414008052600008861803414008050121d00061803414008050121400061803414008d20143901000803414008050e4040008680341400805b30040006180000d0d00220c050100073240d050020140400033803414b2c02014040006180000d0500201000094617
  | 8, 0, 4 => 0x3240d05002014041e0008034141800201000094618034140f0020140008861803414008050e4044ec0080353c0500201439010008034140081801404000618034140d002014040686180000d05034008050100070000d0080501000104617035c9050020140400061803414454020140400061803414014980100024061844c14008d201404000618034140080501000b3861805064008050100012c618b340d0500201404000618
  | 8, 0, 5 => 0x341418034008050100080f80d0500501000240618034600080501000104618034f7050020140400070803414009be01439010008034140f005010002406180341400805010009586180000d05034008080100073240d05002014040002580341400805010002086180f80d050020140008861803414008050100089c6180000d050020e404000257178140f00201404000618034140080501000b406180341400acf01404000618
  | 8, 0, 6 => 0x34c40500201400088618034149f00201404000618034140080505404000708034140080528c0400061803479050020140406861803414b4802014040006180341400818014390100080000d05002014d701000735814008050100012c6181d80d0500201404000a680000d008050e404000417034144540201439010008034025b00501000104618034140080501000938618034140094701404000618034140080501000b44618
  | 8, 0, 7 => 0x341400805538000886187e80d0500201404000618000c90341401404000907034140080501063000708034140140400022240618034790500201404000718034c405005010002406180000d05002134040006179cc0d050020100009461803414008050e40400082800014008050100012c707034140080501000994618000c903414008050002270341400ab5014040006183240d050020140400049803414008ce01404000618
  | 8, 0, 8 => 0x3240d0500201498010008035ed05002014040006180341401404538002406180341400805011400006180000d050960140400061703414180021340400061805002014040001a12c618034140d002014000886180341400805010000446181780d05002010000946180341494c3400805010008034140080400028094618034140080501000b5061844c0d05002014040007080341400805b4c04000618034140080511004000618
  | 8, 0, 9 => 0x1780d0080501000104618034140d0020140400028803414008050108a124618036d705002014040006180341400805010002407080340201404000281046180341400805b58040006180349b0080501000104618034140080501000b54618034d600805110040006180500222c050100012c618034140d00501000240618034140089d014040006180001f0500201404000617034c400805010000cc6180000d1e40201478000617
  | 8, 0, 10 => 0x341400a81014040686180347905002014000886180000d05002014200006170000d05002015dd0100073240d0503c0080501000803414b6c0201404000618036da0500201404000618034140080501000a4c618036d90500201404000618034f7050020140400061803414008051103901000805002014040004bb606181d80d05002014040007081780d05034008050100080341400805700040006180001414c0201404000617
  | 8, 0, 11 => 0x3414030020140400061803414008050100084c6180341400805b70040006180347905005010002406180341400924014040006180005e0f002014040006170506014c020140400061800014008050100012c617034141900201404000708034c4050023140400061830c0d05002014040686183243e034140080501000803414008050540400061803414008b90100009461803414008050101a4d0618034143481801404000618
  | 8, 0, 12 => 0x3414008050100081c6180000905002014040006170341400805010002846183240d310140080501000803414008050101a12c61830c0d0500201404000718034140d0022e4050100080000d0500223004000617034022e4050100010461803414008050b00400070803414180020142000061803414008b9014040013f80000d0500222c04228617034f7050020143901000803414008057003901000803414008050101a104618
  | 8, 0, 13 => 0x34d6050020140400070803414008050100077061805002014040004bb7861803414a3802014040006180341400805010a206861800014008050e4040004b70341400805010007dc61803414008050100010471805060008050100012c618034140080501000130618034140080501000b7461844c0d05002014040006180341400805054390100080341400805010120686183240d050020140400022803414009f301404000618
  | 8, 0, 14 => 0x341400805010a20007181d80d05002014040006180341400805a44040006180341400805010002406180341445402054040006180000d05002014981246170341400805010120007180341400805010009ec6180000d05002014040013770341400805010001e86180360c05002014040006180000d050340600501000703414b7c020140400061803414008040008a09461803414008050100012c718034140080501116000618
  | 8, 0, 15 => 0x341400805b980400061830c0d0500201400088618034140088301404000618034140080501000b94618034140080501000b90618034140095d010000946180341400998060050100080341400805010004e4618b8c0d0500201404000618034140d002014040008a803402014040008a104618034140080500022b8861803414b84020140400061844c0d05002014390100080341406005010002086180341400805b8004000618
  | 8, 1, 0 => 0x34140080501000bac6180341400805010000687080000d0500201408010007034140080501000ba861803414008050002210461803414190020140400061803414ba40201404000618178c3050020140400061800014008051280400061703414008d20140406861803414008050e4044580080341400805ba00400061830c1400805010000a06180000d0500201404000867b9c0d0500201404000618000140084e01404000617
  | 8, 1, 1 => 0x3414278340080501000803414008d2014040007181780d00818014040006180353c050020140406861803414008050002212c618034140080501000b006183240d1e41400805010008034140080400025570618bb40d05002014040006180341483402014040006180341400aec014040006180000d0089d014040006171d80d050020143901000803414008050e404000908034140080525c0400061830c0d0500501000240618
  | 8, 1, 2 => 0x341401404048002406180340201404000415ac6180341400aef0140400061803414009be0140406861803414008040003309461803414014040009012c6180341419002014390100080000d050020140487400717814008050101200061803414348050540400061803414bb8020140400061803414008054d4040006180000d050020101a094617034140088b0140400070817814008050100012c618034140140400090104618
  | 8, 1, 3 => 0x34020155501000104618034140099401404000618034140d00201404000338034020140400033104618bc00d05002014040006180341400818014040686180000d05034008050101a703414008050b0390100080341401404288002406180000d008050101a1046170341445402014040686180000d03002014040006170000d050020100009471779c0d05002014040006180341400805010005c8618034d60500201404000618
  | 8, 1, 4 => 0x341404c0501000603414009980140400061803414008180140400071803414008d2014000886180341400805010002414280000d0080501000104717034144540201404000718034140140400090ae8618034140080501255000618034c405002014040cc618034f70501801404000618034140080501082068618a8c0d0500201000094618034140161201000240618050022e4050100012c61803414008041e000094618
  | 8, 1, 5 => 0xa8c0d0080501000104618034140080501000208718034140d002014041e000803414008050100006861803402014041e000104618034140600505404000618034141800201404000708034144540505404000618051150d8020140400061803414bc4020140400061803414180340140400061817814008d2014040006180341400805010005b8618034600300201404000618035150d40201404000618034d60500201439010008
  | 8, 1, 6 => 0x34140140400090aa46180347e0500201404000618034140088b014040006180000d05002000220946170000d0505d01404000617034140080400049094618324c30341400805010008034140d002014040002580340201404000251046180341400875014040006180000d05002014ad0006170353c05002014000886181d814008050b004000618034140d00201404000b28a8c0d0503400805010008034143480501000240618
  | 8, 1, 7 => 0x3414008050e4040001a80000d0500400025240617034140080511004068618034140083a0140400061805002014040008a12c618bc80d05002014040006180000d008830140400061703414009be014000886180341418002014040013283240d05002014040004180353c05005010002406180341400805010006706180000d050ba01404000617034140080501000b606180f8140f00201404000618034140080501000698618
  | 8, 1, 8 => 0x34141fc0201404000618034c405087014040006180000d05002014045000073240d0500201404048008034793100201404000618034146f805010002406180341400818014000886180000d05034008050002270000d00805000221046170341445402014000886180341400805bd004000618034140d002014040004983240d05002014040004b8034020140400049104618034140080501000950618bcc0d0500201404000618
  | 8, 1, 9 => 0x341406005010002406180000d0503401404000907034140082c110040006180341400805010840006180000d01404000901046170341400805000820886180341445405010002406180352e05002014040006180341418002014042086180341400805110040007183240d050020140428800803414008050e404001a68034140080501000bd4618036380500201404000618034140088b014390100080000d050022e4a2000617
  | 8, 1, 10 => 0x34140f00201000094618036f705002014040006180341418002014040006180340201404000417a06180341401404000822406180341400805010002246181780d05002014040007080363f05002010000946180341400805010000a0708034140080531404000618034022e49d01404000618034f705002014040686180000d0500202004000617034140080501000918618034140089801000094618034140080501000bd8618
  | 8, 1, 11 => 0x3414008050e404210008034f705002014040007180341451c05010002406180341400805010008d46181780d05002014040005c8034140d00201498010008034140080501000b7861803414009d30140400061803402014980100010461803414008050e40406861803414be002014040006180341419018014040006180000d0500201439010007034d60500211004000618034140080505404068618034140096c01404000618
  | 8, 1, 12 => 0x34140080501063068618034140f0340080501000803414008050540400071803414be802014040006180343c00805010001046180000d31002014040cc617034140080500022be46180000d3dc180140400061703414780020140400061805002014040003312c61803414008050ec040006180340206005010000cc6183240d050023480501000800014008050101a12c6170f80d0500201000094618000c3050020b004000617
  | 8, 1, 13 => 0x358005002014040006180000d05002014040004c70000d0506401463000617034c4050020100009461844c0d05002014040686181780d0505d014040006180f80d05034008050100080341400804000258f86180f80d008050100010461830c0d050022e40400061800014008050100012c71703414008050112f00061803414180020143901000803414008b9014040007080341400805010004e41a8034140080511000088618
  | 8, 1, 14 => 0x44c0d0500201404000718034140141501063000618034144f43400805010008a8c14008050100012c6180341401404002d42406180000d0500201404458007bf00d050020140400061805002014041e00012c618034140080501063000718034140144401000240618000c903414008040002570341494c02014040006189cc0d05002014040006180341400804000220946180341400afb014040006180241400805010000cc618
  | 8, 1, 15 => 0x341426c0201404000618034140d00201404000228000c903402014040004170341400968014040006183240d05115008050100080340201404000221046181d80d05002014040686180341400804538000946180003e05002014120006170341400805bf80400061803414008050101a240618034f70500201400088618034c40503400805010008034c40080501000104618bf40d050020140400061805002014040002512c618
  | 8, 2, 0 => 0x341400805054000886180341400ab101404000618034f705005010002406180341400805c00040006180341400805011390686180000d05002014042846170000d0500201404001397034140d0020100009461830c0d0b402014040006180000d050b4008050100070000d05002338040006170000d05002014040017171780d05002014040006183240d05002060050100080341400805010002706180341400aff01404000618
  | 8, 2, 1 => 0x34140141501000240618034140088701404000618034020140400041550618034140d0020140453800803414008050e4044880080340201404538001046181d80d050020140400071800014008050002212c617034141900201404068618034140080501000240718034142e4ba0140400061805002014040004912c6183240d05002014040008281d00d050020140400061803414008050e400088618034140080501000228708
  | 8, 2, 2 => 0x3479050020100009461803414008b9014040006180341419002014040007180340201444010780006187400d05002014040006180341400805010005486180341400805010004dc25803414008050b0040686180341400b020140400061803414008050100041061800014014040009012c617034140080501000c046181780d050020143901000803414008050e404000288034340080501000104618034140143901000240618
  | 8, 2, 3 => 0x113050d20140400061705002014980100012c618034d60500201404068618034140d4020140400061844c0d050050100024061803414008050b0040007180341445402014040010b80370505002014040006180000d3580211004000617c100d0500201404000618034140140418c00240618c0c0d050020140400061803414008054d4040686180361a050020140400061844c0d05002014000886180341400ab101439010008
  | 8, 2, 4 => 0x1787605002014040006180000d05002650050100070361a05002014390100081d81400805010000a061803414008b9014390100080000d05002014040687071d80d0500201400088618034af050020140400061803414008050002224061803414008050100074461803479050340080501000830c3e0500201404000618034142c402014040006180347900805010001046183240d05002014440100080341400805c1804000618
  | 8, 2, 5 => 0x30c0d05002014040006d83240d3dc14008050100080000d050600d0050100070341419002014000886180370705002014040006180000d05002660050100070f814008050100012c6180ac1400805110040006180341400805010002286181d80d0500501000240618034140080500022b90618a700d0500201404000618034d60500201404000718034140080501000a6c6180341400805010000cc708034140080501000638618
  | 8, 2, 6 => 0xd0500201404001a6705002014040002212c618034140080501000a00618034140088b0140406861803414008050100009470831014008050100012c6180341400805574040006183240d0500201415010008c200d050020140400061803414008050b000088618034141800501000208618034141900501000240618034140080501078000708aa80d05002014040006180341400805010002dc6180341400805010b6000618
  | 8, 2, 7 => 0x343c00805110040006180341400805010005ac6183240d050020140418c00805002014040004bc28618034140080400025104618034d605002014000886180500201498128040006180341400805010002d4828034140080501000068718034140142c010002406180ac0d05002014040006180341400b090140400061803414008050e4040008a830c0d0500201000094618000c905002014040004b7034142780201404000618
  | 8, 2, 8 => 0x34140080501000229a78034d605005010002406180000d050020140406861703414c30020140400061803414008040002512c6180341400b0b014040006180000d050020140008870732513034140080501000830c0d050340080501000803414008b90140428461830c0d00805010001046180f814008d20140400061803414008050100012470805002014045380012c618034140080539c04000618034140088b01404000718
  | 8, 2, 9 => 0x34140080501000c3c618034140080501166000618034140080501000c3861800000034140080801000603414008b9110040006180358405034008050100080341400804288000946180000d0500501000240707034140080555404000618034140d002014040004180341400805010000cc6180370d050020140400061805034008050100012c618034142780201439010008034140080404800094618000930500201404000617
  | 8, 2, 10 => 0x6c80d0080501000104618034140d00201404340008000140d8020140400061703698050020140400061803414008050001a088618034140d002014040480080341418002014040686180340201404048001046180000d0d40201404000617034140080400137094618034c400805110040006183247603414008050100081d80d05002014290006183240d0500201404000908034140d002014040004b803402014040004112c618
  | 8, 2, 11 => 0x3240d0506400805010008034140088b014000886180346a050020140400061803414014040001a2406180341400805010002c86180341400896014040006180341400805010005cc61803710050020140400061803414008050e4040003381e414008050100012c6180341400805260040007080000d2bc0201404000617034140d002014042880080340201404288001046180347900818014040006180000d05002014390101a7
  | 8, 2, 12 => 0x3240d050020142c01000803414008440100022861803414008b9054040006180000d05002014044bc0070341422c0501000240618034140080501000614618034141800505404000618034140f002014040007083585705002014040006180341400805c4804000618034140080501000c4461803414008d2010000946180341418002014040007180341400805010002d4618034147800201404068618034140080501000094618
  | 8, 2, 13 => 0x34140080485000094618034140080501000c506180341400805010005fc61803414008050e404000258034140d002348050100080000d050020140008861730c0d050960140400061803402348050100010461803414008cf01404000618050340084e014040006180371305002014040006180353c0500201000094618a8c0d05002014390100080341433002014040006180f80d0500201404000708035800500201404068618
  | 8, 2, 14 => 0x1780d05002014040686180352e05005010002406180353c05034008050100080341400805010280686180353c0080501000104618034c405002014040007080371605002014040006180007405002014040006170000d0500501000240617034140d0021380501000803414009be010000946183240d35814008050100080000d051150540400061703414c540201404000618034140d00201408010008034142786400805010008
  | 8, 2, 15 => 0x34140d0026f805010008034026f8050100010461803414008150100022861803414014040009022461803414008050100034c6180000d050020143900022703414008b9014001246180341400805010007a06180341400818010000946180000d05002014044e41a70341400805a5c040006180000d05034008040002570000d0080400025104617034144540201000094618034141800201400088618034140080501000088708
  | 8, 3, 0 => 0xd0d002014040004170341445434008050100080351500805010001046180363f05002014040006180000d050050e404000907034140080513404000618034140080501000c606181780d0500201404000718034d6050750140400061830c14008050100012c6180341400804000820946180341400805010000a0718034141800501000240618034140080567404000618034140080526004000618037170500201404000618
  | 8, 3, 1 => 0x5705002014040006170f80d0500201404000618c6c0d0500201404000618034140d00201404000828034141906001404000618034020140400082104618034149f0020100009461805002014040004bc6861803719050020140400061803414008b9014040686187400d0500201404068618034c405002014ad0006183240d05002014040001a805002014040004112c618034140d00206005010008034020600501000104618
  | 8, 3, 2 => 0x34140f00201439010008034140084401000094618034144f402014040006180347905002014040007080341400805c74040006180000d1a8020140400061703414008b90140400071805002014042880012c6180000d05002314040006170341400804000259c8618034140088b014040014380340201404002d1104618034140080501000c706180001400868014040006170341400805260390100083240d0500222c05010008
  | 8, 3, 3 => 0x34140d002014440100080341400b1e01404000618034020144401000104618034140080501000c286180343400883014040006180000d050020ec040006171780d050050100024061803414008050108a0686180341401404000282406180000d05005010002414270f80d05002014390100080000d0500201429000617034c405002014040006181780d05002014000886180341400805010008f8618034140080500028088618
  | 8, 3, 4 => 0xd0509e0080501000703414008050101aa0061803414008b90140008861803414008050100044061805002014040004bc7c6180000d0507501404000617034140080501000228718034140088c014040006183240d0506000805010008034c405002014390100080002b0500201404000617034140088b01404228618034f7050020100009461803414008050101a2dc618034140b402014040006180000d0500205404000717
  | 8, 3, 5 => 0xd050020147301000703414008050e40453800803414008040002584c618034142e4050100024061800014008040002512c617034140d00202004000618034f70503400805010008034f70080501000104618034140080501000c846180341401404000905486180f87605002014040006180341400839010000946184f014008050100012c618c800d05002014040006180341400815010000946180007605002014040a0617
  | 8, 3, 6 => 0x5115008050100012c61830c0d05002014040007080000d0507f0140400061703414008b922c04000618034790500201404000618034140080535c04000618034140d00201439010008034020143901000104618034140d00201415010008034020141501000104618034140080418c00094618050026f8050100012c6180000d0501300805010007034140140400090844618034143980201404000618c880d0500201404000618
  | 8, 3, 7 => 0x5002014040008212c618034140d0020140418c0080000d0500201404598007034020140418c0010461803414008050008a088618034140085d01404000618034140080501000104708034140080501000c906180341400805010330686180000d050600140420861705002060050100012c61844c0d050020100009461803414c8c0201404000618000140d002014040004b703414008050100090c61800002014040004112c617
  | 8, 3, 8 => 0x356905002014040006180347905002014390100080341400805010000cc718034140d002014040004c803414014040008a240618034140080400025240618034140080535c150100083245e034140080501000844c0d05034008050100083240d050020140400028844c0d00805010001046180341400804000259ec6180000d05002010004dc25703414008050100012c7080000d050020140406871703414008ba01404000618
  | 8, 3, 9 => 0x3414c9c0201404000618aa80d0500501000240618034143bc020140400061803414c980201404000618034c405002014040015b803414014042d8002406180000d0500201404000b270000d0500201404001737050022e468014040006180341400805010a2000708c940d0500201404000618a8c0d05002014040686181780d050020ec040006180341400805010780686181d80d0500201000094618034140080501012000708
  | 8, 3, 10 => 0x7c0d050020140400061805002014440100012c6183240d050022e4050100080341400805010000947180341463c02014040006180000d0b402014040006170340206005110040006180341400805010780007181d80d05034008050100081d80d0080501000104618034140d00201404000908034141900201000094618034020140400090104618034140088b010002286180000d0500201404000b5703414008050101a094618
  | 8, 3, 11 => 0xca40d050020140400061803414008050003308861803414008050101a5fc61803414008d20140400070830c0d0500201404000618034141903400805010008034640080501000104618034140080501000ca06180341400a6f014040006180000d050020141a088617034140080501000b886180341400a8101404000618000140d00213805010007034140080501049068618034140082c01000094618034140d00220c05010008
  | 8, 3, 12 => 0x3dc14008050100012c618034140080501000c68618034140140400033240618034f700818014040006180000d0500201400088717034d60500201000094618035840500201404000618034140d0020142c010008034140080501000124718034020142c01000104618034140080500022c3861803414008050100010461803414008050100046c6180000d050050101a24061703414008050101a73c618034140080526000124618
  | 8, 3, 13 => 0x34140080500022094618034d605034008050100080000d050870140400061705002014390100012c618034d6008050100010461805002014150100012c6183240d05002014040008a80341400805260040686186c80d0500201404000618a8c0d05002014000886180000d050050100024071703414190020146300061830c0d050020143901000803414008fb014040006180000d0500201000094707034140080501000ca8618
  | 8, 3, 14 => 0x3414008050e4040004b80341400805848040006180341400805010004dc6180341400818014040007080000d0080501000104707034144540201404000708034140d01801404000618a8c0d0500501000240618034140080500022c4461803414014041e00024061879c0d050340080501000886c0d050020140400061803414008050e4040004180240d0500201404000618
  | 9, 0, 0 => 0x44c0d050020140400061803414008050106300061800014008050100012c61703414008050e404000618034140080505404000618034f705002014040006180341400805110040006180341400805010002086180341400818014040006180000d05034008050100070000d008050100010461703414454020140400061803414009be014040006180000d05002010000946170353c050020140400061803414008d201404000618
  | 9, 0, 1 => 0xd050020140406861703414008050100022861803414008b9014040006181780d05002014040006180341400805010000a06180000d05002014390100070341418002014040006180000d0500201404000617034140088b014040006180341400805010000686180000d0500201404000707034d6050020140400061803414008050b0040006180341419002014040006181d80d0500201404000618034140080501000240618
  | 9, 0, 2 => 0x34140d0020140400061803414008050114e000618000c90341400805010007034140080501000088618034c405002014040006180f80d0500201404000618034140f002014040006180341400805260040006180000d05005010002406170000d0500201400088617034140080501000124618034140080501000094618a8c0d05002014040006180341400805010780006180000d05002014040007170341400805010000cc618
  | 9, 0, 3 => 0x341400805010a200061803414008050101200061803414008050100012c61803414008050100010461830c0d0500201404000618034790500201404000618
  | 10, 0, 0 => 0xd0500201404000617
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 44
  | 5 => 54
  | 6 => 64
  | 7 => 74
  | 8 => 84
  | 9 => 84
  | 10 => 74
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffffffffffffffffffffffffffffffffee5e60c7db3fd8b8c0c02bcbcb4afafcf2bf1e5e2bf9f98b9b9b5eb2e5ceb97cd9facbcbffffa806bea508fffd401ada4a07d47f83fa1fe07cb3fc8fe53fc3ffffffd65ebdffffffff597d7f8aeaff397bdff8f357fce7b7bf
  | 0, 1 => 0xfffa807ffe508fb65401fda4a00000001fffbf7824c0277fff7ffffffff0002043ffffffc000401fff500fffca11fffa803fff940ffffffc000810fb67fb10001000002bfc000d7b824d5ff012daffffffff72f3063ffffffdcf66015e5e5a57d7e79568f2615b4fc0
  | 0, 2 => 0xffaffd4000810fb67fb10001007fd5403ff52847db2a00fed2502a83c80ad0fc02a51e442b29f81fff500fffca11fffa803fff940ffffffffffffffb67fb1fda7f82e6e6d60000002e5f367800000315d5fe5256bdf1e6aff9496d7f5e5e5a57d7e79568f2615b4fc0
  | 0, 3 => 0xffffffe183a34fffffff8647467ffffffffffffffffffffffffffffffff0002043ffffffc0004015e5e5a57d7e795f8f2f15fcfcc00057f8001af70002bfe00035f9d454031a10801c32a00c612103ffffffafab463ed9fec6b69681f51500fe84a01f2ca803f94940
  | 0, 4 => 0xaf2f2d2bebf18ab47930ada7e07ffffff0c1d1a7ffffffc203a0143434b505030d40e1a1d406067ffffff8001021ffffffe00020050d0d2d4140c354b86cf52581fd19192853468c51a0c9814d0d0315d5fe72f7bff1e6aff9cf6f7eb9b9b5eb2e5ceb97cd9facbcbf
  | 0, 5 => 0xffffffebead18fb67fb1ada5a07fff6d7fffbf7ffffb67ffff7ffffea01afa9423fff5006bf92815e5e5a00010215f8f2f0000200ffffffebead18fffffffafe5a02868696a0a061aa5c367a92c0fd73736b5254b9d72f9b3d49697f8aeaff00010218f357fc000200
  | 0, 6 => 0xaf2a002bea508ab45000ada4a07fd7fea0004087ff3ffc8000803feaa01ffa9423ff95007ff9281ffffffffffffff6cff63fb4ff0c570001cbc408c79800073d8807ffd403fff2847ffea00fffe502bcbcb4afab462ad1e4c2b69681ffffffd7d7e79f6cff635b4fc0
  | 0, 7 => 0xaf2f2d0000810ab479300001007ffffffacbd7bfffffffeb2faffffffffafafcf3ffffffeb69f81fff5008000001fffa802000000af2f2d2bead18afc7978afe5a07ffffffacbd7bfffffffeb2faffffffffffffffd7af9bbf5d797fffff5a8001021ffffa62000200
  | 0, 8 => 0xaf2f2d2bebf3cafc7978ada7e057979695f5f9e57e3c9857f3f03fffeb5ffffcf3ed9f4c7f69f815e540057d4a115f8a0015fc940ffffffebebf3cfb67fb1ada7e057979695f5f9e57e3cbc57f3f300015fe0006bdc000aff8000d7f5e5e5a57d7e795f8f2f15fcfcc
  | 0, 9 => 0xfffffffffed18fb67fb1fda5a07fffffe0004087db3fd88000802bcbcb4afafcf2bf1e5e2bf9f998aeaff397bdff8605760e307b00000003fff7ef0000000fffeffeefeffe0004086fdf7ff800080111516a5254b9d1268b3949697fff5500ffd4a11ffca803ffc940
  | 0, 10 => 0xffffad4000810ffffd790001007fd5403ff52847db2a00fed2503ffffffffffffd7af9bbf5d797fffffff8001021fffff62000200ffffffc000810fffffff0001007ffd403fff2847ff2a00fff2503fffffffffb463ed9fec7f69681ffffffd7d5a31fffffff5b4b40
  | 0, 11 => 0xffffffdcbdeff5ebe6ef535a5fffffffffff68c7fffffffffed03ea3fc1fd0b403e59fe47f29681fffffffffda300400040020000ffffffc000810fffffff0001007ffffff5f5f9e7ffffffd6d3f03ffffff0002043ff9ffe4000401fff500fffca11fffa803fb4940
  | 0, 12 => 0xaf2f2d2bebf3cafdf97eafffe78000000000000024c027012c03fffffff0002043ff9ffe4000401fdbff5ffaffcffbfffbffdffff588cd075032c05826681d406582cd66aba9596c2d13350ea832c3ffffffffffffc0800080040001ffffffffffffffffffffffffff
  | 0, 13 => 0xfa8ff07f42d00f967f91fca5a057979695f568c57e3cbc57f2d03ffffffafafcf00800080040001ffffff8001021ffffffe000200fffa807ffe508fffd401fffca07fff6d7fffbf7ffffb67ffff7ff77f7fff6ffbfc0800080040001ffffff8001021ffffffe000200
  | 0, 14 => 0xfa8ff040bc82ff967f91035907ffffffee5ef7ffffffffb9edeffea3e81fd0fc03e59f447f29f81ffffffa92b5efffffffea4b6bffffffffffffff5ebe6efd75e5faad06eaa5407e2b50374a9a00f2bcbcb4afafcf008000800400018aeaff397bdfe0400040020000
  | 0, 15 => 0xfedffaffd7fe7fdfffdffeffffffffffee5ef7ffffffffb9edefffffffffffffffed9fec7f69fe1fffffffffda300400040020000ffffffc000810fffffff000100286affea0ad7ba81d7ffa80dafffffb6bfffdfbffffdb3ffffbfeb9b100eb2c000b978803acb800
  | 1, 0 => 0xfa8ff07f43fc0f967f91fca7f862babfce5ef7fa34d17729ad2ff15d5fe72f7bff1e6aff9cf6f7ff51fe0fe87f80b04cd03a80cb0fffa807ffe508fb65401fda4a06002b80e00f6060815c83841ec3bdfdfefffffffad1eec3f69fe1fffffffffffffffcfff3ffcffc
  | 1, 1 => 0x3ffa8fe3fe13f3efd46f8f7c27fffffff5f5f9e2f5f3778080003ffea01fff9423fff5007fff281ffffffd7d7e79fffffff5fcfccef7f7fbffffffefdfbfeffffffc292968454f1e43c14bc11e1e3015c00002f00201a600000d6000000aff00035ee09357fc04b6bf
  | 1, 2 => 0xaf2f202bebf08afc7910afe7e07d47f835a1f807cb3fc8d653f00000000fffdfbc126013bfffbff2b4b5a9153c792f45af247878cffffffc000810fffffff0001007ffffffffffffffffffffed3fc3ffea01fff9423fff513ffff29e0ae01f017807e0d300dc06b00f
  | 1, 3 => 0x50d0d2d4140c35038687501819fffffffffffffffffffffffffffffea01fff9423fff5007fff28000000000000000000000000000fa8fffff43ff7f967ffffca7ff86060410c1912040300042032030015c07007b03040ae41c20f61bbfbfffb7fdffbf7dfffefbfbf
  | 1, 4 => 0xffafad4000810ffe7d790001007fffffee5ef7f81000100080002bcbcb4afafcf2ad1e4c2b69f81defeff7ffffffdfbf7fdffffffaf2f2d2183a34afc797886474606060410c19120643024432323315d5fe72f7bff1e6aff9cf6f7fff5ffad7d7e79f6cff62020200
  | 1, 5 => 0xfffffffffed18ffffffffffda07fd7febff5ffe7ff3ffcfff3ff173736bd65cb9d72f9b3f59797fffffffffffffffffffffffffff5cdcdaf5972e75826681d406587fffffffffffffffffd8fffffc2bcbcb4505234ebf1e5e1406467ffffffffffffffffffffffffff
  | 1, 6 => 0x3a8a80634210038654018c242062babfce5ef7fe3cd5ff39edefffffffffffffff0c0aec1c60f61ff5ffaffd7ff9f6cff63fb4ff0ffaffd7febffc5ea66e9d7465e0000000000000024c027012c03fffea0172f1023fff5005cf620000000000000000000000000000
  | 1, 7 => 0xab2f252b6bf18ab47930ada7e057979695f5f9e57e3cbc57f3f32a97c8aad5fc0ea57e45ab2ff87ffffff8001021fffff62000200ffffffffffffffb67fb1fda5a07d47f83fa1fe07cb3fc8fe53fc3ffffffffffffffffffffffffffbbfbfffb7fdffbf7dfffefbfbf
  | 1, 8 => 0x57f9415af70002bfe501b5fffffffffffffffdbffdbfedffcebcbcb4afafcf2bf1e5e2bf9f99ffffffffffffffffffffffffffffffffebebf3cfffffffafe7e662babfd1a148863cd5ff4612903fffffffffb463ed9fec7f69681ffff5affffe79f6cfa63fb4fc0
  | 1, 9 => 0xfa8ff07f43fc0f965401fca4a077bfbfdfffffff7efdff7fffffffebff5ffafff3ed9fec7f69fe1fffffffe87fa1ffffffff94ff0ffffad7ffff3cffffd31ffffe07ffd403fff2847ff2a00fff25000000000000003f7fff7ffbffffffffffffffffff6cff63fb4ff0
  | 1, 10 => 0xfffffffffffffab47930ada7e07fffd6bffff9e7fffebcfffff33fffeb50002043ffff5e4000400b9b34aeb2d020b979a63acba0005757f80bdaff069abfe035b5ffd47f820004007cb3fc88000802bcbcb4afafcf2bf1e5e2b69f80b9b9b5eb2e5ceb04cd03a80cb0
  | 1, 11 => 0xfffa8040012e7fffd40100025ffd47f835a16807cb3fc8d652d0315d5fe72f7bff1e6aff9cf6f7ffff500fffca11fffa803fb494050d0d2d4140c350206815000187fffffe0004087ffffff812c83ffffffffffffffed9fec7f69fe1ffffffd7d5a31fffffff5fcb40
  | 1, 12 => 0xaf2f2d2b43f10afc7978aca7e07ffff83ffffe47ffffc8fffffc3ffea01fff9423fff5007fff280b9b9b5eb2e5ceb97cd9facbcbfaf2f2d2bebf3cafc7930afe7e06efefffedff7fed937d8fac3ec2bcbcb4afafcf2ad1e4c2b696815e54a557d4b975f8a50d5fc973
  | 1, 13 => 0xffaffd7febffcffe7ff9ffe7fe7fd7febff5ffe2d13350ea832c2bcbcb4afafcf2bf1e4c2bf9f81ffffffffffffff6cff63fb4ff0fa8ff06b43f00f967f91aca7e01d47fff1a1dfb9c33fffc613bfebcbcb4afafcf2bf1e5e2b69f815e5e5a57d7e79568f2615b4fc0
  | 1, 14 => 0xfffff07ffffc8fffff91fffff80002bfc000d7b80015d80001ac0303020860c8903218122191919ff5ffaffd7ff9ffcfff3ffcffcffffad6bead18ffffd79afe5a06292be8e54f7e61815d838c1ec3fffffffffffffffffec7ffffe1fffffffffda31f6cff63fb4b40
  | 1, 15 => 0x50d0d2d4152e75038687501a5f8002bfc000d7b80015d80001ac3ffffffafab4600800080040001ffffffffffffff6cfa63fb4fc0fa8ed07f437c0f967681fca6f87fffffffffffffffffffffffffda9694add5870da174a1b70f0e7fffffffffffffffffffffb4ff0
  | 2, 0 => 0x66565a96d53e764db2ce5a7a7fffffffffffffffdb3fd8d6d3f03fffeb5ffffcf0080008004000188aaf5392bdcf8b357bce5b7bfc5757f9cbdeffc79abfe73dbdffffffff5f5f9e7db3fd8d6d3f00000000fffdfbc0000003f69be1ffffffd7d7e780400040020000
  | 2, 1 => 0xc5757f9cbdeffc79abfe535b5ffffffff5f568c7ffffffd7f2d03febeb5ffafcf3ed95087f69280b9b9b594d0a10b97cd9e534140ffaffd7febffc02000200100007ffffffffffec7db3fd8fed3fc001400a005000c126013809601f5e5e5a57d7e79568f2615b4fc0
  | 2, 2 => 0x3a8a80634210038654018c242057979695f5f9e074303443a3233febff5ffafff3ff9ffe7ff9ff9fff500fffca11fffa803fff940ffffffff43fd0ffffffffca7f87ffd403fff2847ffea27fffe53c15d5c002f6b201a6ae400d6d60abe1bfa9781fead70ddea6b03f
  | 2, 3 => 0x50d5ad5415a34503ad79501b467fffd6a0004087fffebc8000803fffffffffffffed9fec7f69fe0751500c68420079fa89f1cf84fc5757f9cbcc18c79abfe73d9800000001fffbf780000007ed37c3ffffff00020437efbffc0004015e5e5a57d5a300400040020000
  | 2, 4 => 0x52bfff7ef0000286fffeffffffffffffffffff3ffcfff3ff3ea3fc1fd0ff03e59fe47f29fe1f51fe0fe87f81f2cff22000200ffffffebebf3cfb67fb1ada7e07fffffe0004082f5f377800000315d5fe72f7bff1e6aff94d6d7ff5151ffe84a6ff2ca8dff9494f
  | 2, 5 => 0xfffffffffffff5ebc421d75c007ffd47ffff29ffffea37fffe53fffffffffffffce9950863490818aeaff397bdff8f357fce7b7bfc570001cbc408c79800073d88077bfbfdfffffff7efdff7fffffe1494b422a78f20c0a4c0860f01ffffff8001021ffffffe04b20f
  | 2, 6 => 0xfffffffffffff52386a7511819fffffffffffffbf7fb77efbf3fdfb7b6bdf5cf9df3fdb3f79f9fe311100c2040003048803080800a323250a68d1802000200100007ffffffffffff81000100080003fffffffffffffedffedff6ffe78aeaff397bdff8f357fce7b7bf
  | 2, 7 => 0xfffffffffffff020002001000057979695f5f9e55a3c980080803fffffffffffffff9ffe7ff9ff9ffffffffffffffffa843fff940fffa807ffe5085ebc401d75c007ffffffffffffa91c210a88c003ffffffffffffce9950863490815e5e5a57d7e315f8f2f15fcfc0
  | 2, 8 => 0xaf7f2fabfff3fafdf97eafffe7fffffff5a16887ffffffd652d02bcbcb4afafcf2bf1e5e2bf9f995e5e5a57d7e795fbf2fd5fffcfef7f7fbffffff020002001000002b807c05e01f81000100080003ffffff0006bdfffffffc000d7fffffffffffffe1d0c0d10e8c8c
  | 2, 9 => 0xfffffffffffffc79abfe73dbdffffffffffffffe3cd5ff39edeffffffff505234fffffffd4064678aeaff397bdfe8d345dc020000af2f2d2bebf3cafc7978afe7e662babfce5ef7f81000100080003ffffffffffffc080008004097fffffffffffffffffeddffffdff
  | 2, 10 => 0xba8fa06b43f00b967d11aca7e07ffffffffffffd1a0c9814d0d017377ffd65ebdd72fbfff597d7e0008b500025ce000459c0004bfffffffdcbdefffb67fb1010100029006805401e034003401a0030000000000000152e1b3d49607e0000000000000090009004800c
  | 2, 11 => 0x5705f80bc0ff06982ee03581f8000000a0a9738000000280d2fd73736bd65cb9d72f9b3f59797ea1a1a5a828186a070d0ea03033fffffffffffff020002001000057979695f5f9e57e3cbc57f2d03ea3e81fd0fc03e59f447f29f81f51fe5fe87f87f2cff2ff94ff3
  | 2, 12 => 0xa323250a68d18a34193029a1a07ffffffffffffad13350ea832c3ffea01fff9423fff5007fff280a1a1a5a828186a040d02a00030fffffffffffffc30002071808000000000000007efffefd773f33ffffffffffffc0808bb804097f8aeaff397bdff8605760020200
  | 2, 13 => 0xaf2f2d2bebf3cafc7978afe7e61d47fff1a1dfb9c33fffc613bffffea3ffff94fc08000800400015e5eff57d7fff5f8f7fd5fcfff00052d0001a3400029780003465fd7d6b5f5f9e1d32a10c692103fffeb5afafcf3ffff5e6bf9f99ff5ffaffd7ff9ffcfff3ffcffc
  | 2, 14 => 0x5cdcdaf5972e7fdfffdffeffff80009280004080000498000080000000000000028506443fbfffe0000007ffefde0000001fffdfffffffffffffff469a2ee535a5f8840402000000081020080000000000000000003166af79cb6f7e00000000000000000000000000
  | 2, 15 => 0x3a8a80634210038654018c242066bebfdedff7f874303443a323173736bdf5cf9d72f9b3f79f9fe00000000000014bb32bc55f34fef7f7fbffffffab47930ada7e00000000a0a0618000000280c0cd43434b505030d40e1a1d406066bbf9bfeb7e5fe0400040020000
  | 3, 0 => 0xfa8ffaff43fe7f967fdffca7ffffffffe1204887ffffff841090088080009004008104000208081ffffffffffffffffff63fffff005700f80bd2ff069806e035a5fff6f6d7febbf3feffb67ff7f7ffea3fc1fd0ff03e59fe47f29fe1fff500fffca11fffa803fff940
  | 3, 1 => 0xffaff07febfc8ffe7f91ffe7f8000000000000000000000000003ffffff8d0a443ffffffe3094815e5e5a57d7e795f8f2f15fcfcc8d2d2d29abe3c0e860688746467ffffffffffff91208100490103ffffffffffffe0c0a4c0860f000000000000001fbfffbffdffff
  | 3, 2 => 0x7ededaf7d73e77cff6cfde7e7f8002bfc000d7b80015ff0001affffffffffffffffffffffffffffffffffffffffff6cff62020200c5757f9cbdeff42182a6511819d7bf97d5fff9f81000100080003bdfdfefffffffbf7effbfffffffffffffffda30bd7cddfaeb800
  | 3, 3 => 0xc5757f9cbdeff020002001000002b806805e01e034c03401ac03377f7fff6ffbff7efbfffdf7f7e00000000000000000000000000fa8ff07f43fc0f967f91fca7f87d47ffe0004087cb3fff8000803fb7febff5ff9ff7fff7ffbffffffffffffffffff6ca843fb4940
  | 3, 4 => 0x85252d08a9e3c0200020010000000000000000050a0c881450d03ffea01fff972ffff5007fff2e7f51fe0fe87f81f2cff23f94ff005700f94bc0ff069806e53581ffffd403fff2847ffea00fffe503ea3fc1fd0ff9fe59fe47f29ffea1a1a5a828000a070d0ea03000
  | 3, 5 => 0xfffa807fea508fffd401ffe4a07ffffffffffffa910350a8800c00000000000002b71e562bb9f99ffffe0fffff91fffff23fffff0ffffffffffffffffffffffffff8002bfc000d7b80015ff0001afffffffffffffffffffffff69fe021010080000002040802000000
  | 3, 6 => 0xfffffffffffff0218026011801800092800040800004980000803ffea01fff9423fff5007fff281ffffffffffffff6cff63aa0eb05cddffc0008105cbefff0001007fffffe000d7bfffffff8001afc0015fe0002040000aff80004015e5e5a57d7e781d080410e8800
  | 3, 7 => 0xa14191028a1a07ffffffffffffd7e3cbc57f3f33fffffffffffff7efbfffdf7f7fdefeff7ffffffd68f761fb4ff0fffa807ffe508fffd401afe4a07d47f83fa1f807cb3fc8fe53f03ffffffffffffd7af9bbf5d797ff5bfe5feaff87f2fff2ff97ff3
  | 3, 8 => 0xbfafad6bebf3c020002001000002b807c05e01f834c03701ac03fea3fc1fd0ff03e59fe47f29fe1f51f40d687e01f2cfa23594fc000000000012e7000000000025ffffd403fff2847ffea00fffe50173736b505030d72f9b3d406067fffffffffffffbf7dfffefbfbf
  | 3, 9 => 0x3a8a80400000038654010000002868696a0a061a81c343a80c0cffffffffffffffed9fec7f69fe1ffffff8029027ffffffe0032030000000000000a143bde28a3ffd7979695f5f9e05030104283203ffffebfffffbffffff7ffffffffff500fffca11fffa803fff940
  | 3, 10 => 0xfffffffffffff0200020fda6f87ffd403fff2847ffea00fffe5000015fe0006bdc000aff8000d7e0000000000001fbfffbffdfffffffedaffff7efffff6cffffeff8000000000000024c0277f7f7ff15d16a72f5bbf1e68b39cf6b7fffffffc685221fffffff184a40
  | 3, 11 => 0xaf2f2d2bebf3cafc7978afe7e67fffffe0004087ffffff800080377f7fff6ffbfd7af9bbf5d797ff51fe0fe87f818205720e107b0ffffffffffffffffffffd75f5f800000000000040804881040c03ffffff22a3063ffffffc8f0601ffffffb801821ffffffee10300
  | 3, 12 => 0xfffffffffffffffffffffda7f8222abfca4ad7ba24d5ff292dafd43434b505030d40e1a1d4060675e5e5a57d7e78548a0411a48400000000000000b965d11aca5a057979695f5f9e034103401a123153536b5254b9d52e9b3d49697ff51fe0fe87f81f2cff23f94ff0
  | 3, 13 => 0xfdfffdf72dbdf8000001ff5bf600000007ff37f3fffe81ffffc23ffff447ffff81abebff8001021af75ffe000200af2f2d2bebf3cafc7978afe7e67ffffffffffffffffffffffffffea3fc1fd0ff03e59fe47f29fe0000ae0000358000057200006b0
  | 3, 14 => 0x5280000c3000028600001980000000000007efffefff7ffffbcbdf4ffafff30c0aec1c60f61ffff5affffe78bd78843aeb800ffffad7ffff3cffffd79ffffe67fffffee5ef7ffdb3fd8b8c1ec015c03e02f00fc1a601b80d601ff51fe0fe87f81f2cff23f94ff0
  | 3, 15 => 0xef7f7fbffffff469a2ee535a5ffffffff5f5f9e7ffffffd7f3f33ffffffffffffd0860a99446067ffffffffffffea470d4e020000af2f7fabebfff02000200100007fffffffa16887fffffffe52d03fffffffffffffff9ffe7ff9ff9ffffffb97bdffffffffee7b7bf
  | 4, 0 => 0xc575701cbdec8c79ab9073dbd87fffffffffffffdb3fd8b8c1ec3ffffffffffffc488108404000146464a14d1a31468326053434000057d0001af40002bf800035e0002bfc000d1a00015ff0001a33ffffffffffffffff5087fff28000000000000014283220514340
  | 4, 1 => 0x85252d08a9e3c06820680342467ffffffffffffd5a281056d2503febeb5ffafcf3ff9f5e7ff9f99ffffe0fffda11fffff23fffb40ffffffffffffffb67d31fda7e07fffffe53468c7ffffff94d0d03ffea01fff9423fff5007fff281f51fe0fe87f81f2cff23f94ff0
  | 4, 2 => 0x5cdcdaf5972e7ddbefdff6dfdfd19192853468c51a0c9814d0d0315d5fe72f7bff1e6aff9cf6f7fabebffb97bdffaf75ffee7b7bf40505294140c34018286501819aefe6ffadf97faf5f377ebaf2fc11402a025009c126013809601fffffffd7d7e78bd7cddf0e8c8c
  | 4, 3 => 0xffffffffffffffffffb1fffff87fffffffffffffdb3fd8fed3fc3ffffffffffffd7af9bbc040001ffffff8179031ffffffe06b200ffffffffffffffffffffd75f5ffffffffffffffffffb77ffff7fffffffffffffffed9da87f69be1defeff7fffffe0400040020000
  | 4, 4 => 0x14140c30000000501819ffd54035f52847ff2a00d7f250357d7ff72f7bfd48e1a9d44606644040004802014283220514340fa8ff07f43fc0f967f91fca7f857979695f5f9e57e3cbc57f3f33fffeb5ffffcf17af91a75d7918a9a9b5a92a5cea974d9ea4b4bf
  | 4, 5 => 0xfffa807ffe508fffd401fffca07ffffffffffff8100010288c0cebcbcb4afafffebf1e5e2bf9ffffff5a5fffcb97fffad0ffff973fffffffffffff2a450208d24207d47f83fa1fe07ef3fecff73ff3ffffffffffffc6891086141001fff500fffca11fffa803fff940
  | 4, 6 => 0x49804e025807ffffffffffffffdb3fd8fed3fc004801400a00600800080040001defeff7fffffe9d3c5ddaebcbf05700f80bc03f069806e035807fffffffffffff9d32a10c6921000000000000000f3f513e39f09f8aeaff397bdff8f357fce7b7bf
  | 4, 7 => 0xfffad2fffe5cbfffd687fffcb9a868402a0a000281c200a80c00014803402a00f008000800400017f5f5a80010217fcfaf20002005dfcdff5bf2ff5ebe6efd75e5ffffffffffffff9d32a10808000015c03e02a00f01a601b80d0019ffff5afffda31ffffaf3fffb40
  | 4, 8 => 0x1200500280180200020010000000007c00001b8000037000003ebcbcb4afafcf2bf1e5e2bf9f99fff505fffca17fffa80ffff9433ffa8fe3fe13f3efd46f8f7c27fffffffffffff81015d80081ac3fffffffffffffed9fec6b69f81fffffffffda31ffffffffffb40
  | 4, 9 => 0xddfdffdcbdeff5ebe6ef01000000000011a10800000000461210357d7ff72f7bfc08000800400000000007ffefde0000001fffdffffffffc000810fffffff0001002e6e6d7acb973ae5f367eb2f2fefeaa01afa9422ff95006bf92800000000000001fbcffb3fdcffc
  | 4, 10 => 0xfa8ff07f43fc0f967d11fca7e03d6d697bab0e1bc3eb43ee1e1cf15d5fe72f7bff1e6aff9cf6f7e000aff00035ee00057fc0006bfffffffffffffffffffffffffff80000011a19f3800000046133ffffffffffffffebf1e5e2bf9f99ffffffffffffff6ca843fb4940
  | 4, 11 => 0xfffffffffffff02000200100007ffd403fff2847ffea00fffe503feaa01ffa9423ff95007ff9281ffffffffffffff6cff63fb4ff0fa8ff07f43fc0fdfffdffeffff8000000f3e2e580000003cdc5cf15d5fe0006bdf1e6aff8000d7fffffffffffffebd7cddfaebcbf
  | 4, 12 => 0xfffffffffffffeb47bb0fda7f87ffd4035f52847ffea00d7f250001400a005000c006001800600600000056d4a1000000015b49405cdcdaf5972e75cbe6cfd65e5fffffffe04a41bfffffff812c83fffffffffffffc1a601b80d601fffffffffffffe0400041aebcbf
  | 4, 13 => 0xef7f7fbffffffefdfbfeffffffd7979695f5f9e57e3cbc57f3f300000000000003b77ef7bfbffff5e5e5a57d7e79568a0415b4940fffffffffffff7a7d6a7dd3c39eefefffedff7fad13350ea832c2bcbcb4afafcf008000800400015e5e5a57d7e781d0c0d0020000
  | 4, 14 => 0xfffa8ffffe518fffd46ffffca0000000000000042c14ac1161e33ea3e81fd0fc03e59f447f29f815e5e5a57d7e780400040020000ffffffd4148d3fffffff501919a868696000000281c343800000315d5fe72f7bff0c00081c60200000000000000009357bc04b6bf
  | 4, 15 => 0xfffffffffffff02000200100007ffffffffffffffffffffffffffea3fc1fd0ff03e59fe47f29fe1f5bfe5feaff87f2fff2ff97ff35080d054000c050206815000187fffffe0004087ffffff8000803ffffff000234fffffffc000467ffffffffffffe040054c020033
  | 5, 0 => 0x5700f80bc018069806e0358007ffffffffffffed937d8fac3ec28c8c9420a30628d064c0860600b9b9b5eb2e5ceb97cd9facbcbfc5757f9cbdeff068206803424662babfce5ef7fc18149810c1e02febeb5afafcf2ff9f5e6bf9f985414004684200508a001184840
  | 5, 1 => 0x3a8a806342100b965d11aca5a07fd7feb5f5f9e7ff3ffcd7f3f3315d5fe72f7bfd0808a81440960751500c68420070ca803184840fffffffffffff02000208d24207d47f83fa1fe07cb3fc8fe52d00000000fffdfbc0000003fffbfffff515fffca5ffffa89ffff94f
  | 5, 2 => 0xfa8ff07f43fc0a947910aca7e062babfce5ef7f81000100080003fffffffffffffed9fec7f696815efe5f57ffe7f5fbf2fd5fffcf0000000a68508000000029a0a07d47f83fa1fe07cb3fc8fe53fc2b83ca0af0fc92b71e562bb9f980000000000001e2f3f2ef17373
  | 5, 3 => 0xfa8ff07f43fc0f967f91fca7f87fffffe0004087ffffff80008000155fe0056bdc006aff8006d7fffffffd687e21fffffff594fc000000000bc02f0000000035807ffffffffffffffdb3fd8fed3fc315d5fe72f7bff1e6aff9cf6f7fffff5affffe79ffffaf3ffffcc
  | 5, 4 => 0xffffffdcbcc1802000200100007ffffffffffff81000100080003ffffff02f20fc0800080040001ffffffffffffea470d4ea23033ffffffffffffffffffff0101006efefffedff7faf5e210ebae003eebfd5fdaff63ed9fec7f69fe00000007b7edde0000001efbdbf
  | 5, 5 => 0xc5757f9cbdeffc79abfe73dbdf82b807c05e01f834c03701ac03d15d17e52f4bfd1a68bb94d697e0ae01f017807e0d300dc06b00ffa8ff07f43fc0f967f91aca7e07fffffe05e41ffffffff81ac83c15c03e00000401a601b8000001f51f40fe85a01f2cfa23f94b40
  | 5, 6 => 0xfa8ff07f43fc0f967f91fca7f800000000000007efffefff7ed03bdfdfefffffffbf7effbfffffea1a1a5a828186a070d0ea03033af2f7fabebfffafc7bfeafe7ff80000000000006edf7effb6feffffffffffffffffffffffffffff8aeaff397bdfe8d345dca6b4bf
  | 5, 7 => 0xaf2f2d2bebf3cafc7978afe7e60000001fffb9600000007fff732bcbcb4afafcf2bf1e5e2bf9f980000000000001fbffab3fdffcc50d0d2d4140c3f179f9778b9b982b807c05e01f834c03701ac03fea3fc1fd5ff0fe59fe47f2ffe6751500c68420070ca803184840
  | 5, 8 => 0xaf2f2d2bebf3cafc5020afe4a05797968454f1e57e3cbc11e1e33bdfdfe72f7bffbf7eff9cf6f7f000a401003c010205220410780c5757f9cbdeff46980205358007ffffffffffffaf5f377ebaf2febcbcb4afafcf20c0a4c0860f0000000000025ce00000000004bf
  | 5, 9 => 0xef7f7fabebf3cefdfbfeafe7e6000000000000000015ef0001afffffffff6ffbfffffffffdf7f7fbbf9b5fb7eddfbf7cd9fefbdbfffffffffffffffffffffffffffeefeffee5ef7fefdf7ffb9edefe34b4b4a6af8f23e1a5e29f1f19b9bbf5fb2fdcfbb7dfbfedbfbf
  | 5, 10 => 0xfffedaf5972e7ffff6cfd65e5fe6bebfdedff7fe7cf5ff7befeff1495f472a7bf31e0afe1cf0f79ffffffffffffe0d300dc06b00faf2e082beb72cafc7048afe6e67f6ffd7fa1fe07efffeffe53fc3ffffffffffffc080aff8040d7e000000000000070ca803184840
  | 5, 11 => 0xffffffffffffffffffffffffff8000001fff28400000007ffe500000000000000140e1a1d406067bbfbfffb7fdffbf7dfffefbfbffededaffd77e7fdff6cffefeffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000397adde0000000e7b5bf
  | 5, 12 => 0xffffffffd7ff7ffffffffefffffffd403fff28457e280057f250000000000000000000003fbfbff02424a10518310601260430300ffffffffebffcfffffffffe7fe519100053428451a080014d0503ffea01fd09403fff5007f292815e5e5a57d7e795f8f2f0020200
  | 5, 13 => 0xffffffffffffffffffffffffffff47fc3fe1ff27ef3fecff73ff3ffffff7007b43ffffffdc20f61fffffffffffffdfbf7fdffffffaf2f2d2bebf3c878297823c3c662babfce5ef7fe3cc01039ec403ffffffffffffffff5084040001bbf100fb7c811bf78803efb900
  | 5, 14 => 0xffffffffffffffffffffffffffe2babfc454f1e63cd5ff11e1e3214800022a10221e000008f0201b11be0fa07d81b24df23e90fb0fffffffffffffffffffffffffffffffffffffffffffffffffffffffea01d658003fff5007597001ffffffffffffffffffff5fcfcc
  | 5, 15 => 0xef7a003ffe508efdd000fffca055050015a128054a28005652503fffffffffffffffffffffffffffffffffffffffffffffffffffffa8ff05c01ec0f967f917083d87ffd403fff2847ffea0080800028c8c9400020428d064c0000401ffffffb97bdffffffffee7b7bf
  | 6, 0 => 0xfffe887fff72cffff449fffee66efefffedff7fefdf7fffbefeffffffffffffffffffffffffffffffffffea075a1fffffffa80eb0ffffffffffffffffffff73dbdff7bf969ffff9e77efcbc7ffff3315d5fe72f7bff1e6aff8040401fffffffffffff5f8a0415fc940
  | 6, 1 => 0xfffffffffffffc79abfe010100510190052068050a0c881450d03fffff5ffffff3fffffe7fffff9fdbfe0ffaff81fbfff23fdfff0ea0f703f43fc0e947b90fca7f800000015f5b96000000057f3733ea3fc1d40eb03e59fe47501d61fffffffffffb1ffffffffffff0
  | 6, 2 => 0xfffed07fff7c8ffff681fffef87ffffffffffffffffebcfffff33febff5fd0ff43ff9ffe7f29fe1fff500fffca118f30000e7b100fffff07f43fc0fffff91fca7f86efefffacbd7befdf7ffeb2fafe8c8c9429a34628d064c0a68681fffdb5fffca11fffed9ffff940
  | 6, 3 => 0x35972e70000000d65e5ff797be9ff5ffe77e3dfc7ff3ff3ffffffffffffebf1e5e00404018aeaff397bdff0f052f047878cfffffffffffffffffffffffda00000001fa1be000000007e537c3ffffffffffffffffffffffffff8aea5a397bc798f352f0e7b78c
  | 6, 4 => 0xfeda807fd6500fdfd401fefca07ffffffffffffffffffffffffffffffff22a78f3ffffffc8f0f19fffffffffffff0f052f047878cfedffaf597ae7fdfffdfd65f5ffffffffacb4087ffffffeb2e80300000070010030400001c20201ffffffffffffffffffffffffff
  | 6, 5 => 0x7ffffffffffffe3cc01039ec403ffffffffffcf3fffffffffff998aeaff3803da18f357fce107b0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf03031fe0ce5df3881bbf9c9caffffffc6060007803fc018000003c3c30078fcf03f1e1e01f9f98199994e326144186cc8b8c2c2afff00001e0000fff80000000007807f83f01fe07803fc0fc03fc03f3f39c64c28830df9171858558060631819cbb8710374639395
  | 0, 1 => 0xf030007e0c000f000001f8000007e0073ffffff87fc03fffffffffffffe0000003ffffff8000001e06000fc18001e710003f39000f03ff18000000f007f8000000007e7ffc0f9fff87fffff03ffffffffffe3030003ffffff8c720001e1e1803c7e78000f000000fc0
  | 0, 2 => 0xff0ffc0000000f007f800000007f80003ff00007800000fc00000003c00000fc00001e000001f81ffe000fff8001fff0003fff000f03ff1fe0ffddf007f81f807f80666650000000061b322000000300c0c600000030e206e8000000001e000007e38000f000000fc0
  | 0, 3 => 0xffffff8183020ffffffe06060407e7e738f9fdf061bf22e30bfabc0ffc60000003c01fe00000000001e000007e38000f000000fc00fcfff81f3fff0c77ffe0637ff9fe7e739f98d11e3bf22e71b1abfffffe0780003c01fe00000001e00000fc00001e000003f00000
  | 0, 4 => 0xf0f0c01e3f0000078000007e07fffffc0c18107ffffff0003003c3c3cff87030fc0e1e1fe06067f9fff70000001f86ff88000000f0f0f3fe1c0c3fff87fffff81ff9999ac7367aef9e4cdd1cf4f5700c0c630339770000600c00720001980e006100000cc03800c20
  | 0, 5 => 0xf03ff18000000f007f8000000007e66538f9851061b322e30b0abffc0000780003ffe00001f80001e1e1800000001f8f0f0000000ffffff81e0000ffffffe07e0007ff87ffffe071fffc3fffffc0fc333328000000030d991000000180606300000018710374000000
  | 0, 6 => 0xf000001e000000000000000007f87fe00000007fe3ffc0000003fc0001ff80003ff00007ff8001fffffffffffffe00ff03f00ff0c030000c0c000c38800031c8007818003f060007800000fc000003c3c300780000001e000000000001f800007e38000fc00000fc0
  | 0, 7 => 0xf0f0c000000000078000000007ffffff8c98517ffffffe30b0a83f3f38078fcf030df910001f81ffe0000000001fff00000000000f0f0c01e00000fc787807e00007e7e738c985107fbf3ee30b0abffffffffffffc30d9917185855fffe180000001ffff000000000
  | 0, 8 => 0xf0f0c0003f1c0fc78780007e007878000f1f8e07e3c0003f3f03c0fc01f83fc73c01e007e01f801e000003c00001f800000fc000f03ff18003f1cf007f800007e007878600f1f9e0603c200303f20003ffe000fffc001fff8001ffe181e100307e78180f0800c0fc8
  | 0, 9 => 0xf03031fe0c000f000181f800007fffffc0000007803fc00000000003c00000fc700e1e0e0071f898060631819cbb80003006003900000007ffffff0000001ffffffe67e7dc00000067df3ff000000000000000000000000000000001e00000fc00001e700003f38000
  | 0, 10 => 0xffff0c0000000ffff8780000007800003f000007800000fc000003f3f39c7cc28830d9917185855ffffe30000001fffff00000000f03ff18000000f38ffba0000007f98003ff60007fe0000fff0003c0ffc7f830003c01fe07e00001ffffff03c0001ffffffc000000
  | 0, 11 => 0xffffff8c0ce5d0c366440000007ffffffffe0007fffffffffc003c03fc1f800003c01fe07e00001fffffffff80000000000000000ffffff8000000f38ffba0000007fffffc0f1f9e7ffffff0003f03fcfff60000003ff1ffe0000001ffe000fc18001fff0003f00000
  | 0, 12 => 0xfcf0e01f3f3e0fff87e07ffe787e00700f801107fc03f03fc03ffffffe0000003ff1ffe0000001f99ff4ff27fc5f86ff8bfc2ffa000cc070030800006601c00610019e62f83784e81e731de0f7097ffffffffffffc0000000000001e07fe3fc1ffbbe71ff77f39ff5
  | 0, 13 => 0xf000307e00000f000181f8000007800000f000007e001c03f0003fffffe078fcf00000000000001ffffff0000001f86ff88000000fff0007ffc000fc30001fe10007ff8003ffe0007ffc000fffc00333f3eff67fbfc00000000000001f9f9c00000001fefcf8000000
  | 0, 14 => 0xf00ff001fc03ff007f8007f807ffffffc60672efffffff18e4e57c03c01f80fc03c01e007e01f81ffffff0000001ffffffc0000000fcfce71f3fbe0c36645c616157f807e3ff007e7fe03fcfff00f03c3c30078fcf000000000000018060631819cba0000000000000
  | 0, 15 => 0xf00ff07e03fc0f007f81f807f87ff818c60672efffc0dd18e4e57c0c0c7f833977c000607e00721ffe063fff800000000000000000fcfce00000000c37e44000000787fffff0fffff81fffffc0fffffff329fffc28bfff9917fff854198000e32000018600038c2000
  | 1, 0 => 0xf000307e00e40f000181f801c8601818c60672e800000000000030000c030039730000600c00721e01fe0fc07f80000cc03800c20fff0007ffc000f000001f80000600018060072060000c01800e403c3c30078fcf0001e000001f81fe7ffbffdfffbff8fff3ffcffc
  | 1, 1 => 0x303fc1f20f19d338fe3bc9ce3287e7e700f1f9e061b3220000003f3c001fe70003f0c0007f840001f9f9c03c7e781fefcf80fcfcccf3f3d8deff7dcfcf9fa37efee800000000070e01c001c00e0e103fc00007f00003fe00001fe000001fff0007ffe1fffffc0fffff
  | 1, 2 => 0xf0f0001e3f000fc780007e7e07807f80001f807803fc00003f00000001ffffffc3fe01fffffffe618184e421d3c6760c7b93a3a6fff0318000000fff81ba0000007fffffff07feeffffffffc03fc3ffc039fff008bffe01ffffe01e1fe01f03f807e1ff00fc0ff00f
  | 1, 3 => 0xf0f0f3fe1c0c3f3f87bff9f81bffffffffffffffe1bfe2ff0bfe83f0001c7c00003fc00071fc0001f801c03e004418e00880c600af00ffffe03ffff007ffff807ff86060400c1810000300000030033f00f837c398b31c0710d8c73599f9f7fb3fdff9f7cfffefbfbf
  | 1, 4 => 0xff0f0c0000000ffc78780000007fffffc60672e800000000000003c0000078387000000000007001e1e1803c7e78000f000000fc00f0f0c01830200fc787806060406060400c18100603020030302000000000038700e000e0070709fe1ff803c7e79e00ff00000000
  | 1, 5 => 0xfff031fffc000fff81bbfff8007f87fe3ff1ffe7e03fe0ff03fe0330001c64000030c0007184001f9fff7ff3fffff86ff8bfc2ffa000cc070030800006601c006107ffff8fffffeefffffc0fffffc03c3c31f87030c3f1e1e7e06067e07fe3fc1ffbbe00ff03f00ff0
  | 1, 6 => 0x300fc072031803007e01c8063067f81fc6fe73fe7fc0ff1bfce7ffffffffffffff0000600c00721fe1ff8ffc7ff9e00ff03f00ff0ff0ffc7fe3ffc0c06641c60614000000000000007fc03f03fc03fffc0003030003ffe0000c720001f801c03e00441ff00fc0ff00f
  | 1, 7 => 0x30f040063f1c00078000007e007878600f1f9e0003c000003f0003fc0e007fc0c00fe018007f87ffffff0000001fffff00000000f03ff1fe0ce5df007f81f800000007e03801fc00003f00e003f803f3f39c7cfef83fdf9f71fdfdd99f9f7fb3fdff986cf8bec2fba
  | 1, 8 => 0xffffe1ffff0007ffff81ffff81ff8ff07feef807fc1fc07fc43c000007838703f000e01f8709ffe063fff9cbbfff0377fff395ffffff81e3f3cffffffe07e7e6601818f9f98d161c40dde71b1abfffffffff0003c01fe07e00001fffe18ffffe79e00f003f00fc0
  | 1, 9 => 0xf00ff07e03fc0f000001f8000007878600f1f9e07e3c3c03f3f33c03fc1f80ff73c01fe07e01fe1e07fe3fc07f81e71ff77f00ff0ffff0c7ffff3cffff801ffffe07ff8003ffe0007fe0000fff00000000000000003fffffffffffffe07ffffc1ffffe00ff03f00ff0
  | 1, 10 => 0xfffffffffffff00078000007e07fff863ffff9e7fffc3cfffff303f3c3000000003fde1e000000019866be321eba18633778c23d50fffff81fffff0fffffe07fffff807f800000007803fc000000003c3c30078fcf0301e100001f80199994e326144000cc03800c20
  | 1, 11 => 0xfff0000003ffffff80000007fff807f800000007803fc0000000300c0c630339740000000000701ffe000fff8001fff0003f00000f030f1fe0c0c1f000781f800187fffffc0f80117ffffff03fc03c003f01c00fe70001f807001fc01f9f9c03c00001fefcf80fc000
  | 1, 12 => 0xf0f0c0003f000fc78780007e0781ff83f07fe079c7fc0fce7fc03f0001c7c000030c0007184000199994e326144000cc03800c200f0f0c01e3f3c0c078000607e0667e7dfecff7fe0033c0f803ec03c3c30078fcf0001e0000000001e01e703c01861f80f0c0fc033
  | 1, 13 => 0xf00ff07e03fdcf387fb9f9c7fa0787e638f1fde0003300e0030803c3c30078fcf03f1e0001f9f81e01fe0fc07fb9e00ff03f00ff0000fc00003f000007e000007e01fe018f9f872e9e380dde718e543c3c30078fcf03f1e1e0001f801e1e1803c7e780000000000380
  | 1, 14 => 0xfffff07ffffc0fffff81fffff80007ffc001fff8003fc00003fc3f0f0e63e3c187f038708f83833e01fe0fc07fb9e00ff03f00ff0ffff0c01e0000ffff87807e000600018060072e60000c01800e43c0ffc7f83ff77c01fe07e01fe1ffe063fff8001e000303f00000
  | 1, 15 => 0xf0f0f3fe1fffff038787f81fff8007f8c001fee8003fc00003fc3fffffe07800000000000000001e07e63fc1febbe00f003f00fc0f00cc07e03080f006601f806107807f83f01fee7803fc0fc03fc33cfcf637bc587313e708d8b8b3e07fe3fc1ffbbe00ff03f00ff0
  | 2, 0 => 0x33030402601003041800082020781ff8c607faef803fc00003f03fffc31ffffcf000000000000018000601801c8180003006003900000000000e1c00000000001c007e7e700f1f9e0003f000003f00000001f83ff740000007e01fe01f9f9c03c7e780000000000000
  | 2, 1 => 0xc030318c0ce5dc0001800000007ff818c0f00007ffc0dd03f0003fc3c31ff8fcf3c000007e000001999941cd9eba186cc8873d3d5ff0ffc7fe3ffc00000000000007ffffffffffe07803fc0fc03fc003c00e007000c3fe01f81fe01e1e1e1803c7e78188f0800c4fc8
  | 2, 2 => 0x3fcfce73f31a23fffe7fcffe3787878600f1f9e06030200303023fc3ff1ff8fff3ff1ffe7ff9ff9ffe000fff8001e710003f39000fffffffe03fc0ffffffff807f87ff8003ffe0007ffc03ffffc03c3fffc007fff003fffe001fffe1ffe1fffff81fffff0ffffff03f
  | 2, 3 => 0xf0ff0c7e1ff3cf03f879f81fe67ff80000000007ffc01c000000300ffc7f03ff74001f807001fc07f9f9ce7e63447fffcff9ffc6fc030318c0c000c3881ba31c8000000003ffffff8000000fc03fc3fffffe00000033ef9ff80000001e1e1803c00000000000000000
  | 2, 4 => 0xf3fffffff0000787fffffff81ff8ff07feef803fc0fc03fc3c03fc1f80ff00001f807001fc1e01fe0fc07f81e00ff00000000ffffff81e3f3cf007f800007e07fffffc000000061b322000000300c0c630339770e206e8000001e0001ffc0007fe0000fff0000f
  | 2, 5 => 0xfffffffffffff0c30001c610007ff807fffe01ffffc03ffffc03fffffffffffffcc01f8072018c180606318180018710374639000c03fce0c0f1a2c38fe4431ce35679f9ec6f7fbee1c7cdd18e7f5400000000038700000000000701ffffff0000001ffffffc0ff00f
  | 2, 6 => 0xffffffffffffff038787f81819fffffffffffff9e3bf22e71b1a8ff3f39cfcc688f1df91738d8d4199994e326144186cc8b8c2c2af333358e6cf5d0000000000000781ff8ff07fee80000000000003fffffffffffffc0ffe1fe07fe78060631819cba0700070038384
  | 2, 7 => 0xfcfce71f3fbe000000000000007878600f1f9e0003c000000003fffffffffffffff1ffe7ff9ff9ffffffffffffffff0003fff000fff0007ffc0000c30001c610007fffffffffffff81c000fc0c003ffffffffffffcf1df91738d8d41e1e1803c7e001f8f0f00fcfc0
  | 2, 8 => 0xfff0f81fff3f0fff87e07ffe7ffffffc0000007ffffff00000003c3f38078fef83f1f9f01f9fdc1e1e1803c7e781fff0fc0fffcfcf3f3d8deff7d000000000000007f807c0fe01f80000000000003fffffe000c28bffffff8001855ffffffffffffe180c0800c0c08
  | 2, 9 => 0xfffffffffffffc0001803001c87ffffffffffffe1c40dd18e4e57fffffe3030107ffffff8c020238060631819cba00000000000000f0f0c01e3f3c0fc003807e1c2000000000070e00000000000003ffffffffffffc0000000001fffffffffffffffff86cc8bfc2c2a
  | 2, 10 => 0x300fc07203f803007e01c807f07fffffffffffff800cc01c00f40333fffc64fffc30dffff185ffe0019940006144000cc88000c2af03ff18c0ce5df007f8000000007800600f001e07e003c03f00300000000000003ffe1fffffe07e00000000000001f800f00fc00c
  | 2, 11 => 0xff0ff81fc0ff0ff87fe07f81f8000003f0ffff8000000fc0fffff3f3effe7c38ff0f9f1ff87876018184e0201040060c0b802022fff031fffce5d000000000000007878600f1f9e07e3c3c03f0000003c01c00fc00001e007001f81e01fe7fc07f87e00ff0ff00ff3
  | 2, 12 => 0xf333358e6cf5df0019803801e87ffffffffffff8003300e003083ffc00037b0003ffe0000dfa001e1e1e7fc38187e000f03f00030fffffffffffffc00000030000000000000000007ffffff03f3f33ffffffffffffc00199100018558060631819cbb8000300000000
  | 2, 13 => 0xf0f0c01e30200fc787807e6041fe7fff9f9fff9e3bfffe71bfffffc03ffff00fc00000000000001e1fff03c7ffe1f8fffc0fcfff000f0c0003f3c00078780007e61fe7e739f9fdf1e3bf22e71b1abfffc30078fcf3fffe1e01f9f981e1f98e3c7f781f8fcf38fcfec
  | 2, 14 => 0xcccca71930a20ff7e7dc7f7f70007ffc001fff8003fff0003ffc0000000000003cf266effffffe000000e3e7f7c00000038fefeefffffffffffff000000000000018606139080411818302e40808800000000000030e206e8c7272a0000000000000079007403d005
  | 2, 15 => 0x3fc00073f00003c70001ce3000661e1cc6c7f3e86030200303020333329cfcc68830d991738d8d40000000000001fff33fc7ff3dfc03f318c0ff5d00078000007e0781818ff0e061f8040c1fc0c0cfffc3fffff038ff1e1f1ff8e0761ff99fe3fe17e0000000000000
  | 3, 0 => 0xf00ffa7e03fe2f007fc5f807fd7fffffc1300807ffffff0410100cc0c100980400c106000208081ffffffffffffffffff03fffff00ff00f81fffff0ff807e07ffff86666538c9851061b322e30b0ab003fc1f00ff03001fe07c01fe1ffff9cfffe345ffffc8bfffc6a
  | 3, 1 => 0xff0ff07fe3fc0ffc7f81ffe7f80007e700018d10003f2200031abfffffe078c483ffffff81898901e1e0003c7e381f8f0700fcfc40c0c080183e3c0c060400606047ffffffffffff9820c000410103ffffffffffffc000000000070000000000000001fefcfb8fefee
  | 3, 2 => 0xfcfce71f31a20c77e45c636350007f8c001fee8003fdd0003fd7fffffffffffffc01fe07e01fe1fffffffffffffe00ff00000000c030318c0ce5dc00818230080887ff87c0fff9f8000000000000300c0c630339770e206e8c7272bfffffffff8000186cc8b8c2000
  | 3, 3 => 0xcff03f8dfce7f000000000000007f80600fe01e07fc03c03fc030333329c64faf83ed99f71f5f5de060631c18083e010304701011f00f307e03f40f007981f807e87807ffc0000007803fff0000000333f29c64fe8830df917185fd5fffffffffffffe000003f00000
  | 3, 4 => 0xe1c0000000000000000000000000079e4cdd1cf4f57ffc001fff030fffe0007ffe067e01fe0fc07f81e79ff77f3dff50ff00ffffc0ff0ff807ffff81ffff8003f060007ffc000fce4003c03fc1f80ffffc01fe07e01fffe1e1e7fc38001e070f0ff03000
  | 3, 5 => 0xfff0007fe0000fff8001ffe0007fffffffffffff8003c0fc000c000000000000003f1e1e01f9f99ffe060fff9c81fff0303fff390ffcffe7ff3ffefc37fc5fe17fd0007e70001fdf0003f3e0003fbbffffffffffffff0dff17e01fe1e1e1e7fc38187e070f0ff03033
  | 3, 6 => 0xfffffffffffff003800600180180019ac0007ae8000cdd0000f57ffc001fff00003fc00071fc001fffffffffffffe00ff03800c200ccfff80000000c37ffe0000007fffffc001ffffffffff0003ffc003ffe0000000001fff80000001e1e1803c7e7818000000c0000
  | 3, 7 => 0x3c183801e1e27ffffffffffff87e3c3c03f3f33fffffffffffff30d9f17d85f759e7e7b1bdfefb800f300600fd0fff0007ffc000fff800007e0007807f83f01f807803fc0fc03f03ffffffffffffff0f9f1ff87877e07fe3fc1ff83e01ff07f01ff1
  | 3, 8 => 0x3fcfce73f3fbe000000000000007e00700f801f07f803e03f803bc03fc1c00fe03c01fe07001fc1e01e000007e01e00f000000fc0000fce0003fff0007e440007fffe78003fce0007fdc000ffec003f3f3eff87030ff0f9f1fe06067fffffffffffff9f7cfffefbfbf
  | 3, 9 => 0x3fcfce00000003c77e44000000787fffff0f8f1f81ffe3fc0f1effffffffffffffc000607e00721ffffff0038007ffffffc0030030000000000000f3cfffe39efff87878600f1f9e00030000003003ffffe9fffff8bfffff17fffff5ff8000ffe0001ffe0003ffe000
  | 3, 10 => 0xfffffffffffff0000001f807f87ff8073ffe0117ffc022fffc02bc0fffe383ffffc03fff8e03ffe0000000000001fff0377fff3950fccca71f30a20ff6645c7f615000000000000007fc03ffffffff00c00030300030e20000c72001ffffffe7e6345fffffff9c6c6a
  | 3, 11 => 0xc0f080183f3c0f8787807c7e67fffffc706020fffffff1c0404733f3eff67fbfc30d9917185855e01fe0fc07f818000300600390ffffffffffffffc37fc5c61615000000000000061c40dd18e4e57fffffe0000003ffffff8070001ffffff1800001ffffffc600000
  | 3, 12 => 0xfffffffffffffffffffff807f80007ffc001fff8003fff0003fffc0c3c7f830307c021e0fe020621e1e1803c7e78188f0800c4c480000000000000fffffffffffff87878600f1f9e00000000000000030309c04020800c1817004045ff9ffcffe7fc5f8eff8bfc6ffa
  | 3, 13 => 0xffffffe31c9ca8000003ff1ffe0000000fff3ff3fffc01ffffc03fffe007ffff81e1e1e70000001e770f7c0000000f0f0c0003f1c0fc787801c7e27ff818fffe0007ffc0ddfffc003c03ff9f80ff8bc01ff17e01ff4001fe00007f80000ff00000ff0
  | 3, 14 => 0xf380000c30000786000019800000000000079c7fddfce7fd73c3cf0378fdf30000600c007201f9e18e3e7e7818600038c20000fcf0c71f3f3c0ff7879c7f7e67fffffc60672ef803fc01800e403fc00607f00743fe00e81fe00be01fe0fc07f81e000303f00390
  | 3, 15 => 0xf0f0c01e3f3c00000000000007fffffc0f18107ffffff03f3023fffffffffffff0020608c02023fffffffffffffe070f0c0000000f0fff81e3fff00000000000007fffffff000007fffffffc00003ffffffffffffff01ff07f81ff1ffffff1818001ffffffc639000
  | 4, 0 => 0xc030300c0ce40c38818031c9c87fffffffffffff803fc01800e43ffffffffffffcc0c1817204045e660631cd9cbbe79037473d395000ffc0003ffc0007ff80007fe0007ffc001f9e0003fff0003f33ffffffffffffff0c0007f84001e060631c18083e79337473d3d5
  | 4, 1 => 0xe1c00000000000007ffffffffffff80000000000003fc3c31ff8fcf3ff1e1e7ff9f99ffffe0fff8001fffff03fff000ffffffffffffff007801f807e07fffffc7360007ffffff1cf4003ffc0c7fff0107ffe060fffe023e019e0fc07d81e00cf03f00fb0
  | 4, 2 => 0xcccca71930a2cfbe7fff7dfdff81998c7067aef9c4cdd1ce4f570000c030039730e006e0c70729e1e1e7fc39dbfe770f7ff3b3b7c030318c0c041c00818230080887fe67f8ff85f87ff33fe3ff0bc330028064008830c0110184015ffffff03c7e78186cc880c0c08
  | 4, 3 => 0xffffffffffffffc37f81fe17f87ff818fffe72ef8000c0fc00e43ffffffffffffc30d9910000001ffffff03f8001ffffffc0ff000ffffffffffffffffffffc616157ffffffffffffffff322ffff0abfffffffffffffc019807e018401e1e1803c7e780000000000000
  | 4, 4 => 0x7e1c0c30000001f81819ff800000f00007fe000003f0003c3c3cff873b7fc0e1e1fe0606666060804c0201e79337473d3d5f00fc07e03f80f007e01f807f007860400f1f1e07e303c03f3e33fffc31ffffcf030d8107185811e1e1e7fc38187e070f0ff03033
  | 4, 5 => 0xff30007fec000ffc8001ffe8007ffffffffffff8000000fc0c0cc3c3c30078fffc3f1e1e01f9fffffe063fff8083fff0307fff011fffffffffffff0c478400626247807f83f01fe07fe3ffcfff3ff3ffffffffffffc30d9917185855ffe000e3e0001fff00038fe000
  | 4, 6 => 0x38803a01c802ffffffffffffffe3bfe2ff1bfe80cc01601b00740f200e807a00b9e7e7b1bdfefa180c0800c0c080ff00f81fc03f0c300440610057ffffffffffff9e38000e7180000000000000000ffff9ff3ff8df8060001819c398710070639384
  | 4, 7 => 0xfff0f3fffc0c3fff8787fff819f878003f0e000781c000fc0c0003c003007800f000000000000007f9f9c00000007fefcf80000000ffccff1ff0bf0c36645c616157ffffffffffff9e3bf2200000003fc03e07800f03fe01f81f8019fffe18fff8001ffff0f3fff000
  | 4, 8 => 0xff00f81fc03f0ff807e07f807800007c00001f800003f000003c3c3c30078fcf00e1e0e0071f89ffe007fff8007fff000ffff0033fffcff3ff1bf3fffe7fcffe37fffffffffffff8003fc00003fc3fffffffffffffc01fe00001f81ffffff1bd8001ffffffc6fd000
  | 4, 9 => 0xccfcfb8c0ce5d0c3664400000000000039f98d10000000e71b1abc3c3cff873b7c0000000000000000000fc1ffba0000003f39ff5ffffff80031a2ffffffe0006350667e738c98d1061bf22e30b1a8ff0001cfc0000ffc00073fc0000000000000001ff8fff3ffcffc
  | 4, 10 => 0xf00ff07e03fc0f007801f807e07fffffffff8f1fe3ffe3ff1f1ef00fffe303ffff0e3fff8c73ffe0000630001cba0000374000395ffffffffffffff38ffbbf9cffa80000039f9fff8000000e71bfffffffffffffffc301e100181f91e06063fc19cbbe000003f00000
  | 4, 11 => 0xfffffffffffff0c7004406300567f8003efe00067fc000fbfc0003c0001c7800003f000071f80001f9f9ce3e7f7c000fc03800fe0f00ff07e03fc0f38ffbbf9cffa8000003f3e7ef8000000fcfcfdf00fffe000ffff0e3fff8001fffffe063fff9cba18600038c2000
  | 4, 12 => 0xfffffffffffffc0079803007e807e00000f000007f800003f000003c00e007000c00e0018006006000000ffffffe0000003ffffff0cccca71930a20ffe67fc7fe17ffffffc0c80117ffffff030802bffffffffffffc30c0110184015ffffffffffffe00000038c2c2a
  | 4, 13 => 0xcf30318dece5dcfc81ba37e9ca800000000070e01c001c00e0e1000000000000033f3e7e8dfbfba1e1e1803c7e780000000000000ffffffffffffffc7ffc7fe3e3de01e78fe07f6e8003300e003080003c00000fc7000000000000001e1e1803c7e78180c080000000
  | 4, 14 => 0xfff00ffffc000fff807ffff800000000000000001c001c00e0e13c00001f803803c000007e007001e000003c1c380000000000000fffffffe1c0c3ffffffff81819f87879c000000781c3c3000000300c0c630339770000000c0000000000000000001fffffc0fffff
  | 4, 15 => 0xfffffffffffff0007e440006357ffffffffffff861bf22e30bfabc03fc1f803903c01fe07e00721e1ffe7fc3ff87e07ff0ff03ff3f000f07e000c0f000781f800187fffffc00000007fbf3e0000003fffffe000030fffffff8000067ffffffffffffe0000f0c000033
  | 5, 0 => 0xff00f81fc0000ff807e07f8007ffffffffffffe0033c0f803ec3ccccd63033977cf266e8c7272a1f999ce3e614418ecc8b8c6c2ac030318c0ce5d0000000000000601818c60672e80000000000e00ff3f39cfcfef8ffdf9f73fdfdc1e1e1803c6240188f0800c4c48
  | 5, 1 => 0x3fcfce73f31a2fffffffffffffff87fe00f1f9e7fe3ffc03f3f3300c0c6303397400000000000001f9f9ce3e634418efc8b8c6c6afffffffffffff0000001ce36357807f83f01fe07803fc0fc00000000001fff39740000007ffe72bffe014fff8045fff008bfff00a
  | 5, 2 => 0xf00ff07e03fc000078000007e0601fffc607fff80000000000003fffffffffffffc01fe07e000001f9e1c03e7e7c1fef0f80fefce0000000e6cf5d000000039e9eaf807f83f018407803fc0fc03080303c20060fc80301e100181f900000000000001e7f3f7ff3f3f7
  | 5, 3 => 0xf00ff00c03f40f007f803007e87fffffc0f80117ffffff031802803fffe007fffc00ffff8007fffffffff0007e01ffffffc000fc000000001fc03f000000007f807fffffffffffff8003f00e003f83c0c0c63833977ce206e8e7272bffe000fff9c39fff0073fff384
  | 5, 4 => 0xffffff8c0c00000000000000007fffffffffffff8040c11c04047fffffe07f00fc0000000000001ffffffffffffe0060c0b802022fffffffffffffffffffe000000667818fece72e8618000e308003ccffd7f9bff77c01fe07e01fe0000000fb3fdfe0000003efbfbf
  | 5, 5 => 0xc030318000e1cc3881ba01c1c27ff81fc7fe03ffffc0ff1ffc07c3fc03e07f00fc3fe01f81fe01e1fff9f03fe37e1fffcfc0ffc6ff00ff07e03fc0f007f800007e07fffffc0fe01ffffffff03fc03c3fc03e00000003fe01f8000001e01e00fc00001e00f003f00000
  | 5, 6 => 0xf03ff1fe0ffc1f00ff83f80ff880000000000007fffffffffc00300fcc6303fd770e3e6e8c73fabe1e063fc38083e070307f030110f0fce01e3fbe0fc7e7c07e7f7000000000000067df3fffbefeffffffffffffffc3fdf9f71fdfdc0000000001c380000000000000
  | 5, 7 => 0xfcf0e01f3f3e0ff787c07f7e70000003ffff9e0000000fffff303c3c3007838703f1e1e01f87080000000000001ffff0f3ffffccf0f0f3fe1c0c3f3f9fbff9f9fb801800c00600e81c401d00e4017c03fc1f87ff0fc01fe07e07fe7fffffffffe3c7f8fff8ffc7c7b
  | 5, 8 => 0xf0f0c01e3f3c0fc000007e000078786000070e07e3c3c00e0e133cfcf630339773f3e7e8c7272a0000000001c000000000000380c030318c0ce5d0000000000000781ff8ff07fee8003300e0030803c3c30078fcf000000000007000000000007ffe0000000000fff
  | 5, 9 => 0xcf3f3d81e3f3ccfcf9fa07e7e600000000000000003fff0003ffffffffff67fbfffffffffdf7f7f99f994fb3e1459f7cc8befbc2affcffe7ff3ffefff7ffdfff7ff667e7dc60672ee7df3ff18e4e54303020060f8f03e181e01f1f199999f4fb27dc5986cf8bec2fba
  | 5, 10 => 0xfffcca71930a2fffe645c61615661e1cc6c7f3ee7c70fd1be7e770000c030039730e006e0c70729ffffffffffffe1ff00fc0ff00f0f0c0801e30200fc604007e6047e67fd3f01fe07e1bfe2fc03fc3ffffffffffffc001fff8001ffe000000000000078efc8b9c6c6a
  | 5, 11 => 0xfcfffbff9ffffffbffffffdfff8000003ffe0000000000fffc0000000000000003c0e1e1fe0606799e063fb39cbb9f70377efb395fcccca7f930a2fc36645fe16157ffff8fffffeefffffddfffffd7fffffffffffffffe06efffe72a0000001819cba0000000639395
  | 5, 12 => 0xffffffff93fe2ffffffffe17fd7ff8003ffe00007e000003f000000000000000000000007ffffff8060631819cbb8710374639395ffffffffe3ffcfffffffffe7fe799800073600079e40001cf4003ffc001f800003ffe0007e000001e1e1803c7e781f8f0f0000000
  | 5, 13 => 0xcffffffdfffffcfffffff7fffffe07fc3fc1ff07e03fe0ff03fe3fffffe3003903ffffff8c00721fffffffffffff9f9f3f46fdfdd0f0f0c01e3f3c038003801c1c2601818c60672ee1c400018e4003fffffffffffffffe000000000199e000fb380019f70003efb000
  | 5, 14 => 0xffffce7ffffbeffffe7dfffff7601818c00070e61c40dd00e0e1000000000000000e000000700018019e0f807d81800cf03e00fb0ffffffffff0a2ffffffffffe157ffffffffe72effffffffffce57ffc001c640003ffe0007184001fffffffffffffffffffc0fcfcc
  | 5, 15 => 0xcf30000dec000cfc800037e800000000000000000000000000003fffffff83ff77fffffffe73febffffff1bdfefbffffffc6fdfddf00ff00c00e40f007f803001c87ff8003ffe0007ffc0000000003ccccd60000003cf266e8000001e07fe31819cbbe71ff74639395
  | 6, 0 => 0xfffc087fff020fffe041fffe04601e78fe07f6ee1c73ddf8e7ed7fffcf7ffffdf7fffe7efffffbbffffffe006101fffffff800c20fffffffffffffffffffe31c9cae79f8606f7f9e67e7c3c1bf7f3300c0c630339770e206e8000001ffffffffffffe1f800000fc000
  | 6, 1 => 0xfffffffffffffc3881ba00000078019807007a07800cc01c00f43fffff1ffffff3fffffe7fffff9f99fe0ff27f81f86ff03fc2ff0c00f300c03f40c0079803007e800000000f1f9e000000003f3f33c03fc1c00c203c01fe07001841fffffffffff81ffffffffffff0
  | 6, 2 => 0xfffcc07fff080fffe601fffe107ffffffffffffffffc3cfffff33fc3ff1f80ff03ff1ffe7e01fe1ffe000fff80018710000639000fffff07e03fc0fffff81f807f8667e7df8c985167df3ffe30b0a80c0c100183c700f060e0078789fff994fff8001fffcc8bfff000
  | 6, 3 => 0x71930a20000001c6161567879e06f1fbe67e3cfc1bf3f73ffffffffffffc3f1e1e00000018060631819cba0700070038384fffffffffffffffffffffff8000000003f01fe00000000fc03fc3fff3efffffbfffff9fffffff7f8060001819c398710070639384
  | 6, 4 => 0xfcc0007f90000fc30001fe10007f9ffefff7ffeffe7ffdfff7ff7fffffe0003873ffffff8070709ffffffffffffe0700070038384fccffa71930a2fc37fc5c616157ffffff8c80007ffffffe30800300000030000030000000c00001ffffffe3e7f7dfffffff8fefee
  | 6, 5 => 0x7ffffffffffffe1c400018e4003ffffffffffcf3fffffffffff998060631801c818710374600390
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 105 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 105 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 811 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 811 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 811 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 811 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 10 0) :: stateWiresD n (ids >>> 10)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 10 0) :: stateWiresS n (ids >>> 10)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 21
  | 7 => 460
  | 8 => 345
  | 9 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xe74f12acdbbf686bd0ba547acab14746c18e893eb9d929f3b413af20b2a1e8dda810f9e584b65c8776c816c36e011ae86aa94750657c148a556c29df3fbb8b1c3a267840212a44200f2378cb0cff195400f4df22
  | 7, 0 => 0x274327e326dc20742604191424a1ae6b23283cb8224177ba2199a33a21944118218d5db12111477620d44a15200418631f7ed8bb1de7cc691dc54bbf1d4ba48b1cf51ab41caf01861c39af881bde84e51b0b40491ac9611a1a8af6b4199cc2f118de981818734bb317846118175861371720c066171fe5ec16d9da46167371761451c20913a9910b137d159a12a9864312462f1e118dea880cff68d80b1c73410a6e173a09d1cbb009a77f17098bc15f0891d3ec084799070821f78a07fdaa740796f16d0754c31706f32c2d0630f1ee05b2248e05adbcb60587632c05521b8604c274a202dd727602d6b59702ca036001f7827101a834d5010c7b6f00e34541
  | 7, 1 => 0x4aa6d8864a99815b48eba98648a6f8554754165347495d3245553f88446cccf243258224428ebcaa428905764231445a421dfd1941dca50e40f555e2404af731402ec0493ffabab13ea76fab3e02b9c43dab0aa53c5a87423c41388d3b77e5f6386169bc3812d84c379768c2352f18a33526312035136af3342ef2dd34169700341521d83382461d33215d39331534613248331731d1dc0f31c618b530f8a76830c1874830be633530790b92305d900f2fc963242f3605002e8af46c2e69e6642ddb2bc12dd621082dc727c82d59d1b12d0125432c59084e2be8b1b12ba14e5f2a5c92ff2a2fc9032a11350a29e348752890f6602866c5e227b71d742763fe5f
  | 7, 2 => 0x69374aad6834ef7c679d2e7c677801c767292f50662b2c4165e238a964b7501c6494b5b0640b0b2163ede77363e9474d63e67dd563e0daa363d7187c633afe7f6333ab206310ce0162981dbd621c3cdc61c56d4a61434f346075211c601628c45f57bf115e7a70745e21f32a5e0928005d343a3d5c9ba9595bc1c96e5b8cfa695b5bdba75acaf7bb5aa9b1995a8e698a5a85d80d5783654a577cac465660ed8c556c29df54ff352254b847d454b7c9be5497707f547ddd8e5476faa3542a6fd25409d5f75281be2b52339a1451b27c0b516bab8250833f63506e1bf95004d0004f794c924efcab694e2db7b74c30b8a94bdef1464b8939094b07b1ca4acb698b
  | 7, 3 => 0x87ef607b867edc2c85dbc1bd85ad787d858d57f88556118284d9770084ba957084875f8e847892e48450025c8416769f8415ca2183e6ada883b5fb24828f9701815d8ac98159c9f07ff077797fefb15a7fd5b3f67f962de77eea365f7ebd748f7e0913087d7f39fa7d6d98b07cfd474b7c64cf447c5d75767c0430ef7bf0e1537b8712767b6994847afae88b7a7d515179f6d084791eaff3787226e7786f453978273e62781e80ad777d8509771bb92a75f9ddf475b65fd375ae762f744b2fc673bfa588736d6e9f73691db5727fd65070f82e5c6e87f4876e21c6c16e1219f96dc9ac696d80e6b96cf2899a6cab3c426c1d50d16bf320536af3971569d14857
  | 7, 4 => 0xb09e25f0b03607c1aff01394afe962b7ae7c3ac0ad71a34fac5bd2c7ac013418ab3b19a6ab392a54aaaa1b96aa9ffc77aa47e8fcaa313ca1aa1d5a1ca8d2b317a81cbdcfa743bb96a68b9523a610798ba5fa450da4050625a363877ba257c8cfa1dd5d1fa1c4a1e3a1bba7cca1a089eca18251f9a1252af4a0d8e4b1a025d6c49f9ed0dc9e814a4f9de572829d65f69e9d0238fa9ce06c6b9ba497f59a9a9c9d9a6727909a5e93519a1ae87b99a96ef698fc081598b731ef988b170a98053683979656a29695d39b95100f3095099b7f93b6f3a192bfb6279058e3418eaf71d78d9ed34a8cef61e18c5bedf68b5e6f088b313f378ad0161b8abfe65b887a3a62
  | 7, 5 => 0xd130158dd11b6374d0f9b3c2cfd514a5cfa81127cfa78bf2cf1ff9efcf1dfca2ce94092dcd3d5fe9cd12eb77cbbbebbacb10e67eca351ed0c926dd4dc8975266c829e1b2c7d6f5bac70458cbc6d8a02ec6a3567dc6745f39c647bb61c61e73d1c5848473c5786091c577fa23c55a2346c5321e52c37f223bc325296ac2931cfdc286c8d3c25b0dedc0d4ca20bff17c52bfcbdab7bf96f89dbe31eb63be1b4ed0bbe8538dbbaadb1ebb65c3acba9b00b4b7df36a2b7c9a695b710088cb69d1d95b69d0daeb655174ab5ffd66bb5f12616b5c738d6b5a4d64fb5422f97b3dc40a1b398956eb32cc1a4b2c888ccb2998481b2754e97b23fc7a6b0f637fbb0b58761
  | 7, 6 => 0xf905cab7f8df323ff85763bff83d70a7f7335d8ef69ecdfdf6434feef5edb246f5c9ffdaf5bee625f5aa601df4b52652f44186f1f3bf6d37f3b27306f2facd6ff19545e5ee5c41c7edbd5e8cecb0f16ce94ebbafe92d4776e918d9f8e89c7ef3e85b1d81e668c321e635b6a6e5d3c32de48d0c5be3f6a68ee3bc4c74e38016cee2ad2a9ae290784cdfc005fcdedfcd84de2a1898de2370f6de12c691dcd3cf97dbef145fdb78bcafdb368354db245402dad51e53d9c529f5d972d370d91e700dd8ecfbaed72e01d5d70669b1d70629ebd633f60ad59032fad5669d3bd5253127d50dcc4dd4a27a0dd44340ccd43ee6d4d32c3700d1de159bd15acd80d13922fd
  | 7, 7 => 0xffd7375effa11d82fe9a5094fe3e28e3fd9c6aa0fd903369fc59ec52fbac7233faa06856fa227f4ff9be4f4df982b92f
  | 8, 0 => 0x2763fe5f2603f20d2337f35b2301d1c9224177ba21eb7d352197367120e76f151f6c42e51f1de2f31d6cc1251cca14431bfa5e071b87837d1b676a4e1b097c1b1aea0a4d1a8a871e19d9378518391aa417f80b7217beeb92179e92531795e897165c071915dc6f6415c9f8f4153db50e143b447a13e03d401383d22813753dcd1203cd3d11f56dd8118dea88113370610fccaf800ebf39420ebc67fb0dd52f760c0d30c80bfe0a830a79ceff09b19a3509362f25090539cd089092cb087bdfb40833f08107c4f17b074f616d06f173f90630f1ee0542e9eb05008d0904d9263803c2c1ef0335e21d02ca036002aad2c502364b0c02073845019a688e01203cb5
  | 8, 1 => 0x5c746d025a659f515783654a5709eed657071c3856bc14ea55ce8c7e55ca6f1f550926415497707f5259d3f65169f3c250a5f51e506e1bf94e2db7b74d654bd94d24897f4b68370a4a13c571493fdda948729a87475dbbe84732c7a146710d20451890474464ac9d43007ac441a5e61041270551402ec0493ff68f7c3f2081f13ea9d6383e8e344a3e70b6583e5133443d4653de3cecc7523c4fa66a3bef7fd43ab9038339dce9fb38b59803378e462f376d5ad836e56d9c3674907336703f89360b263134f24128343d60ba340a2dc33380ffa73375fbca326090e231caa44b3011811f2f2a78582efa42272e8161812dc2dfc42d35ae4d2b6edaf12b61d085
  | 8, 2 => 0x8fd5b8278ed83cbc8dbb17a38d7050208d2efb318cf5db518ca08ee28acae67e8a31c0758955c91a887fc317878bfb77873abcfc85ab354485618e778556118283f51b858216ab9881825f16815d8ac9805cdfa17f4e6f717d7af2fe7c5139427bf5a68f7b9511f57b8712767a915ed1791f4af378bbf1df789c2ad678684b4e781bbe88769239d87656ba3b758352767546e97a74b531aa7432ac4a73f5bfea73d65445736d6e9f71a4fca76ffb47d66fdeeb236efb5b9c6ecbe70b6db13d6a6d7021b169dfb6346992b6f76990f250698745fb6905f1de687be4eb670c27f96633c4bb63e0daa3632cf89862c0d36d621093cc619d587e5d220a4f5cd9d496
  | 8, 3 => 0xc28895cfc25b793ec25433c9c24a4dcbc23db30dc1da9248c1a17268c1162fb5c036677ebf932072bf203be4bd29a123bc493651bbe65413bb055daab94a71c2b8d96746b87c35b6b873dd03b6c6f64cb3a73663b2f317fab2ecfe63b270e6dfb23fc7a6b229dd29b1b9b89cb1835a13b12b8a76aec60e88ace824dbaba72f48aaaa1b96aa913bfaaa8f5ebaaa83b7faaa179779a854886da7451c10a6c36e48a68b9523a390573ea2856c099ea809f79e7fde839e2ebeaa9d88b8ae9d74f3089c702a6a9c2db84899563c299953801d9856c76d973ed5bb9710f95095cf9faa95a5e4029422854893ed392e92e93b1e92b76c1d92271bc392251e76904481bd
  | 8, 4 => 0xed407379ed2e727aec49cb77eb937f53e8ec87bde7919837e6dbec66e6c9add1e6b6c017e682d354e548998ee3e7eb29e3db6be9e086faa7e052c65fe04e20c1e02ff8c6dffc3c88dff6d8e6dfdc66f4dfb9ecf3df995cf2df7e4a35df4c7c1bdec9a6b6de2301cddd4e61d9dbed6b78db78bcafda67937eda3bba91d9ce1a0cd85ec19bd6f86189d64c5e49d54d50f2d51ac2fbd4950c5cd3803890d2cc32a8d292fa8ed220727dd12c9509cf1ff9efcee4c0d7ce88a557cdfdc547cd75390ecd3d5fe9cd087d4bcbf8a2e1cb166e46cad798a1cacc134fc9d63b18c93813c2c83e8c00c8056c20c7b2b977c74fc98cc665ab70c65b5b62c4fea445c2f82f95
  | 8, 5 => 0xff4ee851fef3f0d1fea82cddfbb07c3ffb4c7a98fae06f9dfad91c3efa8ae9a3fa6270ccf9cf5244f98822def8213c27f7e6f7f4f7071055f6201f8df412b20ef4062968f3481209f1585dc2f11ca230f0cb414af0ca0198ee43f5cfed85d66ced4cb68c
  | 9, 0 => 0xdec9a6b6904481bd6992b6f73f2081f131caa44b19d9378513753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x3210c200001202020042040590a61004314c20000190200004204040000000000c8100002102020042040400840808010810164218400000000029886100001081010019020000420404008408080108101
  | 7, 0 => 0x200000008000108000000001000000000000000000000010000000100004200000000000000000000000020002420000000000000000000000001000000040000000400000008000000000000000000000080000000000000010001c200000000080005080000000000000c20000000000000000080006100
  | 7, 1 => 0x2c200003204000003080000000000000000200000000000908000000000000000020000000800070800000000100190200000000000000000800161000000c2000000840000000000000a1000002c2000042040400000000000000100000004000000000000000800000000000000200000000000000100000000
  | 7, 2 => 0x40004840000000008000e10000000004002404040000000000000010001c20000058400000000100000000000000040001840000000010014c10000000004000184000005080000c81000000000400000000000000100000002002182000000000400000000000e1000000000400000008000000100000000
  | 7, 3 => 0x4000000000001080000000000001c20000038400000000080000002000000000000000400000008000210000004200005304000000000000161000000000000008400000000080000001000000020000000800000010000000200298200000000080000000000000010000000000000008000000100000002
  | 7, 4 => 0x1c200000000040000001000c8100000000040000000000030800000e100000000000043040000030800001210000000000000000080000000800c81000000000000018400000b08000000002002182000000000400000000000000000000004000284000000000000000010021020200000004008608000000002
  | 7, 5 => 0x64080000000020000000000018400000000000000001000042000000000800000008000000000000004000000000000000800000020000000400000008000000100000001000000000000000800000008000000000024200004304000064080000000010019020000000008000308000000001
  | 7, 6 => 0x484000007080000000020000000400000004000000000000000000000040000000800000008000610000004200000000040005080000000020000000400000000000b080000c810000000000000000000000000000000010000000200000000000b080000000010000000400000000000108000000002
  | 7, 7 => 0x142000000000800000008000000000000002000000000000000800000010029820000048400000000000000002000000020000000800000010000000200000000000384000000001000c8100001902000000000000000000000a1000002c200005304000000001000000000000000000000008000000100000000
  | 7, 8 => 0x40000000000030800000000100000002000000040000000000000010000000000000008000b0800000000000000000000000080000001000000000000420000000004000000100000000000000000000000000000010000000100004200000000040000001000021000000000200000008000000080000002
  | 7, 9 => 0x4200000284000000001000000020000000000028400000b08000000002000142000053040000000000000000100190200000000080003080000000010000000000000008000000000000001000000020003840000000008000000200000002000384000000000800000020001420000430400000000100006100
  | 7, 10 => 0x420000000000000000100000002000000040000000400000008000000200000002000000080000000800000020000000400000000000000000000002000000000000000800000008001210000000004000384000000000800000010000c200000484000000001000000000000000200000000000908000000000
  | 7, 11 => 0x32040000640800000a100000000000005840000000000000e100000000040000000000000010000000200000004000000000000001000000000000c20000430400000708000000000000000020000000000000008000000100000000000000040000000800000010000000200000004000308000000001
  | 7, 12 => 0x80000000800000010000000000000008000000080000000000242000000000000000000000000000000000000284000000001000000000001c2000000000000000008000000100014200000484000000000000000020000c200000584000000000000000000021820000058400000000000000002
  | 7, 13 => 0x1420000028400000000080000002000000000002840000030800000000200000002000000000000001000000010002c2000000000000000000000000200000004000084000000000000000000001c2000000000800000000000000100000004000000040000001000121000000000200000004000108000000000
  | 7, 14 => 0x800090800000000000024200000000000009080000000000002c2000003840000a608000000000
  | 8, 0 => 0x14200000000080000000000000020000000400000000000000100000000000000040005840000000000000000100000002000000040000001000000000000000400000000000000100000002000000000000000400000000000000200000004000000000000000000000020000000400000004000000100000001
  | 8, 1 => 0x1000000000000000000000000000000080000001000000020000000400000000000210000004200000000000000001000000000000000200000000000000000000002000000000004840000000000000000200000002000000040000000000000000000000200000000000000080000000
  | 8, 2 => 0x9080000000000000000400000008000000100000000000000000000000000050800000000200000004000000000000000000161000000000000000004000000100000000000000000000000000070800000000000000002000000080000000000061000000000000000008000000000000000
  | 8, 3 => 0x21000000000400000000000000080000002000000000000000000000008000000000004200000000000000000000000010000000000000008000000080000002000000020000000400000000000000200000004000000000000000000000010000000400000000000000080000000
  | 8, 4 => 0x80000000000000000000000000000008000000000000002000000000000000000000000000000100000002000084000000000800000000001c20000000008000000000006100000142000000000400000000000e1000002c200000000000003080000000010000000000000004000b08000000001
  | 8, 5 => 0x2000184000000001000000010000000000048400000000080000000000000000000000000000000000000200014200000000000007080000000000000000400000000000308000000000000000020000000400000010000210000000002000000040000000000000000000000000000004000000000000001
  | 8, 6 => 0x4304000000000000000000000000400000000000000080002100000000000000000800000000000000200000000000000040000001000000000002420000000008000000000000000000000000000000000000000000000200000004003204000000001000000020001c20000000000000708000000000
  | 8, 7 => 0x40000000000000008000a1000000000400000000000908000000000000000040000000000000000000e10000000000000284000000001000061000000000400000008000000080000001000000020000000800000010000000100000000000000080000000000000010000000000000004000000000016100
  | 8, 8 => 0x400000000000000100000002000000000000000400000010000000000000002000000040000000800021000000000000000008000000100000002000000040000000000000010000000000000000000484000000001000000010000000200000000000308000000001
  | 8, 9 => 0x40000000000000008000000200000000000284000000000000000010002c200000000080000000000000000001c20000000000000b080000000020000000000018400000908000000000000000040000000000000000000000100000000000000040000000000000000000000000000004000508000000000
  | 8, 10 => 0x5840000000010000000000000004000000080000001000000000000000400000008000000080000001000000000000000800a60800000000200000004000000040000001000000000000000000000000000000000012100
  | 9, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_63 roots_63 8 s ws hint
  | 1 => checkCutEntry dom_95 roots_95 7 s ws hint
  | 2 => checkCutEntry dom_125 roots_125 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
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
private theorem z5_80 : ∀ i, 80 ≤ i → i < 84 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 80 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 84 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80)))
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
private theorem z6_576 : ∀ i, 576 ≤ i → i < 578 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 576 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 578 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)) (range_split (range_split z6_208 z6_224) (range_split z6_240 (range_split z6_256 z6_272))))) (range_split (range_split (range_split (range_split z6_288 z6_304) (range_split z6_320 z6_336)) (range_split (range_split z6_352 z6_368) (range_split z6_384 (range_split z6_400 z6_416)))) (range_split (range_split (range_split z6_432 z6_448) (range_split z6_464 (range_split z6_480 z6_496))) (range_split (range_split z6_512 z6_528) (range_split z6_544 (range_split z6_560 z6_576))))))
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
private theorem z7_592 : ∀ i, 592 ≤ i → i < 608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_608 : ∀ i, 608 ≤ i → i < 624 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_624 : ∀ i, 624 ≤ i → i < 640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_640 : ∀ i, 640 ≤ i → i < 656 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_656 : ∀ i, 656 ≤ i → i < 672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_672 : ∀ i, 672 ≤ i → i < 688 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_688 : ∀ i, 688 ≤ i → i < 704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_704 : ∀ i, 704 ≤ i → i < 720 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_720 : ∀ i, 720 ≤ i → i < 736 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_736 : ∀ i, 736 ≤ i → i < 752 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_752 : ∀ i, 752 ≤ i → i < 768 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_768 : ∀ i, 768 ≤ i → i < 784 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_784 : ∀ i, 784 ≤ i → i < 800 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_800 : ∀ i, 800 ≤ i → i < 816 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_816 : ∀ i, 816 ≤ i → i < 832 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_832 : ∀ i, 832 ≤ i → i < 848 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_848 : ∀ i, 848 ≤ i → i < 864 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_864 : ∀ i, 864 ≤ i → i < 880 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_880 : ∀ i, 880 ≤ i → i < 896 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_896 : ∀ i, 896 ≤ i → i < 912 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_912 : ∀ i, 912 ≤ i → i < 928 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_928 : ∀ i, 928 ≤ i → i < 944 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_944 : ∀ i, 944 ≤ i → i < 960 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_960 : ∀ i, 960 ≤ i → i < 976 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_976 : ∀ i, 976 ≤ i → i < 992 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_992 : ∀ i, 992 ≤ i → i < 1008 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1728 : ∀ i, 1728 ≤ i → i < 1744 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1728 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1744 : ∀ i, 1744 ≤ i → i < 1760 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1760 : ∀ i, 1760 ≤ i → i < 1776 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1760 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1776 : ∀ i, 1776 ≤ i → i < 1781 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 1776 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1781 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208)))) (range_split (range_split (range_split z7_224 (range_split z7_240 z7_256)) (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320))) (range_split (range_split z7_336 (range_split z7_352 z7_368)) (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432))))) (range_split (range_split (range_split (range_split z7_448 (range_split z7_464 z7_480)) (range_split (range_split z7_496 z7_512) (range_split z7_528 z7_544))) (range_split (range_split z7_560 (range_split z7_576 z7_592)) (range_split (range_split z7_608 z7_624) (range_split z7_640 z7_656)))) (range_split (range_split (range_split z7_672 (range_split z7_688 z7_704)) (range_split (range_split z7_720 z7_736) (range_split z7_752 z7_768))) (range_split (range_split z7_784 (range_split z7_800 z7_816)) (range_split (range_split z7_832 z7_848) (range_split z7_864 z7_880)))))) (range_split (range_split (range_split (range_split (range_split z7_896 (range_split z7_912 z7_928)) (range_split (range_split z7_944 z7_960) (range_split z7_976 z7_992))) (range_split (range_split z7_1008 (range_split z7_1024 z7_1040)) (range_split (range_split z7_1056 z7_1072) (range_split z7_1088 z7_1104)))) (range_split (range_split (range_split z7_1120 (range_split z7_1136 z7_1152)) (range_split (range_split z7_1168 z7_1184) (range_split z7_1200 z7_1216))) (range_split (range_split z7_1232 (range_split z7_1248 z7_1264)) (range_split (range_split z7_1280 z7_1296) (range_split z7_1312 z7_1328))))) (range_split (range_split (range_split (range_split z7_1344 (range_split z7_1360 z7_1376)) (range_split (range_split z7_1392 z7_1408) (range_split z7_1424 z7_1440))) (range_split (range_split z7_1456 (range_split z7_1472 z7_1488)) (range_split (range_split z7_1504 z7_1520) (range_split z7_1536 z7_1552)))) (range_split (range_split (range_split z7_1568 (range_split z7_1584 z7_1600)) (range_split (range_split z7_1616 z7_1632) (range_split z7_1648 z7_1664))) (range_split (range_split z7_1680 (range_split z7_1696 z7_1712)) (range_split (range_split z7_1728 z7_1744) (range_split z7_1760 z7_1776)))))))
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
private theorem z8_352 : ∀ i, 352 ≤ i → i < 368 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_368 : ∀ i, 368 ≤ i → i < 384 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_384 : ∀ i, 384 ≤ i → i < 400 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_400 : ∀ i, 400 ≤ i → i < 416 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_416 : ∀ i, 416 ≤ i → i < 432 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_432 : ∀ i, 432 ≤ i → i < 448 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_448 : ∀ i, 448 ≤ i → i < 464 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_464 : ∀ i, 464 ≤ i → i < 480 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_480 : ∀ i, 480 ≤ i → i < 496 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_496 : ∀ i, 496 ≤ i → i < 512 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_512 : ∀ i, 512 ≤ i → i < 528 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_528 : ∀ i, 528 ≤ i → i < 544 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_544 : ∀ i, 544 ≤ i → i < 560 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_560 : ∀ i, 560 ≤ i → i < 576 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_576 : ∀ i, 576 ≤ i → i < 592 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_592 : ∀ i, 592 ≤ i → i < 608 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_608 : ∀ i, 608 ≤ i → i < 624 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_624 : ∀ i, 624 ≤ i → i < 640 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_640 : ∀ i, 640 ≤ i → i < 656 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_656 : ∀ i, 656 ≤ i → i < 672 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_672 : ∀ i, 672 ≤ i → i < 688 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_688 : ∀ i, 688 ≤ i → i < 704 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_704 : ∀ i, 704 ≤ i → i < 720 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_720 : ∀ i, 720 ≤ i → i < 736 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_736 : ∀ i, 736 ≤ i → i < 752 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_752 : ∀ i, 752 ≤ i → i < 768 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_768 : ∀ i, 768 ≤ i → i < 784 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_784 : ∀ i, 784 ≤ i → i < 800 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_800 : ∀ i, 800 ≤ i → i < 816 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_816 : ∀ i, 816 ≤ i → i < 832 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_832 : ∀ i, 832 ≤ i → i < 848 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_848 : ∀ i, 848 ≤ i → i < 864 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_864 : ∀ i, 864 ≤ i → i < 880 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_880 : ∀ i, 880 ≤ i → i < 896 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_896 : ∀ i, 896 ≤ i → i < 912 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_912 : ∀ i, 912 ≤ i → i < 928 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_928 : ∀ i, 928 ≤ i → i < 944 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_944 : ∀ i, 944 ≤ i → i < 960 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_960 : ∀ i, 960 ≤ i → i < 976 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_976 : ∀ i, 976 ≤ i → i < 992 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_992 : ∀ i, 992 ≤ i → i < 1006 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 14 992 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1006 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split (range_split z8_112 z8_128) (range_split z8_144 z8_160)) (range_split (range_split z8_176 z8_192) (range_split z8_208 z8_224)))) (range_split (range_split (range_split (range_split z8_240 z8_256) (range_split z8_272 z8_288)) (range_split (range_split z8_304 z8_320) (range_split z8_336 z8_352))) (range_split (range_split (range_split z8_368 z8_384) (range_split z8_400 z8_416)) (range_split (range_split z8_432 z8_448) (range_split z8_464 z8_480))))) (range_split (range_split (range_split (range_split (range_split z8_496 z8_512) (range_split z8_528 z8_544)) (range_split (range_split z8_560 z8_576) (range_split z8_592 z8_608))) (range_split (range_split (range_split z8_624 z8_640) (range_split z8_656 z8_672)) (range_split (range_split z8_688 z8_704) (range_split z8_720 z8_736)))) (range_split (range_split (range_split (range_split z8_752 z8_768) (range_split z8_784 z8_800)) (range_split (range_split z8_816 z8_832) (range_split z8_848 z8_864))) (range_split (range_split (range_split z8_880 z8_896) (range_split z8_912 z8_928)) (range_split (range_split z8_944 z8_960) (range_split z8_976 z8_992))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 48 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_48 : ∀ i, 48 ≤ i → i < 54 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 6 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 54 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (4441185278805069830797487362239068023 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [9, 2]⟩, ⟨.or, [1, 10]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [0, 14]⟩, ⟨.and, [11, 15]⟩, ⟨.not, [16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_95903__k11_aux

theorem PEqualNP.Outside.V_meta_95903__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4441185278805069830797487362239068023 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4441185278805069830797487362239068023 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_95903__k11_aux.upper, PEqualNP.Outside.V_meta_95903__k11_aux.lower⟩
