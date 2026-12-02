import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128244__k11_aux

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
def goal_11 : Nat := 0x2277227722772277227722772277227722772277227722772277227722772277
def roots_11 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]

def dom_28 : Nat := 0x11111111
def goal_28 : Nat := 0xf00000fff00000fff00000fff00000fff00000fff00000fff00000fff00000ff
def roots_28 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_19 : Nat := 0xf000f
def goal_19 : Nat := 0x2222777722227777222277772222777722227777222277772222777722227777
def roots_19 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0xa2a27777a2a27777a2a27777a2a27777a2a27777a2a27777a2a27777a2a27777
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0x2222227722222277222222772222227722222277222222772222227722222277
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0xfaaaaafffaaaaafffaaaaafffaaaaafffaaaaafffaaaaafffaaaaafffaaaaaff
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0x2233223322772277223322332277227722332233227722772233223322772277
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0xc0c033330000ffffc0c033330000ffffc0c033330000ffffc0c033330000ffff
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0x2222333322227777222233332222777722223333222277772222333322227777
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xf2a22277f2a22277f2a22277f2a22277f2a22277f2a22277f2a22277f2a22277
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xe2e23333a2a27777e2e23333a2a27777e2e23333a2a27777e2e23333a2a27777
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x2222223322222277222222332222227722222233222222772222223322222277
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xf0c00033f00000fff0c00033f00000fff0c00033f00000fff0c00033f00000ff
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xf2e22233f2a22277f2e22233f2a22277f2e22233f2a22277f2e22233f2a22277
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_11
def pairsG : List (Nat × Nat) := [(8, 0), (3, 1), (3, 2), (10, 2), (8, 9), (11, 9)]
def r1sG : List Nat := [8, 3, 3, 10, 8, 11]
def r2sG : List Nat := [0, 1, 2, 2, 9, 9]
def mpG : Nat := 0x3f
def pool6G : List Nat := [12142057095168]
def xsM : List Nat := roots_11.map (· &&& dom_11)
def goalM : Nat := goal_11 &&& dom_11
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd4d3c3dbce116a8e767389af21e7ded9183c791100f1fb7f
  | 4, 0 => 0x183c7911
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x808f0a00f505c0cf00a0a303
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x11e7993669a70d326883
  | 4, 0, 0 => 0x993
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x9bf199bb9991
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x323cd330cb3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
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

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_11 goalM u ys) : RunD dom_11 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_11 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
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

namespace S_28
def pairsG : List (Nat × Nat) := [(8, 0), (16, 0), (12, 4), (20, 4), (12, 28), (20, 28), (24, 28)]
def r1sG : List Nat := [8, 16, 12, 20, 12, 20, 24]
def r2sG : List Nat := [0, 0, 4, 4, 28, 28, 28]
def mpG : Nat := 0x7f
def pool6G : List Nat := [13245880467456]
def xsM : List Nat := roots_28.map (· &&& dom_28)
def goalM : Nat := goal_28 &&& dom_28
def NN : Nat → Nat
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x63f010e44947a2ab155cb7fb11d69a5d
  | 4, 0 => 0x4947a2ab
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x202020301010100088008c444000220022010001000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x469a30d466883
  | 4, 0, 0 => 0x8c3
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 29 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x21bc55aaa94
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1fc1fc3870
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 7 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 7 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_28 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_28 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_28 == dom_28) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_28 goalM u ys) : RunD dom_28 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_28 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_28 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_28 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_28 roots_28 goal_28 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_28 goal_28 := by
    have h0 : isConstB dom_28 goal_28 = false := by decide +kernel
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

end S_28

theorem low_28 : Lower dom_28 roots_28 goal_28 5 := S_28.noCircuit

def isoMv_19 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_19 : Lower dom_19 roots_19 goal_19 5 :=
  lower_iso isoMv_19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11

namespace S_23
def pairsG : List (Nat × Nat) := [(16, 0), (3, 1), (3, 2), (18, 2), (20, 4), (7, 5), (7, 6), (22, 6), (7, 23), (16, 17), (19, 17), (19, 23), (20, 21), (22, 23)]
def r1sG : List Nat := [16, 3, 3, 18, 20, 7, 7, 22, 7, 16, 19, 19, 20, 22]
def r2sG : List Nat := [0, 1, 2, 2, 4, 5, 6, 6, 23, 17, 17, 23, 21, 23]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [7726763606016]
def xsM : List Nat := roots_23.map (· &&& dom_23)
def goalM : Nat := goal_23 &&& dom_23
def NN : Nat → Nat
  | 3 => 2
  | 4 => 21
  | 5 => 13
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x588ad64326fa3faa
  | 4, 0 => 0xe89b402edfd5357fb9131d42aec6463ca8acb96d93ec3f5e880b752d878286a97dc1a4d67d35afa37638776c65dcdb2a541eaf3a50e2f0cb4f46ccc44ba2125c41ed9eeb3276b03a319304d22475032911c09a29
  | 5, 0 => 0xfe4b2921c57cd5f7c2772336bf0ce86eb9049c2fa7c90e059b50d43d87f6a35c6de027f764332150521f5dd5435130c21475c3a9
  | 6, 0 => 0xb98739f5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff0000cc0088f000f00000ffaa00aaf50000cc00cc550055
  | 0, 1 => 0xf300f3770077ff00cccc0000ee00ee880088f000ff330033
  | 0, 2 => 0xaa0088ff00aa220022f500f5aa0000dd00dd
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x411988203
  | 4, 0, 0 => 0x3954043947343c82043962a43960043940843bc2343bc6843946e428d4446958343956a448464428d044394c34284044
  | 4, 0, 1 => 0x394354a143143c82343960343a4234
  | 5, 0, 0 => 0x728471501ca3521cab08d4e50b06a72846a501ca3421ca11a140728408728464569ca11ad0e508d40508c887284605
  | 6, 0, 0 => 0x394234
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 24 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfa66deec7c0166359b299b7bb299
  | 0, 1 => 0xcfc7299fffec88b7b8d66c7d9211
  | 0, 2 => 0x359bfff00033f93003fff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc02900e7c00fffc8b900a7300dd
  | 0, 1 => 0xffcd6ffff32900ffba900e7fd633
  | 0, 2 => 0xfc03f22588b9fdfc029dd
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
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
  | 4 => 25
  | 5 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf4ae1bd7e8ebe751e4630e15d4dbb12ecb9dc702c921e1f5c6af4623bd2c45f3b98739f5a6dcdb7a960c0cc290363e9486d856a8785844d07556034969248eb6623768e05ec464445ebf1d745885da274952240d13e0678d1261e3c904acb173002f8e5c
  | 5, 0 => 0xe75ece4ed86d7213d0b7ba92be8db99ab98739f59907ccfb8a1670c089d416e17ae2baa66874ab80155da402066c47c7
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x811000610002100401000a10000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x4a9850068a82101b288
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_19 roots_19 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_23 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_23 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_23 goalM u ys) : RunD dom_23 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_23 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 21 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 21 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 13 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 0 = true)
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
  scr dom_23 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_23 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_23 roots_23 goal_23 7 := by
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

theorem low_23 : Lower dom_23 roots_23 goal_23 7 := S_23.noCircuit

theorem low_27 : Lower dom_27 roots_27 goal_27 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f00, 0, 8)] (by decide +kernel) (by decide +kernel) low_19

theorem low_29 : Lower dom_29 roots_29 goal_29 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22222222, 8, 9)] (by decide +kernel) (by decide +kernel) low_28

theorem low_43 : Lower dom_43 roots_43 goal_43 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000000, 2, 34)] (by decide +kernel) (by decide +kernel) low_11

namespace S_54
def pairsG : List (Nat × Nat) := [(16, 0), (18, 2), (34, 2), (20, 4), (22, 6), (38, 6), (22, 54), (34, 32), (48, 32), (38, 36), (52, 36), (38, 54), (50, 54), (52, 54)]
def r1sG : List Nat := [16, 18, 34, 20, 22, 38, 22, 34, 48, 38, 52, 38, 50, 52]
def r2sG : List Nat := [0, 2, 2, 4, 6, 6, 54, 32, 32, 36, 36, 54, 54, 54]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [24284114190336]
def xsM : List Nat := roots_54.map (· &&& dom_54)
def goalM : Nat := goal_54 &&& dom_54
def NN : Nat → Nat
  | 3 => 7
  | 4 => 8
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xed820b8ccc263fc6a89b59eb96eec9b15dedd72852b47db605676573
  | 4, 0 => 0xf5222b96d19745bb86e9c2f87bb069865dedd72830dc39482e6351430ee9ea8c
  | 5, 0 => 0x86e9c2f8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa000a000a000a0001540000015488008802a802ad0005000500050a000a00000000154000001540002800000028000044004400000000
  | 0, 1 => 0xaa00aa000000011001100110011000000002a802ac0004000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2083207340632453240323032103
  | 4, 0, 0 => 0xb2a74b4a64b24a4b23a402403b2404b21a424a94
  | 5, 0, 0 => 0xb24a4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 55 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x461caa4956ee78b88355b9161aa4
  | 0, 1 => 0xfe91af6016ca20
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x61c7bf1effe78f903840e103840
  | 0, 1 => 0xff0387600ff840
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 12 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 12 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 12 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 12 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_54 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_54 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_54 == dom_54) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_54 goalM u ys) : RunD dom_54 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_54 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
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
  scr dom_54 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_54 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_54 roots_54 goal_54 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_54 goal_54 := by
    have h0 : isConstB dom_54 goal_54 = false := by decide +kernel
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

end S_54

theorem low_54 : Lower dom_54 roots_54 goal_54 6 := S_54.noCircuit

def isoMv_51 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_51 : Lower dom_51 roots_51 goal_51 6 :=
  lower_iso isoMv_51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43

namespace S_31
def pairsG : List (Nat × Nat) := [(8, 0), (16, 0), (3, 1), (3, 2), (10, 2), (18, 2), (12, 4), (20, 4), (7, 5), (7, 6), (14, 6), (22, 6), (7, 23), (8, 9), (11, 9), (12, 13), (12, 28), (15, 13), (14, 30), (15, 31), (16, 17), (19, 17), (19, 23), (20, 21), (20, 28), (22, 23), (22, 30), (24, 25), (24, 28), (27, 25), (26, 30), (27, 31)]
def r1sG : List Nat := [8, 16, 3, 3, 10, 18, 12, 20, 7, 7, 14, 22, 7, 8, 11, 12, 12, 15, 14, 15, 16, 19, 19, 20, 20, 22, 22, 24, 24, 27, 26, 27]
def r2sG : List Nat := [0, 0, 1, 2, 2, 2, 4, 4, 5, 6, 6, 6, 23, 9, 9, 13, 28, 13, 30, 31, 17, 17, 23, 21, 28, 23, 30, 25, 28, 25, 30, 31]
def mpG : Nat := 0xffffffff
def pool6G : List Nat := [16557350584320]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 2
  | 5 => 15
  | 6 => 22
  | 7 => 11
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd835cf1b6813c917
  | 5, 0 => 0xf83a821dd02b7e42bc2e4068b11b9888a7746d9f9efbf07582ee54045c47ef362c50466c2aab743322637c601f19c8f51b852174179673a313db9d6b
  | 6, 0 => 0xfd9f3052fa27fa81ec4ef7f4ec25e932db83a204d155628ccd39c9f0c88b7f7eba896e2fa9e7270195a5cc9d8072504d6e0b898d6009783e59563ae44f67311047f6507127b9bfe11fe9402112cc4e000a9c9a5a0752e6ef
  | 7, 0 => 0xe5b85aa6e39fa026b98e8086b41bdfa3974979bd92b4184b599be9b23385d7e82c3561912583c69914e17f6b
  | 8, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ff00ff00f0f0f3f300550055ffaaffaaf0f50000ccccccccaaaaaaaa
  | 0, 1 => 0xccddccdd0000ffffffffffaaf0f0000000005555f0f0f0f0ccccddddf0f5f0f5
  | 0, 2 => 0xfffafffa3333333303030303cdcdcdcd0f0f0f0f0f0a0f0af0f0f5f5f0a0f0a0
  | 0, 3 => 0xffffccccfcfcfcfcfafafafa0000333305050505ffffaaaa8888888855555555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x104044188204
  | 5, 0, 0 => 0x1ccaa014e104c8a71a9e0538c20929c680814e68840a78040453b020229d4f011541011cad1b0205330205a9cca4814e80808a7314205
  | 6, 0, 0 => 0x1cc0b4d4065032e500d410394065070e501d410114e350404601cc0ccd40718413501ccc0594073071353dc6a081806502ce5399410558071c020569c6a0818e65040b6
  | 6, 0, 1 => 0x399410718073301953994106d8071b020501ccc0e141a330205
  | 7, 0, 0 => 0x7330205f9cca081b47328206019410394e6f2820601cca05940730413501cca0654e6ea820601c6a081407328385
  | 8, 0, 0 => 0x7328205
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 34
  | 8 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff008a2f80fe451078fbfc1079008a2f86ff75d079008a2e66e5f3ca06a530c
  | 0, 1 => 0xe7fe5fbe000ff75dffffffff078008800005a451078f9fc0e66fff7d079f9fe2
  | 0, 2 => 0xffefffdd1991a0c318102003fe7e7f3ff870603ff860601d078fbfd1000f9740
  | 0, 3 => 0xfffe5fbee7efdffca7efdfcc0001a04158102033fffa5baea06a530c5f95acf3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffd1000fd0fe000d7cfffc700000efbfffff104d7cd1000c64c1e38aafaf104
  | 0, 1 => 0xc64c1efb0002effffffff104d7cd100000000efbd7cf9fc0c64c1efbd7cf9ffb
  | 0, 2 => 0xffffffc439b3e1c728306007c64c1e3b2830603f28306004d7cf9ffbd7cf9100
  | 0, 3 => 0xfffd1e38d7cf9ff8ffffffc40002e1c70000003bfffff1048248100055050efb
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 32 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 32 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 32 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 32 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 32 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 32 then wireAt i else 0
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
  | 4 => 1
  | 5 => 118
  | 6 => 252
  | 7 => 23
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x1de8e147
  | 5, 0 => 0x92b4184b8f2da2178d5c10248b7113fb866a2e3e84c85a9584b40ac4812b90c87cb9c8f67c7bdd4675611ce674bdd48e747918197089499a6762b4e866a1588f641b8d6063d6d0eb623f7186612db6235fd3e9205fc3c9705e8ea0b95d6c1d5f5abe661d59ed4de8599be9b255d4bf9c53178fc14faf070a4f2182424a72542846ceeeaf44f342ca3c24928339857f7237e83beb363052343385d7e8335110802e274e6d2a4864a4294e35eb273beddb26b5479225fe36302583c69924d030c921fbe7551f16380d1d85073f1bf5edd41ae126f51a258aaa153273ac14e17f6b0d189e110943acdb0897955e064bc0e805952dcf031131230095890d00225fdb
  | 5, 1 => 0xfe3ddcfcfa8c61d6f89799d0f50f1fd4f37f25dcf36b039df333b5c6f03bcbadeff341dfee5be27aebf05a14ea9c6019e5c50267e5b85aa6e46cd8a6e1f13090e1681f56df99847fdcf65220db59c1c8da3f2b00d7c2f118d70211d1d56b4507d3a7587cd277d1c9cef90e0acef440d1c720a9eac5a1f066c305114ec1e2aad9c032d444be56c6dcbe51f9a3bab27dbbba53df11b85db954b664d598b41bdfa3b054b58dae185849abcbcaf7aa156c78a7d1f596a6fd97e9a2514dad9dfbeaae9cff09479ccf58719b5e217398b3bfd5951290bb94057563
  | 6, 0 => 0x4c17dab44975830c49206b6a4879f06f47dfadaf47bdfd5c472e25f74600225244686d62428d03544188c1e540a5016c3f63e2d239f36674361801e63414ebf133d80d6532d3405c32a2f01d3216e1eb30b117c62d2c60c42cde55712cdd03432c7b25ff2c4f21532b00d0ed29bbdef9299942cf29511f462815f097269d4de2254e377b2515df972497746b2200a8ef1f16380d1e69702e1e525b981e50a10f1e3bac671e2551cb1d7d0e8f1b578f6c1b4f0df71b2ce8521986eab1162a946a1463a74f13f52d3d13c78a96105d54730f7cf7a40df3a9c50ae759fb0a03e2b509c6edc509ad2c9f0974d4bb0728aace055409fa042f0bce03732ac5001d64ce
  | 6, 1 => 0x86981ddb863508a885cb8e458508766b840e858a839f2b3c80abcf998030a31f802ccc167f95d5887f5dffb97f2d989a7e0513487d809bfb7cab4ef27b72526d7abe023c78a547bc7766c01175ff193a75294717736c0bfb716db28971461952712a8d656f92c96d6f89a1c16f367d346f28fa686e5046026d5a53076be43cfb6b0c2b6b6abc33316964aec268adf97d66bb1336648bc13a646fbb5f63f4caac62f7203662c36fa262446dd56026fdc56011f9b35e2e0e305deb9c565cba21e25c529d945afa2d705ab570fb58e6f25c58c2679458af9784573d806456776d20564c93565606e48853b9c92352b9fb644f6aa5084e94281c4c6898454c67d2ee
  | 6, 2 => 0xc13b0927bffc0f12bf3b2fcbbf2b6f74be11e82bbdd07f3bbbfea7efbaa62ab4ba91efa4b9e3b15eb9ac9224b965c632b762f0afb6ae09a1b53566ecb49b635db331484eb2b9067ab1ed5575b132508bb066581eaf59c7e4af19960badfc96a0ad21095eabb91998aa41c2bfa99b710ca8c42078a86bf23ea84eabcda7f9f41fa5235726a444ea62a4249164a2ce3168a25fa3a0a252f922a1454acba0d53b08a096d74e9ff48b659fd341cf9ee863539eb86ca49e13164a9db708499d7cd1db9d5a4f729c79c5679921a6d79642d913959145af9546424993efc7929398e0248f9570a78d14c11b8ce78f538c461a4b8bf7695e887f5fa987cc21bc86ee8198
  | 6, 3 => 0xffbd0d8efeffcdcdfed8b612fb52ee28fa9d9133f9777f19f93d6d4cf80f4001f7af5776f6d8a425f685bf35f62828bdf609668af414322bf2d7842af1e8a254efc2b2ffeea19148ecfb3426ec2e6aa7eba23326eb523aecea4742a9ea0d2eb2e9ce3d21e8d692d6e77635b0e6d1e1efe5514195e4cc0878e4063d6fe35ec2f1e05b7550dc6c9a6dd96ae784d8f0e129d8c959ced8534a6bd8344ba8d6950074d44fcaa6d3fc1ea3d1cf2b62d084de56ce060c30cdfe2061cbd2908acba2ea2ccb3a316aca5afc2cca4ed952ca3a6bcec9ea7394c9b67325c886b245c4ba6a74c29271f6c27848fac21218e8c1ba8ce1
  | 7, 0 => 0xea902df2e269044ad5d7a2ceceef2316c3e14ac6b762f0afaacb8ff0a78f08149dcd98c68fd54a877f5dffb962f72036569c8b90564c935634b0cb8f258c480e21a8620b202fbf561f16380d1e29e5df0d59fc0a09e2bbbd090d6eb4
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc8100804180e20100008410000610300018400000210100304400180a2010003840c0002100c8008804000610440028805000e2010031040c0040100002044032006201000084080000001c1320804080a2010203880400811040001840800401020002840800000050010041000801020000000b4481200
  | 1 => 0x411030003840000c81010021440400811010003840400c51010000000000061010020440c00021030000000c00c110300100404000a101003044040000004
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x54251308e49114d40614f30e34c14b286249207185103081
  | 5, 1 => 0x78321a18544874524f35d34f58d51770219b69960d5d608f
  | 5, 2 => 0x7d934f14809f34508574a5d509e1423472153021cb0d8052
  | 5, 3 => 0x41470808878f09444c08e7421d60dc442
  | 6, 0 => 0x9629c13288c5a208da0549d65e60623e59419238a0321060
  | 6, 1 => 0x5a88e53659518a8b0194142696b069a818014600698013e7
  | 6, 2 => 0x8d0220a5ababaed8a58a8a4f06971775c94289b06596015a
  | 6, 3 => 0x3019e1a20a606aba0c0a8a018200da9afb81b41322829062
  | 6, 4 => 0x941a411659696a506ba6b06076e041b9b81aa41969a41060
  | 6, 5 => 0x8018e59410e0adc9ae6af5e5aee96e801a88a6582b801a08
  | 6, 6 => 0x8910636810418e2594c02a6e64105a94d9e86eb81aba5a41
  | 6, 7 => 0xa636ae969725b10a69960a4d0605eeaef8c1a4f051
  | 7, 0 => 0xca4c32504c80c06580ca4c32994c94130c
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_27 roots_27 6 s ws hint
  | 1 => checkCutEntry dom_23 roots_23 7 s ws hint
  | 2 => checkCutEntry dom_28 roots_28 5 s ws hint
  | 3 => checkCutEntry dom_29 roots_29 6 s ws hint
  | 4 => checkCutEntry dom_11 roots_11 5 s ws hint
  | 5 => checkCutEntry dom_19 roots_19 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 15 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 22 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 22 → Z 6 i = true := (range_split z6_0 z6_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 11 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 0 = true)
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_31 goal_31 := by
    have h0 : isConstB dom_31 goal_31 = false := by decide +kernel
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

end S_31

theorem low_31 : Lower dom_31 roots_31 goal_31 9 := S_31.noCircuit

namespace S_55
def pairsG : List (Nat × Nat) := [(16, 0), (3, 1), (3, 2), (18, 2), (34, 2), (20, 4), (7, 5), (7, 6), (22, 6), (38, 6), (7, 23), (16, 17), (19, 17), (19, 23), (20, 21), (22, 23), (22, 54), (34, 32), (48, 32), (35, 33), (38, 36), (52, 36), (39, 37), (38, 54), (39, 55), (48, 49), (51, 49), (50, 54), (51, 55), (52, 53), (52, 54)]
def r1sG : List Nat := [16, 3, 3, 18, 34, 20, 7, 7, 22, 38, 7, 16, 19, 19, 20, 22, 22, 34, 48, 35, 38, 52, 39, 38, 39, 48, 51, 50, 51, 52, 52]
def r2sG : List Nat := [0, 1, 2, 2, 2, 4, 5, 6, 6, 6, 23, 17, 17, 23, 21, 23, 54, 32, 32, 33, 36, 36, 37, 54, 55, 49, 49, 54, 55, 53, 54]
def mpG : Nat := 0x7fffffff
def pool6G : List Nat := [43049111519232]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 3 => 3
  | 4 => 47
  | 5 => 186
  | 6 => 131
  | 7 => 16
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd289351968e2a03b54f7d192
  | 4, 0 => 0xf949bc3bf48bc493f404e688f1ea9aa7ee60e56fe8cf8e6ee7743667e0bb5831e0a1248cdfead6acd1c3cdead09aeacbcd33a502cd0e1986ccf3e5e1b0abb817a254863ca0985f529f92ee1287f70e8b845c07ba7dec229e785f4d1170b344866ada07365e68f91a5d5ae7975d0605db5b0805ac52ed49e24f83d4f64f4644f84f33ded54e9ced7d4995ca9c459354e53f400b373ab21ed4386dccdb333ba72c2833e24722eabe6921e54d291e8f57c51ac0125d0f3d7fbe0e380e7e
  | 5, 0 => 0x547c7d4654457d31532ad9e052b3c63251d8c3aa51be90055057e529503db1844f83d4f64d804375488a720147697627469feff34685bc4e45cf6e6e453857c8448545484284ffbc3e7d340f3dab58b53c6e326e3ac8b2e939c341a939300ad837a865ac37835592367f828d34c53ed9340efff0326d0cab3252d9062fba48d12f5ee2712eeabf942ecfb5df2acd1ee42abe5b6d28e6631f27df606c25be53fc2502796724bf0518238a9ef123284e6722f0795f225f19f82222dd271db444751c1870671aec59e31a3321d018fdddf8163e8c681350985e11f13cdb0d72821b0c8ccfdc0b7ebe590afb9ab909b7aed1092bdc6e067cf71403ccea4c016f7f48
  | 5, 1 => 0xb272dfc2b15fa4f4af7a625eaedc31e2ad4e4a82ab77eca7aa8ef8f2a9be2e05a8b3e2a5a8b28696a49efe5ca25f54d2a228bd4aa1c2eea5a0f7f9729fcf2ae39c84bc3196f36530967cb25a966deee39522cdfe92874b619211dbba916de7728f58f3a58e0ead6e8cf7c99e8a3b357b8a2101d689cff6c588cf562b889139068753c88583ff6e5d82be36e381f9508681c271847ebec18d7d246dfb7c7d64ea7ad1782378ddb9c27860846175934b10749c72e3739701a370f0d4846f7c7dc26cb10ac86b3d15f66acb3e62698dcde16724397863640c13633113a1617184f4614997a15aedabc05a705c5559e97e4a57cf326957cd506c56981e0956010ca6
  | 5, 2 => 0xff028521fc6d272cf93b1d44f8994cb1f884550cf87f190cf7f7315cf75bdc30f64dcaadf4bc799ff42b4237f3fae8c2f1de6283ee6dca59eddba64dec1cf5ffe6be9b97e5f3fb28e59b5ebbe5812b16e572aa0ae3d0ba60e1d0afffe0f8e82fe0deb48ae04fd17edf5a4053dbb9e2b1d9f00b22d697dc48d290109bd0be9ef8cfd5839ccdcb7877cd21186acbdc3b09c9455ad7c44d90dcc40ab55bc33f7f59c289d6dac264f900c256ba68c0ec9d6ebfd304d0bea9c802be5d2d53bd885720bd6e237bbd3895d6ba87889bb8dc5530b8d1e1a4b5187697b4a5381db43c02efb3e93abfb28d1367
  | 6, 0 => 0x64ee17b563a47331636ea39f5d5db0445d0008a45cb2cf54579e771252018dc14f3d47dc4ca3335949a9e39047cf14f846dd7ff146c34c4c459eca23453ed81544f99c163ffe12903d7cca673d22f5d73d08c2323c61b92136b50fc8367929d435ba1b5e355327d83502ced730d528bb309e427a2b4844bd2afc17e62aa13bac284bd6bb2666bb472441c515225f19f82182bb76216887d120430dda1fcbf7cd1f14ab461e286fb21c0f707818fdddf818ef1524161751111570480014c0c9a413a671bc130f2e1712c3ee3b128b312f106c08290fa80a5c0e50dca60dbe410809fa3b3c09e3b79a0728131f046f0bf60205fd2901e5f447014eb0a201017752
  | 6, 1 => 0xf365db08eff84664ec1dbcf6e7e4b306e30905bde261fcace25e28a0e114841ce10cab6fdbfaeb30d6d56c46d44e7f1ad2cda099cd1ae22ccc832c9dc915ab63c8be71d0c1bbf05bc1975700beb385e3bc7cb5cbb9c2216cb90f71a2b4e2c81bb17aa7cbb14e5d99af54e788ad4e4a82aa19ff0ea6bd2373a6a2efcea0dd3c669fcf2ae39d7c48f89553dd509519b07393b4ad2791225c208ffb421a8fd40b788f1cbef18f028b4c8ec5f9f58bf2a1508a5d2de1890ce629863cd9078544b8f78398dc37811e803b7fb17ead7df95a5e7dc654b37dac210e7b0f082179ebcb4579d197a075a9ceb2704b57ba6edab9be6ec086196beba39968c866b268111a2b
  | 6, 2 => 0xfed2a613f8c743faf53d8b67
  | 7, 0 => 0xfc6186b5f150752ed1cd36f1c9533b61bf98b147bef1a836b36517d0a3f876e6963660d1959f1d2c2932dee3236d2b7b2352f7d61249c6e811927a61003c1023
  | 8, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff000000ff0000c000c000800080f0000000f00000aa00ff00aa00ffcc00cc00880088f3000000f70000aa00aa00aa00aa33003300770077
  | 0, 1 => 0xff00ff00aa00aaf000ff00a000aacc00cc00cc00cc0c000c00080008ee00ee00ee00eef000f000e000e0f000c000f00080f000f000a000a0
  | 0, 2 => 0xf000ff00f000ffc000c000c000c00c000c000c000cf000f000f000f00000ff000000ffe000e000e000e00f000f000a000af300f300f700f7
  | 0, 3 => 0xcc00cc00cc0088ee000000ee0000ff00ff00000000cc003300cc0033ee00aa00ee00aaf000f000f000a0f300f300f300f30f000f000f000f
  | 0, 4 => 0xf000fc00f000fc110011001100110f0000000f0000f000f000f500f5f000c000f000c0ff00cc00ff0088cc0000008800003300cc003300cc
  | 0, 5 => 0xaa008800aa0088f3000000f30000ff00cc00ff00cccc000000cc0000f3003300f30033f000a000f000a03300330033003355005500550055
  | 0, 6 => 0xfc00fc00a800a8f300f000f300f0f100f100f100f1c0000000c00000aa00bb00aa00bbff00ff00ff00aacc00ff00cc00ff0000cc000000cc
  | 0, 7 => 0x550055f0003000f00030ff00ff000f00000e000e000e000e0f000c000f000cff00cc00aa0088c000cc00c000ccff00ff00330033
  | 0, 8 => 0xff00aa00ff00aac000ff00c000ffff00ff00330000ff00ff00fa00faf300ff00f300ff0c0000000c0000ff00ff00110011ff00ff00030003
  | 0, 9 => 0xf000f500f000f5f000f300f000f3ff00ff0000003333003300220022c000f000c000f0fc00fc00fc00fcff00ff00bb00bbff00f000ff00f0
  | 0, 10 => 0x33000000330000ff000000aa0000fc00fc00f800f855004400550044000000004400443300ff003300ff00005500000055cc00cc00dd00dd
  | 0, 11 => 0xc800c800c800c8fc000000fc0000fa00fa00fa00facc00cc00c800c80f000a000f000aff00ff00ee00ee00003300000033ff003300ff0033
  | 0, 12 => 0xcc008800cc008803000300030003fe00fe00fe00fefc00f000fc00f0ff00fc00ff00fcbb00bb00bb00bbff00ee00ff00ee05000500050005
  | 0, 13 => 0xff00fa00ff00fa00000f0000000fcc00c000cc00c0fa000000fa0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x50610c103026080803
  | 4, 0, 0 => 0xe505804280c21340e4018140e2c90340e0c09140e1408040e4008041e1468440e3868140e0c08c40e2058340e2c18640e2818140e2418140e2008040e180804
  | 4, 0, 1 => 0x1c3409340e20f814100c0934061809340e50f0343a50e0140e50d8340e6818140e2c19640e6418140604c1342e0c09340e5808040e0c09540e1458340e500804
  | 4, 0, 2 => 0x441418140e501a640e0c0a540e901814065809340e8c1814445108140e2c1984282c19340e5c18140e5018440a0c09343a500a040e04018428040134
  | 5, 0, 0 => 0x3a5188160a746812a4d4e871a597a9d0e640a953a1d70152a7428d08054ead58580a9d0eac0a953a0549826a74b81524d4eaa1a049a9d243409353a1c0a92aa3c40d024d4e873235429d4e340935
  | 5, 0, 1 => 0x3a1c68176ae83941a054e8d72049ab80e506a853a6468126a1db941a0547ad28b00a9d0ed868153a1da8d02a3c38502a54ead58d00a800e2018143a1ca0d66a743971a05400706180a320e501815
  | 5, 0, 2 => 0xe501a102a3c39602a5439402a5fa9d0ef80a951e1cc8152a1c40d0605438d06180abd0e340a551e1ca0d08a7438d02f147851a049a8f0e505a951e1ca1f02a3c3830261479406049ab80e140a95
  | 5, 0, 3 => 0x3a1c68184a3c696024d40070a0c0a07280c0805701c68130ae0a0d024d438d0261fa941a049bf5001ca01008e039602a5608728340ab80e640a951e1c58d30a3ca0b1a4d47872e340ac00e506815
  | 5, 0, 4 => 0x3b1c28152a7569458bd43851a0c0a9d0a3541350e5068100a746c6024d4007282c1a450e5068150e906817ea7569458a147872835328f0e340a551e1d20d02a7438550a56207280c0a9d0f0c6815
  | 5, 0, 5 => 0x3a34b2826a743a71a05648728340a9d5ab009853a1d18d50a74281524d5687280c0ac80e5018150e5058d06a743971aa14e8728bd4a9d0e5942951e1c40302a3c3830c05400706580a1d0e654295
  | 5, 0, 6 => 0x3a580a926a743a302a55c0728a14a9d320549353a3658126a1c40d02fd4e8746357a9d0ed80a950f28a0302a7439702a54e871aa12a9d0e3579853a506af26a756a358054787102c6a871a0cb015
  | 5, 0, 7 => 0x1e500a926a7438d7205478716486a87280d60153a1cc8d02a3c38d02454e875c340a9d0f3868153a8c68126b343941a0547870a0c0a8f0e500cc53a1c0a94aa743ab1a0547872804029d2e340935
  | 5, 0, 8 => 0xe528017ea3c38d02554e872836a28728340d350e501817eae038152615c1402a49a9d5a500d253a14681a2a3c394a00547870a2c6a8f283421351e1ca0b06a743cf1a054e8d02949a8f0e054985
  | 5, 0, 9 => 0xb41ca0302ae03991a054e945806ca8f0e2c69650e5058d7ea3c3991a05439406049a9db0500d758a1ca0152acab141a0543d5280c0a8f1a04c135701c28d02a3cb8d024d43851a05fa8f0e0cb015
  | 5, 0, 10 => 0x3ab42ac02a7438d5055590710340ac90e500a951e1ca1e1aa1eb140605439406054a9d0e3630153a1d42930a74a28524d4e871a06da8f0e50d8d5701c69602a003830261001406049a071a580bf5
  | 5, 0, 11 => 0x78729700a9d0e146af53a1d50152a1c68302615107280c0a941a0c09353a1c90152a746a8304d4e971aa09a8f0e200a95
  | 6, 0, 0 => 0x3b74a0d024d801d0a3409353a5ca0d024d8e87283420163a1c6ac68058e87282c0a963a1ca0dbe058ec70e34b0163b603941a05801d0e34b2853a1ef141a05801d5a5160153a1c28d024d8e87ba500a96007438502a5401d8e146815
  | 6, 0, 1 => 0x3a1e5141aa18ead0e506af61e1ca0d02fd801d0e5c68153a1c58d02618e94163409363a1cc941a058e871a580936007439602a54e8728340e063ab4a0d5805801d0e640a953a1c28d02a58ead0e506a863b203941aa1878728356016
  | 6, 0, 2 => 0x3ab43a31a0580380e500a953a1e51402a58ead0e3409863ab4a0d024d8ec8283409363a1c69602a5801d0e340a551e1ca0d024d8e8728340a66003c39402a5401d1a5809353a1cc8d02a58ead0e500a963b843941a058ec80e500a96
  | 6, 0, 3 => 0x3a1ca0d02c18e8728c46816000039406050e87c85068163a1ca2c02a58ec728356016701ca0d02a58787ac5068163b28a0d024d878728340a963b8c3941a058e8728356286003c38d0261400f283409353a1ca0dc405ad0f0e506816
  | 6, 0, 4 => 0x643c3941a058e87ca5068163a1ca0d50a58e87280549363b1c38d02618ec728340936001ca0d0605401d0e3541850074a0d504d4ed80e500a963a1ca0d035d8e871ab009863a506ac024d8ec70e500a963a1ca0d504d801d0e514295
  | 6, 0, 5 => 0x74b8d024d401d0e3409553a1cb941a058e8728340d963a1c28b1a058e87d05068163a50684024d8e871a04c13600743815261401d280549353a1cb8d024d8e8732500a963a1c5921a05800f0e2068153a1ca0dce058e8728340e66
  | 6, 0, 6 => 0x3a1ca1e1a058e8728340ea63a1ca0dd2058e87286c6816883c3941a058e8728340d16003c3851a05400f0e5018153a1c58d2c058e8729880a963ab43851a05801d0e6468153a1ca0d03498e871a0549863a50681524d801d1a04c135
  | 6, 0, 7 => 0x3ab439458058ec70e14681600743851aa14ec70ea868161eb43941a0587c80e5068163a5068126c18e94623409363a1c28d58058e8728054d76003c38d2c0540380e506815001ca0d02fd4ead0e34b0161e1ca0d0605800f0e5058d5
  | 6, 0, 8 => 0xe871ab0b0163bac3941a05878794506816
  | 7, 0, 0 => 0x743941aa14e87283560163a1e5141a05800f0e5068153ab43941a058ec80e506816007438d2c054e87282c68163a1ee941a05801d0e1468153a1ca0d02a5801d0e3409850074a0d024d4e8728340936007439402a54ec70e506816
  | 8, 0, 0 => 0x1d0e506815
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc4bf25207401b03010e09015da36d63bb46dad889724a4aa41a636225c929
  | 0, 1 => 0xfffc6dad87e81b58eeddbef1c0a30163bb76fbd87c61f030f8e3f061f006c0
  | 0, 2 => 0xc3f78fec07461f00e05180f61f1c7e003b40dac07461f00f07180b63f5cfe9
  | 0, 3 => 0x3bb76fbc7006c423fff01081c01b1083a936b9d87c71f831fae7f09e0e381f
  | 0, 4 => 0xc3f78fed88912084f021c04e1f1cfe9c3e38fc1fffffffce00180063fe4ef7
  | 0, 5 => 0x2a90698d88972487fffffff9c01b108c44b9243858717831122410eab7cb39
  | 0, 6 => 0xfbf46dad8fd73f871fae7f0800181002a90698dfffffffceeddbef01da06d6
  | 0, 7 => 0x3925380870483fff1d0c9c0a301e3c1c703ffff8db580edc3eb7ffe4a31
  | 0, 8 => 0xfedbfbde076e1f5bfff2518fffff7f6c7ff9fee7000c023fff2518fffe0a11
  | 0, 9 => 0xc3e78fe187c71f83fff01086224000003a30f81f7efdffbfff3f7bfff5ffe9
  | 0, 10 => 0xc4489043f890c003efdfbfb6ab7cb39000302118ff93bdc04901081ddbffff
  | 0, 11 => 0x2bb36f8df087c4a3afcfbf31ddbb7d63c18701ffffedf7800000007e25f929
  | 0, 12 => 0x3a936b9c08102007efdfbff7df1f7e8ffffffffddb1f39ffffffff8a060819
  | 0, 13 => 0xfffbffde00280058ee8dbe47421f120
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff03f80166069003cc0f200377effffb3034801fe07f001ba47e21267e5bff
  | 0, 1 => 0xfffff885e7ff910acc0d3ce00000000ff93ffbde7c79f03cc0f20079f1e440
  | 0, 2 => 0xf3ffcfff66069e00000000e79f1e7e000fc07ffe7079f003070c017fffffff
  | 0, 3 => 0xb3034801fe07f003fff800059ffa463ff93f885e7c79103ffffff1860e181f
  | 0, 4 => 0xf3e3cff800d800843000c0079f1e7fdf303cf01fe07f002cc0d20026005b9c
  | 0, 5 => 0x6e01f801fe07f003fc0ffce5981a400fffff8c7e707910133f2c31c8b703bd
  | 0, 6 => 0xf3e3c881ffc7ff83cfbf3f0d981a4006efdf8c7fffff10acffd3ff8000039c
  | 0, 7 => 0x77be7c79183fff8c000608181e0c003039fe07f002cc0d3ce7fff5863
  | 0, 8 => 0xff93f88567fe9ffffffac007fffffe2fffffffe00000003fff8010ffff1803
  | 0, 9 => 0xf3efcffbe7ff9f8ffff8031a67e5842b3e34fc1e7c79ff3ffffe31fff1ffe0
  | 0, 10 => 0x4c00b001fe07f003cf8f3f04881039c0000073899f96ffc01b01ded981a7bd
  | 0, 11 => 0xb3034f01e6079003ffcfff15981a7800c103005ffffff7803f0031fffffc63
  | 0, 12 => 0xb30348001838600fffcffff79f1e7e0ffe3fff8ddfbf18ffe4ffef0006001d
  | 0, 13 => 0xfff3ffc40038007ecc0d3c07f81fc00
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 31 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 31 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 108 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 108 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 108 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 108 then wireAt i else 0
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
  | 4 => 53
  | 5 => 207
  | 6 => 229
  | 7 => 19
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfa9c6314ef6aa8c8e615216ae1e877e3dcbda224db8fb50fd1a4ae24ce0d842acdfda93aca3cad9fc76f744ebe8d3406bdc9ba6bba22b581b61295f1b50d24b1a9a979aaa8a6223ca60274c0a5133cb4a1a222aba09cb16b94bb53938dc72ef28cc1bdb284c9a32383ca63e4828a369a7d42cc1979a6ee3178a17cf177dd6c0273e32fb973c8fc146d480b6d676c4c2c64f37abc636ea39f62087e9f5f72bc735f5888ce5e3358f14b97c8ba4b7d9515451b5c913f4b597a377787f9375d54542222dd271ec82f821c19b8de0d0bb28003db1c0e
  | 5, 0 => 0x451f143f4322a8ad426e8ad141744cd13ffe12903d6c81243ca844f039e55ccf38cae429367929d4356a32e53503d35933f21bec335c9c5f30ae0d5c3060d40c302145612f2365852f22d5d72e45371d2d540c102cc1ee642bad3f292b66a2db2ac23c17294c406324b469232471cbc823ae522d236d2b7b2352f7d622b2576921a445e61f81a8a61f5163fb1f14ab461ed65d5f1ebc29ba1e2da31e1dc823731b7d19b017b2bd13165cbfdc1635af2f1624da3d14aae807130f2e1711927a611157155710f1d9f410d7a64f104903d40f8e116c0f31ae2c0e8ab9fe0df621e90cfbac450b6167e50af7d4760928218b083443ad04ffb0c8033abe2901017752
  | 5, 1 => 0xa14f01aca0e9c6499fa1af629d7c48f89d5c1fbb9d41ec169ad2f8fb961d11bf9619447f959f1d2c9517a07f94e4491a940885de92d8f2e991084f108f8e84378f39818b8bb8d29d8bb810a08b816ea18ae0a0d88977b6e989665281880774e9878f9fdd864426f985a454988473ef87838907088323cba582d69255820c535281fe50a081663ba07b26855a7a5d908b7a3a4d747a18e89674e8e4e77335e43e71c88993717b5043717386e76df2d7f96ba057dd6b66dd1d681c07a1672a511563c5beda638cc47f6184339a5e8dfc2a5c9795e75b2bc38f5780171c53edab8753c21d855396b4284eb426304bc00de94ba5da4448af5d5347cd0fa545ffc436
  | 5, 2 => 0xf3abc6b4f33f3353f141aa86ed66e41ceb1f57caea65a436ea623ca5ea4b7091e9e6352ee86ece5ce79e3ee7e793b512e5ade8ace3e597dce32763dbe1e877e3e03b97dcdf8b85f3df164d76de43e4d3de0e3fa7dc5ba00ddbfe0d15dbb7fa3ed8a1bf30d88af31cd7167093d44e7f1ad3cdd285d3b39ee0d1fbc53fd18da7ebce0d842acd50e3eecc60a423cad8127eca9b2298ca3d8fa0c9f05650c9533b61c658a5a2c61f9d38c4fe79e6c346c10dc281578abdf1ff9abdc7ccd7b9ed4369b84e44d7b8406362b56a2eecb50c9bf4b36517d0b2aa43beb17c607cb1622cd7b0e96bdcaece49b4ab7251d9aafff453a6f302c5a5e2e6eba52ff13ca43434fb
  | 5, 3 => 0xff9697e2ff7c643dff419536ff276191fc6186b5fbc0e648fba6b2a3f98cab29f988dc65f96e662cf788f981f658eb29f4e43a9bf4ac0b22f46e7b24
  | 6, 0 => 0x44a985df42470fe2416dcc4a40c6c3393f1df3553c7becc63aa3c6ac39f23b4438851ad537f33d3e37b848e4379e153f362910ed353a32d3341cc62333f21bec32abd2bd32453be53135faf830128a382f7892332f6b81272e915dd12c0434fa2b43d1ba2932dee327af737f26f831bc25dd97ca25cd91e923def0c123ac649921ce839f1fd1db2b1e24fb241dd912921c571854180b7bd41774382f14a6b23414724fd713d1ffbe13c0a56112bc9db91249c6e811744a481156e99b10aca41e1085cab80ffabc5e0cb0f0eb0b150c3b0b0410e40836d7930806941a07b8ed9406b039c2066ea6de0618f61d04d93c4c02524f20021182490176ab7100804d26
  | 6, 1 => 0x82112b26820c535281b750a681ac4a318092c7078012bcbf7fcce0a17e36a1b87cd87af27cb261947be4219c7ba3b35a7a847ae57a374195783eeb3e7824b7997552ffa774e14ff774c71c52744373fa73f63aaa7325903170b5e9146ed249926e98fec86e01e2966de3f2776ddf7d246d263ee76cf22bba6cdb5fa66b56a6106b454bb36adaf0ae66643a2463cc237f633e02d963069edd61ca4e1f60769a71602887c15f12804e5eeb8f225e8dfc2a5dddb8b659a155e65996289b578d050356baafed568436f9566a035456438df5551d18f75496adee53a251f451e2c0c75097b6854f577b814c57587549ca2f9e479e5ac546deb41c4578083545756e23
  | 6, 2 => 0xca21c25cc8b628aac7b03539c7af0354c768cb5cc5933e73c53e9485c5095a34c4fe79e6c1ead472c1d0a0cdc1896d32c16b656ac13ef5c3bfb70f65be98f3a0be4f6e8cbc5f6c20bc45387bb9d24349b9a6b547b0102358afbb20acaeadde77ac3a71beab07f9e6aa84bb06a9ea3a95a9108defa5e2e6eba542467ea52812d9a3c9ec13a3b891b6a2103d09a14c18cf9e3895129adf2fac99acb7d4990c61559661eed3954c8cce941ee1eb93e7046c93ccd0c793679564928aab7392096e9e9191d6eb8f79c49e8dfb50e08d8b89ce8d3f410e8cef5f288c5f2bff8c479de68c44f85a8ad5df2887e8588e878f9fdd86c47a148603f16f85f2971282c39fd9
  | 6, 3 => 0xff793b59ff3c613eff1c5b1cfe911db0fc39995ffc01a981fb295814fab4a6aefa7716b0f7197b69edb8bde4ece08e9decb5009bec090fb3ebabc705eb919360ea70dcefe96d8581e7eb93b5e71341a8e67c234ee5da9ff9e55b1352e540dfade0ba0062dfe6ef12df4f67d6dd1e0fa6d9d115ebd887ca38d70844bdd3806238d3461684d32be2dfcf4fe8d5ce35c959cc73d91b
  | 7, 0 => 0xfab4a6aef7570b67ede69525d8f9f269ba2e0454a5e2e6eb9661eed382092a6e6e21827567d0cec255bbd1f444608fe23ed5279027b801ee2659db28165cbfdc0ed4e76f0893e0840322b61c
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xa005101000020188080000180202000000000100122071010000002840000000000040000084101a8990031810004101080800480824040032004202000180210100012010808004898040200300402010010860100800c0008804004298040200020042020002460100800c4300804002818040200010062020000805101000040388080048008404003000620100180051008010430480000680084040001084202
  | 1 => 0x1080800c8018808006099040400320412020020840901000c8008808008418a40400000000030018a05101000c5038808000000c204000000e1010018a0310100100314808000001820400000811000000020080800c5310808000000820400000c11000000001081000c50088080001014404000080e2020012203101000000000000000004200000000610000000050808000a0388080003014404000180e202
  | 2 => 0xc4102000006088100000028408000019220400000c5102000004288100000038408000010220400000c8102000004208100041028808002081c404001440e202000002088100041018808000018820200410c12020010a07101000c5210808004280c40400314c82020010a01101000d0028808004201c4040000006101001080310100041210808006401c4040021002202
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0xa2c509040810214241070c081020c203860a1018204101820408080
  | 4, 1 => 0x170050b152050992224078f163028f1c2c68c
  | 5, 0 => 0x3674fa452a12a74a98ca5488cd20448501b3068e1f3c74e1b3668c98
  | 5, 1 => 0x3498d2f6ad17b34c991b262b5230389d3195eb96a458ad5183089122
  | 5, 2 => 0x58652407e6573f7cf5e3a3064abb5e60ea674d4c023ae5c376c64c98
  | 5, 3 => 0x8b0dfa6888d3823504141386dd438500cbf569d7ac4cb8db882f9eb5
  | 5, 4 => 0x3ab0eac929181930093193520e9d8c763a58b162234d00eac8c6561b
  | 5, 5 => 0x9a9124e58a51a83cb1fbf3a0962d5b366384b2cd4a7e79ab5888d31d
  | 5, 6 => 0x85052a2a14a860b62503310ccf
  | 6, 0 => 0x9e70e535f56a589e69323ad4ce2baf58e2638bd326aa72a536a91326
  | 6, 1 => 0x6b5ec59329935a5e9ad56394ea1c4c70cd85766a2c4cd53266b3e99c
  | 6, 2 => 0x3871f99a6d6e5ab694ca630adfd4396ab1c7e72bd3a89a9ac4d52a26
  | 6, 3 => 0xb6d4ca6ac9a7ab4a64e2f7e72223a76ab246172db5acd4e1c48715a3
  | 6, 4 => 0x349a22b4cadad5b472b5aacd4ca438653264c66226475d3263069356
  | 6, 5 => 0x39529a63870e264d6ab266a99359576ab2c38d4ca656d5ad4b866d56
  | 6, 6 => 0x58d559c9ed529cad111983962a53396ab2b3898e3f5671adaacacca6
  | 6, 7 => 0x564c68c19
  | 7, 0 => 0x70c9c3264ca63270c993264ca63271319
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_51 roots_51 6 s ws hint
  | 1 => checkCutEntry dom_54 roots_54 6 s ws hint
  | 2 => checkCutEntry dom_23 roots_23 7 s ws hint
  | 3 => checkCutEntry dom_19 roots_19 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_32 : ∀ i, 32 ≤ i → i < 47 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 47 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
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
private theorem z5_176 : ∀ i, 176 ≤ i → i < 186 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 176 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 186 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split z5_144 (range_split z5_160 z5_176))))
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
private theorem z6_128 : ∀ i, 128 ≤ i → i < 131 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 128 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 131 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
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
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_55 goal_55 := by
    have h0 : isConstB dom_55 goal_55 = false := by decide +kernel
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

end S_55

theorem low_55 : Lower dom_55 roots_55 goal_55 9 := S_55.noCircuit

theorem low_59 : Lower dom_59 roots_59 goal_59 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f00, 0, 8)] (by decide +kernel) (by decide +kernel) low_51

theorem low_62 : Lower dom_62 roots_62 goal_62 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4444444444444444, 32, 34), (0x5555555500000000, 2, 34)] (by decide +kernel) (by decide +kernel) low_28

namespace S_63
def pairsG : List (Nat × Nat) := [(8, 0), (16, 0), (3, 1), (3, 2), (10, 2), (18, 2), (34, 2), (12, 4), (20, 4), (7, 5), (7, 6), (14, 6), (22, 6), (38, 6), (7, 23), (8, 9), (11, 9), (12, 13), (12, 28), (15, 13), (14, 30), (15, 31), (16, 17), (19, 17), (19, 23), (20, 21), (20, 28), (22, 23), (22, 30), (22, 54), (24, 25), (24, 28), (27, 25), (26, 30), (27, 31), (34, 32), (40, 32), (48, 32), (35, 33), (38, 36), (44, 36), (52, 36), (39, 37), (38, 54), (39, 55), (40, 41), (43, 41), (44, 45), (44, 60), (47, 45), (46, 62), (47, 63), (48, 49), (51, 49), (50, 54), (51, 55), (52, 53), (52, 54), (52, 60), (56, 57), (56, 60), (59, 57), (58, 62), (59, 63)]
def r1sG : List Nat := [8, 16, 3, 3, 10, 18, 34, 12, 20, 7, 7, 14, 22, 38, 7, 8, 11, 12, 12, 15, 14, 15, 16, 19, 19, 20, 20, 22, 22, 22, 24, 24, 27, 26, 27, 34, 40, 48, 35, 38, 44, 52, 39, 38, 39, 40, 43, 44, 44, 47, 46, 47, 48, 51, 50, 51, 52, 52, 52, 56, 56, 59, 58, 59]
def r2sG : List Nat := [0, 0, 1, 2, 2, 2, 2, 4, 4, 5, 6, 6, 6, 6, 23, 9, 9, 13, 28, 13, 30, 31, 17, 17, 23, 21, 28, 23, 30, 54, 25, 28, 25, 30, 31, 32, 32, 32, 33, 36, 36, 36, 37, 54, 55, 41, 41, 45, 60, 45, 62, 63, 49, 49, 54, 55, 53, 54, 60, 57, 60, 57, 62, 63]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [51879698497536]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 10
  | 5 => 117
  | 6 => 447
  | 7 => 494
  | 8 => 169
  | 9 => 23
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf9ec5eb5f4238e81dc47797c9b14b28083389d7b5873415051d8767640972c4b39fc617111c873ba
  | 5, 0 => 0x986c9981979a9edb95076d51928db3f18edd47068d86477a8d511f088c12987c8b7749a088b6436987d7645a8090847c7f045c7e7d2b584c7cc1a19f7b9f304e78ea3761739b349b72d3f50672934b1b69b7b039610e225c60cbe1f0600e8e755f81fa5e5d3d0e1b5717005054d7b69553da3ad049b3cddf48ca3dc64832797046a651724572baf945651196423e548c41c97e763daa4ce83cfba1903b6a65a73290973e31d7b8da2e2f99812a8535a729ed69712947dba6230338d71fe2d6f71f50ff831f314d9a1c7daac718d5709517ebc8e5173b56af14056c8410c135dc106c32ba0de6d2e80b2723d2050d1fdd03c170230267d1ef00a4c504006074d7
  | 5, 1 => 0xfe8b22b6fc8da28ef9dbb65ff7925ee8f50bb24ef1df74b6f194317eefb835deeb5db790ea8bbceae97a9207e784cbebe5bf4704e4149681dfc3a59adfb649e3dcec5568dad55a57da035fb1d9b81c79d90cab8ed604ec58d5871ecad4311510d381a28bd1f57a8dd1d06d11cf6110ffce8231f0cc63fd5acc38817ccb8228cdc80d9c6fc7e79095c5e45286c2f94552c27f2656c1144e75bdaf2245b9f4580cb487e855b2fbc057af76b3e0a6b95c0ba661f066a3eead81a191ec55a08c484ea03eb8919fa1b8369c8fd1809bbb5bd59b25620f
  | 6, 0 => 0x22fdda5c2297ed73220d6fa721cab8b02185979320805976205fb0631f98ae2c1e32058d1dde27c81d6a2abe1d684afd1d436ced1b7c3edf1b2cb3d41a8d412c1a031ecd19bca2111950f7b81919bd7816ecbd8c166be1e915f51c0615e64ca614faef9d14c5679a145a24a81312dabb12af6c85120ae42c1119509a110c7901100872de1004b54c0fcee1d10f256f9e0e9512e50e7487840e6080520d80b0420d213aee0ca3b5de0b4c2b3a0b2a35890b04352e0adf83de09e0589b087d68c7079f08fe0765ced9073c0d4906cf47bf0678a51005efa4bb05027edc04e5a1150451a8b603be21a2037b783c031378e0021f703001949d8e007799680058f572
  | 6, 1 => 0x4463a5ae43ef7951435d4509432d31754224ddfd4205cfa941f1f9294103656f404f9a1940253da73efb99073ea9d4b93e55bd703de3d7a63dafb72a3d6089e83af869473af777873ae918933ad8ab843a7008e93a23b60839fb5db839e5b6e6393bb75a393b594f38fa59dd38598ee8383a77d137b5857b37a6ee9b367bb68f365b2b2e36286536361f15d9351c8c793445ac78331ad3b232530d6131db1b52314a9ce62fa5f2622ec89c072e3b858b2ddfc2db2dc261ab2d07d4a42cf067052c2927702bbf5d192bb50d872b239d9f2a819c1d296f81e728e50b55285e3d122813a490274169492606354625d69e1f25d3a225249b79c9247703a824477a27
  | 6, 2 => 0x6c918e146b27702f6aed36786a0153b268b83d3d670a7df966576c1e664b4a2265938c1b656fd6f36502cfaf63ee3a836386892062dfa7296241797561a6a2d0611f8b6660d6893c605add075fee19bf5f7a7af95f53628e5df5533d5d915def5ce704d55b3a1ab05a6b7ab359e427d459df37c55993eafb5969c31f58bdbb6f5742c6c557064e8356f53e3556bf809256af3fb1566a169f5661ee2d55a177f955588f3f55108e3f54cc5fa15317ee90523dfed2523c4bc951c1cbeb515faed6506210e74f206c2a4f1097324c5da7524bad4c724acaefcf4925c6be483ddd894786e7c747315852472af433471270d3469757b34626805544cc7c0a44a89a63
  | 6, 3 => 0x8b4aacf78b35b8b58b30229c8ac04aec8aa287a48998dbd28992f65b88b70745886bef7387d4bd6987c3b1a085ff6b48856d3700848ea53c8401eb20835b0774828bf0f480d0e0ea7fdb0c6e7fda4eaa7f707bdf7f405c637f3984f07e13018d7d258e107cb69b577c4e77bc7c29ec647c16a5be7c0b4faf7beb7e737bd629647bc75a0f7ba306b87ba061757ad4e9907a9dc4667a6980df7982b7d577f4edd9776821b7772c7e707641e2b275eef86b74dcc5c87462ff58743fc56d73c44ac673ad4a2672dcb68271e4a2007157edc1712c69b37123239c70b5e648708fda6e7059690c6fe98c426fc36f466ef9147d6e2407346d8f4dfd6d338f966d3049b7
  | 6, 4 => 0xb461afb7b3db174db367dfb8b33c5baab1f97e39b10f849aaef8d623ae146348adb569b6ad5c98c2acb95995ac9947d7ac69b9fcac498916abaed97eab4ae430aa42ad0caa39468ba8929608a7571f89a705aa9da6dd80dca64a7d24a4ef9920a4b2e9faa43c2b85a41b746ea3f1f359a3d2221da37972eca2b37d2ea18a6cf0a165447fa1275530a09f5a8c9f4ec5619f4a01bd9e7199fe9e0bd27e9c4138ae9c1a15d69baaee709a804c4c9a2133e099cca5e5998875c298b6b55a978521059783ff3596d70b0294f6edb894f24eaa942a8cc19406016993e34c34927202de90977c2c9051a7f78e6790dd8e62de8c8dbd3e698cd6d4f58cb51f488beb77ec
  | 6, 5 => 0xd9380961d8e6fcf9d87251c8d65cb6a8d647f64fd545b3b1d3938089d2a62a22d26199eed22aa2ffd13ecd09d12fc961d0436e03cf35f806cf2569d9ce6e7f36ce1a9a04cd5a9eeecb601696cb5c4864cb1bb160c9c0c485c99a91afc959e7b6c934b558c93300c1c9080c80c8e7811fc83b95c5c7b94c6ac685da04c6266787c525f4a0c2c17354c261b143c24b2f0bc21d9d8dc17dba6ec0b5521bc021bcacbfd42652bf6aa2dfbecf1180be80a1a3be189f3ebdde5487bce75020bcbc907cbcadb65dbc551bd8bb836975bae9cff8ba8f9233ba04dfd0b9626975b88f6f96b839177ab7f3edbeb64daf03b5d0c538b5a3e213b5389f21b4d3eb4ab474b0ca
  | 6, 6 => 0xff7b3ceffded5b0efde5e8ddfdae2d85fd33cb1bfcf85309fcd8e5b3fbc71390fb16a15afa483d98fa329b4df8740169f82a11adf7e0b72ff5a49b3df5424480f4192085f418733ff3356246f263c20ef11eb76bf0ecc4a8f04e18abef3e15c7ee85564bee1b04d2ee0d5b6fed414847ed341f98ec307b53ebd6db70ebb8b6aaeb98e0daeb81d30eea9fcf50ea244082e8e16311e88ca004e86c14a3e8074b38e79cbacee77d5e81e6f642f0e64a994be51c3e04e50a3ff1e43bbf82e36a0d1fe3374727e283b555e2666d61e12a5682e068ed39e0523e76de3a10e5de2005f0dddfe32edd37bad1dc85ddfbdc84146adc315000dbd77df8db4e8362
  | 7, 0 => 0x224a67ed21ea349621e86b0521bc88db2195a69b21957c722140ee771f56c3cd1ee8be851eb3f62f1e9742441daf8ff81daf4a3a1cd5a4881c6b364a1c34d9931bf318101b85005b1af5031e1a76b50e1a64766c1a03afe11929eff61901b2e5185ae1601840553e174a85a716ed244d15dbd96f14c64409149a4ea1148f4d1a13fda56313c0ad1d135fc07e12bef5891234937e1212edd911073eed10fc144410e31f4f109879331004721b0fd2311f0fbf49090f2caad00ef6aa630d16ec7b0b97aadc0b1fadd70b1cb3f40822c4d2069d9d1606675ff605a82a2b050deacb0482adbf042d2038028e484802120cf8020d503801dfe0b300bd6281009978f5
  | 7, 1 => 0x4629c5f3461cc42045b5059c45b2bcb64520d30e44b1d3e7432ead39429821b64292c41e423d3c4e422d5b344175bff84003b8283f9875363f96f1e83f8b43af3ec2d8833dbf727f3cace7b33b1e11703a45614a38f9f1d038c5ae493899b8e13535d36d33f8b6f933de028e333e9b983209779031b6f59e311656bb3040cf6a2f97151c2f84576e2f7f51062f442ad52efe3d632e51c96e2e31f8322dbec5b62d4d2e3b2d272de02b343acd2b16e2c12a01cb0029d7c18729c7eff629ae9b7629a952ec2988c78b289b9dc2271f2c6226be4a4f260ac48525e11a54250c83f124deb01a24b3998823efb98523be796123aa1339239e6780234439c922f43aa0
  | 7, 2 => 0x6564da5565542bc06539ae4665040be864a6aa8e63fa268d63f85cfc63a598926397df7663965c2861e7c87260ac51f3605add075f83829a5f1a61625f16df6a5ec5d3675e790f115e44cb8a5da62f275d97f1e35d915def5d7c35235aca5d735a5f463859b7ce73587d614a5828d34f578894d156aa40985661ee2d56590b95562b742b5604e29b55bfecab557f6657557784d654fe6e4754572357542a9fec513adfe15102dbdc50eb94b950e4a56e50d9319f5047ce895043da794f85cab54de1bf624d8edfa44cc3be474cadf95a4c9a3d324c1a44844a47a5564a32b6c949ca78f449a6da61496ed6c6491c785648de1a5a48d17bbd47f5093c47ef23c5
  | 7, 3 => 0x844d2e45840774ca83b377ea83254c688289e7c28288332b81a6e3df81975c238167be348127829e811a9ba1810e7ed480184bef7f8b9f887ec9c7b37e5eb0787dfc7e8b7da7f0907d0b4e037c8e73657ba061757b8cbbd17b822b077b09e3c77ae0b4217aa9aad879e9692e7976ef1678d2386378bfd54977c470ab776db15b76eb9d00769ada327464174c7404923d72570f6b7242db8871db4a9a718e49e4712d4622711b87ca708a57376fc6c2976f2dc9df6f25f7a26e9b95976e8dd18b6dc9e3346d7b8cdc6d6e41066d3049b76cc879026ca5bfe46b9ca6a46ac5e7666a145e3369b46fdc689eda7668377a7466eec37266b1cb2c65ae5977659ebb80
  | 7, 4 => 0xb01c628bb00e18b2af470c66aeb5b1dbae1bfba2abbbc2b9ab3bca0baaf7e2b6aa01b232a9013f4ba5dc14f4a5a64e1fa5669223a4b7b929a3333e67a2f08771a26028aca1937491a17d41eca0890108a059fd589f940a7d9f487e6f9c963e4f9c6f382f9c6aba419c3c10989bcf38699bce6d3a9b27dcd09ae20b659ae041d49a9a44729a8d7d6a9a5f2e3199a770e09913e9cc9864db649811f11d97e410729775385a96ffbe7a952cb06294412ab392bd2e2e927c61be9260211f9253cc70904504a78ff1b1598e1df7b78e1d627c8d9225708be51f988bb6cc588b8ad6f08ab8cb878a25c7cf888e700e888b2a708747c2c385e004aa85029fdb84a813ad
  | 7, 5 => 0xcc65a5becb17fcf8cabe2c2bcab58ebac97a183bc93bb148c928a34fc840f805c758fffbc71291d2c701cf45c6d99631c505a12dc47f67f3c4596798c42d8921c3358b05c2ab68a6c2155b90c1bb2dd9c1009540c0db8ca4c0bb0143c06ea26fc06128a6c05f5f15c00c9aabbfcdd77abfa287cabf2fb475be8dc4b3be3ad37fbd8252a2bd585493bd13540cbca58debbbbb2494bb8ff885bb35131db9cccbd2b987cb9bb911a0c1b893cf1fb88ec8b7b853a286b748f89bb73d5cbeb688fd85b6877a37b4bbb986b4265a72b3d27f62b39d7002b387cdb7b31142b1b2be1327b274a0a9b21cccbcb1e8c0dcb1918fb0b186cf62b135e999b04752d7b02ea413
  | 7, 6 => 0xe81dce71e7892b74e7179415e6c7ab20e61c5f1fe59d96b3e4ae5858e3879866e2cbffe1e2a3a791e244b55ee1b36f7ce1587066e10f15c6e0b4305edf858a7bdf30fc80df240068de8ede08de0de5f8ddab454adc93395fdc8e32f7dc530cc6dc4f4c14dbed1fdddbc31d8bdb9f9a57db73afb5da8db1f2da5c102cd90aeeb5d88225c5d85dfb23d825c4b2d7f3bdead770e5e0d710acf1d6bd7d67d697a97cd65dfb8ed5fe0fffd5fbe00cd4887a32d42e0e53d3eac63ed3cbe778d3571d07d2f50777d2b65212d21b65e2d1bae5c2d164ee90d14fce87d024a187cf933ecbcf7f9174cf3b7f10cef74cf6ce502207cdd1d230cdaf5712cd9ac8e7cc680d25
  | 7, 7 => 0xffbcfeaeffae985cff57898aff0a3806feb59004fe00d918fdfa76aafdf3c631fdaefc54fbec75b6fbb0c861fb2192b8fae495a2fa5897d9f958ea92f8d63a48f8a778f9f8976c2ef8356f53f7568747f6b5bc52f5e05daef5d4c644f48492a0f47b4343f3eb797df2810ca6f27b317ef1ce1097f015890befc142ddefa703a7eebace89eeb4623aee60f2f9ee138399ed8b6281ed2ee0bfed07d4adec58b372ec41d777ebaed3bfeb9e1ad9eb55f973eaf74023e82cf361
  | 8, 0 => 0x6438425e63d8096f6013f4555f938c875a910ab559af2fc255c46a9955239fa453d9ee5052691c364f1c75a54edcb80e4e828a574d2885244d26bb934cd3f7294a258bc547732a21477294e646e757da4307780a42de07433fd89f2f3fd242ec3dfd46173d7b1e3a3ce83b323afc16493a1aa6c236209e15336115602ff00c9c2e00a7792d505d862a82788c293216bf2781934224f1d90e2373bfe121f40ce02043f5dc1f28e87e1d0c61251ae55435180356601780280516ed244d141f8fdd13b478a211c9fc5910dfc44d0fff73020feca8e60f970d4b0eccb7400de1f81f0ac3db090a6f4d0e06e4120e03320e78031fab5e02c409300226ae2700f26ece
  | 8, 1 => 0xbbc01f92b9a45e1db940c30cb6c9277eb5e0fc76b3c7f7b0b22b6cb2b18aa1bdb040f069af359018a99d0106a9536d8da9167547a8fc3611a7de7870a768b603a6cb0c5fa65d0717a558841ea44c728da3bd12ad9bce994c9b237b579a64483097e410729763186294ea21508ed4acb68dbf9f568cac4f718c0b847c8b3625d88ac1d32889b75f9f8911bc24859d96c684fccbd184135e95810644fc7d82bb8b7b822b077b7c8fb079200ff077e2f71d764d3db574e52aef739f2b3971e9018971e3fb2171a8d4f0700149d46dd672446d7b8cdc6c66751b6c1345916af4746f6ad542766983d67d679e3ab867712e0c67360e8c64ede01564bb1a68644d1520
  | 8, 2 => 0xff0a3806fdf4a2a0fc8e1f15fbed5420fb62f215fa359d84f98cef47f8eda7a0f8ec2452f77c0b91f6021a1df39a93b4f179c596ece124ddeb406b8feb0c2808e44ff14fe2874929e2295a12e1c5cac5e0b0bd65de33e284ddb2f137dd44ebefd7a6873cd7047ca4d6fa1347d6363344cff609b7ce904c00ce1b7673cdef810bcd52d7cdca86cefdc70cbdc8c66c1ee5c6579413c4ecdd46c11b76cfc060a091bd15572d
  | 9, 0 => 0xf9554771f92dd199dcc8f24bd43a869fc43bc065c02871deba47a138b749d50ab03b1c5f9437159c8ff96af68f8b65ae8061f03262a89ff744efaef6448b58423ef2c9303e51fe3b3d084ce7272ba4ae242a74e0196926bf167ebc1d
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000fffff0f30000f0f70000cccccccc888888880033003300770077ffff0000ffff0000f0c0ffccf080ff88ccccccccccccccccaaaaaaaaaaaaaaaa
  | 0, 1 => 0xffffffff03030303c3c3c3c3c3c3c3c3ff00ff00ff00ff00eeeeeeeeeeeeeeee0f0f00000f0f0000ffccffccff88ff88ffffffccffffff88f0c00000f0800000
  | 0, 2 => 0xfcfcccccf8f88888ffcc0000ff880000f0f0f0f0f0f0f0f0ffffffff00000000ffaaffaaffaaffaaaaaaaaffaaaaaafffffffafafffffafaf0f00000f0f00000
  | 0, 3 => 0xfffff0f0fffff0f03333333377777777fafaaaaafafaaaaa0f0f0f0f0f0f0a0af0f0f3f3f0f0f3f3cccc3333cccc3333f0f0fffff0f0ffffcccccccccc88cc88
  | 0, 4 => 0xffffaaaaffffaaaa0f0fffff0f0fffff0f0c0f0c0f080f080f0f0c0c0f0f0c0cf0f3f0f3f0f7f0f70f0f0f0f0f0f0f0ffcfcccccfcfcccccffffffff00003333
  | 0, 5 => 0xf0f0f5f5f0f0f5f5aaaa5555aaaa555555555555555555550000333300007777ffffccccffff8888f0f0f0f0f0f0f5f50f3f0f3f0f7f0f7f0f0f0f0f0f0a0f0a
  | 0, 6 => 0xcccccccccccccc880f0f0f0f0f5f0f5ff0f0f0f0f0a0f0a0ccccccccccc8ccc8f0c0f0c0f080f080f0f0fffff0a0ffaaf0f00000f0a00000f0f0f0f0f0f5f0f5
  | 0, 7 => 0xf0f0f0f0f0f0f0a00000555500005555f0f0f0c0f0f0f0800f0f0c0c0f0f0808f0f00505f0f00505fffffcfcfffff8f8fffcfffcfff8fff8f0f0f3f3f0f0f7f7
  | 0, 8 => 0xffff0000ffaa0000fcfcfcfcf8f8f8f8fffffffffafafafaff88ff88ff88ff88ffffffffffaaffaa3333333333333333ffffffffaaaaaaaa0f0f0a0a0f0f0a0a
  | 0, 9 => 0xffffffaaffffffaaffffffff88888888f0f0c0c0f0f0c0c0ffffffff333333330055005500550055a5a5a5a5a5a5a5a505050505050505053333333333223322
  | 0, 10 => 0xcccccccccdcdcdcd0f0faaaa0f0faaaa0f0e0f0e0f0e0f0effffccccffffcccc8888888888888888f0f05555f0f055550000333300003333aaaa0000aaaa0000
  | 0, 11 => 0x110011001100110f0f03030f0f03030303030303030303f0f0c0c0f0f080800f0f08080f0f080800000000555555550303030307070707ffffffffaaaabbbb
  | 0, 12 => 0xfffffffffafaaaaa0000050500000505ffffffff000003030505555505055555fffffffafffffffafefeeeeefefeeeeefffffffffffffafaffffffff03033333
  | 0, 13 => 0xf0f05050f0f0505f0f0f0f0f0e0f0e0ccccccccccccddddfcfcfcfcfcfcfcfcf0f1f0f1f0f1f0f1ffffffffffffaaaa0000000000550055ffeeffeeffeeffee
  | 0, 14 => 0xf0f0f0f0f0f0a0a0fffffcfcfffffcfc0f0f0e0e0f0f0e0ef0f0a0a0f0f0a0a0c0c0c0c0c0c0c0c0f0f0f0f5f0f0f0f5ffffffffffffffaaffffffff00110011
  | 0, 15 => 0xf0f03333f0f03333fcfcfcfcfca8fca8f0f0f0a0f0f0f0a0fffffffffffafffaf0e0f0e0f0e0f0e0fafafafafafafafa0000f5f50000f5f5aabbaabbaabbaabb
  | 1, 0 => 0xccccccccccddccddffff8888ffff8888ff0fff0aff0fff0affffccccffaacc88ffffffff01010101ffffffff0f0f0a0a00007777000077770f0f0f0a0f0f0f0a
  | 1, 1 => 0xf0f0f7f7f0f0f7f700000055000000550000000000005555ffffffff00001111fffff8f8fffff8f8f0f0f1f1f0f0f1f10000000005050505cccc0000cccc0000
  | 1, 2 => 0xffffffeeffffffeeffffeeeeffffeeeef0f0e0e0f0f0e0e0f8f8f8f8f8f8f8f807070707070707070101010101010101ffffffffababababffff0a0affff0a0a
  | 1, 3 => 0xffff0505ffff0505fffafffafffafffaa0a0a0a0a0a0a0a0f0f0fafaf0f0fafaffffffff30303030fcfca8a8fcfca8a8ffffffffffeeffeeabababababababab
  | 1, 4 => 0x111100001111ff00ffaaff00ffaa0303333303033333ffffffff0a0a0a0afefefefefefefefefffffefefffffefeffee0000ffee0000fffaffaafffaffaa
  | 1, 5 => 0xf0f08080f0f08080f0f0fcfcf0f0fcfcff0aff0aff0aff0af8f88888f8f888885555000055550000cdcdcdcdcdcdcdcdffffffff0000aaaaccccddddccccdddd
  | 1, 6 => 0xffaaff00ffaaff000005000500050005fafac8c8fafac8c80000030300000303ffffffff33330000fffefffefffefffeffff0303ffff0303aaaabbbbaaaabbbb
  | 1, 7 => 0xa0a0a0a0a0a0a0affa0ffa0ffa0ffa00c0c0c0c0c0c0c0c33330000333300000000aaaa0000aaaa0000cccc0000cccc30303030303030305050505050505050
  | 1, 8 => 0xffffffffa0a0a0a0ffffffffaaaa0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x302050040a06010040a0605004090801004090805004020100074060100044020500074060500044030201004
  | 5, 0, 0 => 0x30a2115005200d151a0051f0d100c0550d10001e07503131d15055030d05001c513100500075140d1b1a00503131918005030a17150050916150500514131001125110d1005005031001000450f030d0e005030d0c050b5
  | 5, 0, 1 => 0x30d19052d50d1005002c51f1310180052b0d050026503230100045030d2a05005030a050029503131800285270d0500265030a05002550d190c05075030d050024503230500045031318000b5091615010050d0c0522075
  | 5, 0, 2 => 0x30a01000b5150500040750d100c050750313311800503133018005030a05000b5140d2f012e5030a1901005030d052d0b503131d1018513191800075030a0100295030d0c05265030a010025513180022075030a1905005
  | 5, 0, 3 => 0xa010022075030500220451f0a1001005031335340050a190500075030d19001e50d19052d075090333050051501000407503131905005031332010050a0500220750d052d220751f0a1005005031318002651f0d10052d5
  | 5, 0, 4 => 0x130500220751f13100500503393305005030a0500265030d052d265030100220450a190100075030d001e0b509033301005031305000b5030d38050051335180007503131d15185031335370051310180007503131800365
  | 5, 0, 5 => 0x140d3b0100503131d100550d19001e0750a1005000750d10052d075033933010051319050007513320100075030a0100265030a2305005030a17100053a0d1005005090a10050050d001e220750a3305000751f0d10001e5
  | 5, 0, 6 => 0x3330100045030a0801005030d2f050050a1001000750310050004503133f18005030d190c0550d1005003e5030a2301005090a1001005030a3d05005030a21100050a33010007503330500045030a0805005030d05003c5
  | 5, 0, 7 => 0x30d0500405030d1b05005030d001e265030a3d0100503130500265
  | 6, 0, 0 => 0x4c1f0d1001006141001004b07614030d014a49643031315004861413012d22076034713151800614030d192d4260d4615050007645030d0500226410d0c012207614034401000b6141f1310012d60003131800225140d1b00420764313150042076411f0d100c016
  | 6, 0, 1 => 0x4303130100286200d15004207641030d0042266140d2f01503e6144f13100042614031000424b641030d0100246030a15100100600140d151a0050014030d0e00514031d15014b64e0d1001000764c0d01002207600270d10050052b0d15050007600030d4d05005
  | 6, 0, 2 => 0x431f13100100641030d15570064c0d19010007614270d0100566140313010055641270d01002660f030d0042226000a150500075540d150500076141319012d076000d15052d075140d100c5307614034d01004b6410d190c0107614030d5201006140d151a00516
  | 6, 0, 3 => 0x14440100220764313151800076030d1901005a6030d15050059641030d2a01006140d2f10010064c030d1900426141f44100100627030d050022614030d2d420b658030d15010064313010022076030d190105006030d150c050760f030d1001006002b0d1005005
  | 6, 0, 4 => 0x30d100c05560030d10010064313190100076140d10012d3e641030d19012d643031501005f6030d4605002264313150c01076140d01005e076030d1505005d600030d5c0500514030d01005b61f030a150500614270d15012e643031300422261f030d15052d6
  | 6, 0, 5 => 0x1403100c014b60313151005006030d0105000b614030d2f012d614270d2f0150614631310010060f030d15012d64303131d1001614441901000761403136215016410d10004207614031321150c62b030d0500226000a15010007561030d15050060003150500045
  | 6, 0, 6 => 0x30d1510001e614030d0e005d6030d01000b5a667030d1505006140313012d266140d100100666141f0d102d42600030a050022520030d10010064c030d00420b654030d050022600030d052d22565030d150100641030d0c012661403131501646144f13100c016
  | 6, 0, 7 => 0x31315180007614030d012d40641030d012d0b643036835010061403136b01006030d150c0522614030d1b012d66a0d150500076140d5201003e603131001006964c030d01002664303681001006430313300100641030d19050061f030a1501006140d2d4222076
  | 6, 0, 8 => 0x20030d15012d6710313151800670031315010064303130c01226140d192d42076140d01006f07614110d10012d641030d21100c64303136e01006430313310100641030d156d00614031319004264303131800226030d6c100500600031501000450313350100696
  | 6, 0, 9 => 0x45030d10050061f0d1001005a6140344010026641030d05000b6410d100c010760013150500075140d1001003e60d010500220764c1f0d1000426000313101800503133001006960f030d73005d614031372010061f0d10010500600030a01002254303130100266
  | 6, 0, 10 => 0x140313150178600030d770500514030d2f0100614031300420b6411f0d10012d676030d15050064c0d1001000760f030d150100614030d0100756000d15001e0750d010022075a627030d74050060014030d014a50003133518005141310012d0764c0d004222076
  | 6, 0, 11 => 0x41031319010061f030d15001e6031315180022600140d15012e50d190100075a64c0d1900420761f031315050064303687b010060d7a15050007614270d52010066a030d05002260d19010500076140d010022796410d012d220766a030d7705006030a161505006
  | 6, 0, 12 => 0x270d151005006411f0d100500600030d190500514030d2d42266410d19012d07627030d10050063a030d150500609030a1505006431310010007614030d012d2464303130100366140313190c01660030d15010067c0313151800614131001003e614030d1b01006
  | 6, 0, 13 => 0x140d2f012d0764303134d0100620030d150100603137e1501006030d15052d0760003130500225030a16150100614270d012d26643031310004261403132f01006410d050022076144410010007643133501000760f031315010064303131d150161403137d00426
  | 6, 0, 14 => 0x140d1001008162b030d10050064e030d190100614030d7a014a6141300422207620030d1b0100600030d001e225140d0100263e6140313010080614030d7f0100600030a3305005030a15050007614031901004b6141f1310004264303133500426030d461005006
  | 6, 0, 15 => 0x30d10052d5141113100100620030d4d0100600030d05000b541030d21150c6030d010500266030d7a0500226030d17100500609030a15010061403130c010b614030d190c536140313010040641031301000b6410d1905000761403131b010062b0d151005006
  | 6, 1, 0 => 0x141500424b07641030d012d266030d15100c056140301000b4b600030a3301005030a1501000761403131d10426200313150100682030d0100406140d102d42076030d1505003e6030d0100265a6141319004207600030a10050054c030d004226654030d1005006
  | 6, 1, 1 => 0x7103133501006030d15052d22614030d0c530b6430313100c01600030d740500503390a1505006430313351800614030d6c0e00683030d15010061403137d0c0161427131d10016030d211005006030d1d100500643031310180064e030d01000b60368150100696
  | 6, 1, 2 => 0xd05002207541030d05002660d1001050007614130c0122076140d2f0100076001f0d1005005030d150500496411301002207600030a10010050f0d150100076140d1000423e6141f13100c016430313350c01641030d1900426030a150500226411f131001006
  | 6, 1, 3 => 0xf030d6c73006140d1b0100076140313004226641131901000761403130100246141f1001004b614860d010026614030d2f0042614031315011260d100100075a61403850100406840313150100611030d150500614137b01000764c0d1000420760f030d1500426
  | 6, 1, 4 => 0x31315050007641030d00420b614030042224b614030d1b00426030a15010022614271301002664103131d10016000d1905000754e0d0100220766a030d100500603390a1501006410d10012d0761413190c01076000d150c050754e1f0d1001006140100224b076
  | 6, 1, 5 => 0x1f030d150c056141901004b0760313153518006200d15010007614110d1000426030d15001e07614540d1b88006140d0c53220767c0313350100614150c014b0764303131587006030a1505000464303133f01006031315101800614030d0042406141f0d100c536
  | 6, 1, 6 => 0x14031319012d6000313100500541030d190c016148b0d1001006030d17150500614030d8a01006410d1001003e620030d15004261315010007696410d100500076144f131d1001614031d10014b60f030d010022643681501000764e0d190100076030d150500896
  | 6, 1, 7 => 0x30d0c052254103130100266411f0d1000426030a1501000461403131d15426031315870069641030d2f010064c030d1901006141310004207600030d10001e5140d5210010068c030d150100603131500426960d6c15050007620540d1588006140d190c53076
  | 6, 1, 8 => 0x14030c01224b6031315050022614540d151a00641030d0100406030d1505008d641030d1b01006450d15050007600030d0500265001315180007554030d4d050061427137a10016030d211505006030d7a1005006030d1d1505006410d0042220761403130c01266
  | 6, 1, 9 => 0x430368010022614131001008e64c030d01000b61403441901006410d19004207614030d0042246144f13010026614030100264b6030d15001e22641110d10010067147131501006140313012d0b620030d0100226030a153305006430313190100641030d0c010b6
  | 6, 1, 10 => 0x140313100164614030d0c53266030d1510052d6030d6c0500226031315180069614900d010040614270d00422662b030d5c05006140d1b880051614030d8f01006030d1505002c61f03131518006140313621001603130100226964e030d010026614031321100c6
  | 6, 1, 11 => 0x140d15012e3e691030d150100643031301000b6200d158800516000d100500075030a153301006030d1505005164103131d1501641030d01001c61413100c01076270d15050007667030d10050060313150c016964113100100076030a151005006
  | 7, 0, 0 => 0x410d15050007614270d6c100100741030d1501005d7411f030d15012d74c030d1501000771497031315010071496030d950100714030d94100100714030d6c1000427140d1901005307714030d0100225d714031315012d0774127030d0100227140d1500420751714030d15010093714030d150100927
  | 7, 0, 1 => 0x140d0100422207700030d0100225a61454031310010070014031310012d60014031301000b6004c030d00422261403137a010022714270d1001003e76141030d1501007141f0d1001004270041030d100c0161403131501005f7000003131505005144f03137d0100700030d01050022614960d150100077
  | 7, 0, 2 => 0x14030d9a1501007411f030d15050071427030d2f01007140d15012d073e799430313150100741031315100100714030d15019800743031315010007700140d1501503e61427030d7400427004c030d100100614030d1501004971403131501003e7001413150042076140d6c15012d0770000030d15001e5
  | 7, 0, 3 => 0x140d1901004207714030d2115012d714030d7a10012d7009b030d150042614030d1d15012d71403132110010071403131d100100700030d15100500600030d7a15050066741030d15010071403441501000771476030d1500427140d1001002d0774154030d010022714031315100c0170041030d012d226
  | 7, 0, 4 => 0x144f131510010071403151001004b714031315012d227144f03131001007001403137401006001403137d0100641030d150c012271403681310010076a410d150100077141f03131500427140d7a15004207771430313150100714030d7a019d4970014030d012d2661454030d4d012d700140d9c0100076
  | 7, 0, 5 => 0x41030d050022614039e1310010071427030d10004270014034410010061411270d100100700141f1310010060043031335010061403131501004974e030d1510010074c030d15010022714030d15010081714030d10010051741030d6c100100714030d0100532671427030d0100407004303131001006
  | 7, 0, 6 => 0x1403a01310010074127030d7401007001413150c010764541030d100100700411315010007614030d152d4207700140313004222614030d6c012d22714030d15100c537149f030d150100714110313150100714030d190c0100714270d1510004270014130100220761496030d01002270014030d1900426
  | 7, 0, 7 => 0x1403131d100166a41030d7701007140d150100073e71403a11315010071403441501002270041030d77010064176030d150100700140d10012d0761454030d1b0100714030d15012d5177c430313150100743540313150100700141319010007600000d15050007514270d15012d077430313150100227
  | 7, 0, 8 => 0x14030d4d012d6004e0d15010007614030d1500423e7140368137b01007141f0313150c01714030d0c01000b71454030d1000427411f0313150100700141501004b0760014030d102d426410d7a1501000770014030d00420b66a41030d0100227140d1001005307714030d01004226714030d7a0042227
  | 7, 0, 9 => 0x14900d0100226030d150100075a70041030d190100614030d1001005d700140d150c530764127030d10010074c030d15004207714a2030d1501007030d150105000772054030d150100741030d1510004271454270d10010070014031500424b614030d0042225d70014270d10012d6001f030d1505006
  | 7, 0, 10 => 0x14270d1d100100741030d15012d0770041031301002260014030d7400426140d15010049077000f030d15010064e1f030d1501007140da315010007714540d15012d077141f031501004b714030d21100042714030d1d100042741270d15100100714136c15010007700140d1001003e614030d012d22497
  | 7, 0, 11 => 0x141f030d150c537145403134d0100700141f0d1000426004c030d100042614030d1500424971403132115010071403137a10010071403131d15010070000030d05002251427030d012d22700030d100105006001403130c012260014030d2f0100614030d152d4222714270d2110010070014030d73005d6
  | 7, 0, 12 => 0x14030100224b614030d15010051741030d7a01002270014030d1b010061496030d740100714030d15012d5d7140d0c0100220771411030d150042700a4030d010022614030d0100223e700140d004222076141f0d100c01007140d1001004207700030d1001005a6001403130100266001403137b01006
  | 7, 0, 13 => 0x140d19004207614860d1501000770014110d1001006148b030d150100714030d100100a5741030d1501003e741030d150500077004e030d010022600410d15004207614030d1b01005171454030d01002474154030d10010070014030d01004060041030d10012d60041030d01000b60000030d150c055
  | 7, 0, 14 => 0x41030d21100100741030d1d100100714030d4d0100517030d150100225a70020030d15010061403131510012d70014270d10010061403131500420774c030d1500422271403136c0100227140d190c01000770014030d0c5322641030d15100c017001403150c014b6030d150105002270014a6150100076
  | 7, 0, 15 => 0x1403131501005171496030d100100714030d15a8010070041030d74010060003131501006960041030d100500614271315010007714030d01002249714030d150100a771403a0131501007411f030d15004270043036815010064c030d15100100720030d15010051714030da301002271454030d012d227
  | 7, 1, 0 => 0x4111030d1501007001403134d0100600410d010022076140d94150100077140d6c1500420770f030d1501005d700140313100042614030d6c10012d700411f0d100100641030d150100497001403131d1501600030d6c15050060014860d1001006142703137a1501741030d15012d227001413100100076
  | 7, 1, 1 => 0x1486030d010022714030d1d150042714110d7a10010070045030d150500600410d150c0107641030d15050022714034415100100714030d1501005d70000031315180054303131535010070041030d00422261403131501008e714036c1501004b743031315100100714030d1901002d7001427131001006
  | 7, 1, 2 => 0xa90d15010007614031315004222714270d7a1001007410313150100077004c0d15010007614030d0c01002671427030d74012d70014030d004226614541315010007700410d1901000761454030d4d004276a41030d100100700141315012d0760014030d010024614030d21150042714030d7a1000427
  | 7, 1, 3 => 0x14030d21100c00714031501004b07714030d15aa010071403131501005d7146813150100077141f031315012d714030d01002d0b7140d7a15012d07741030d150100897411f030d150c01700030d15050007614270313010022714030d7401003e71476030d15012d70014270d0100266140313150c01077
  | 7, 1, 4 => 0x1427030d10012d714030d150100a57140d150100075174e030d15010007700140313100c0160027030d1505006410d6c15010007700431315010007614030d15102d42714030d94010022700140d10012dab614030d6c004222714030d6210010070041031310010064c1f030d1501007144f13150100077
  | 7, 1, 5 => 0x14030d19010053714030dac10010070041030d0c0122614030d1001003e714030d150c5307700140d10004207614030d15004251700430313150042614030d10010064714270d1510012d7149e1315010007714270d1500420770014441501000760014030d19012d6144f031315004270000030d1005005
  | 7, 1, 6 => 0x2b030d1505006431f031315010070041030d01002664154030d4d0100714540d15880051700144f1310010060014031001004b614540313010022741030d21150100741030d7a100100741030d1d150100700140313012d22614039e131500427140d151001003e7140d100c010007700030d461505006
  | 7, 1, 7 => 0x30d150500226001403ad0100226140d01002d22077030d15100105007140313150c012270014270d100042614030d2f1501007141f03441501007141f0d1001002d74103131501002274303131501006970014030d4d0042641030d1501008d7004e030d1001006004c030d010022645410d150100077
  | 7, 1, 8 => 0x14270d1501503e700140d152d4207614036813010022714030da310010071486030daf010071454030d10012d70014030d012d0b600140dae0100076030d151001005a70000030a150500514030d7a012d2270054030d15050064c030d1510004270000030d15052d51403136c10010070014030d100c536
  | 7, 1, 9 => 0x1454031501004b71496270d100100714030d01002251741030d1510012d741030d15004207741030d6c01002270043031301002261403150100224b714030d0100530b714030d1b15010071496030d4d0100714030d100100497144f0313010022714030d1501b000714030d15012d3e714540d150042077
  | 7, 1, 10 => 0x14030d1d10012d7144f0313150c017140d1501005d07741270d1501000771403b213150100714039e1301002271427030d00422270014034401002266741030d100100700430313151800614630313150100714030d19010042714b1030d15010074303471315010074e030d150100227140d1901002d077
  | 7, 1, 11 => 0x41030d100042614039e13150c0170000030a150100514760313150100714030d150100b4714030d1500425d70014030d74012d600b3030d150042614030d150100667141f030d152d42714030d150c5322700430313150c01614270313740100700410d10010007641030d15010051714030d2110012d7
  | 7, 1, 12 => 0xd150100075a600140d012d220760041270d100100614030d6c73005d714030db51501007004c0d1500420761486030d10010070f030d6c150100714137a1501000770041030d4d0100600141f0d10012d614030d15012d49700140d15880051641030d151005007000d150105000764541030d0100227
  | 7, 1, 13 => 0x140313190100641540d150100077140313150100b6714270313100100700410d15012d0761454030d00422270014030d2d42226140d0100532207714030d2f01003e714031315100042714030d0100420b714030d62150100714030d21150c007141f0d1001005371411030d15012d714860d151001007
  | 7, 1, 14 => 0x14030dac15010071f030d1501005a741030d150c0107714030d1501003e714030d01002d2674c1f030d150042741030d15004222700140d19012d0760014030d019d49614030d1501006474303136c15010071427131510010071f030d150105007006a030d1505006
  | 8, 0, 0 => 0x1454030d15012d70014030d15012d227141f030d150c01008001403136c1501007000014030d740100614030d15010042078000014030d150c53600141f030d15004270014030d2110010070014030d1d100100700004e030d15010060041030d151001007000014031501004b60041030d7a15010070014030d10010053700140d150c0100077
  | 8, 0, 1 => 0x1403b7150100600140313150100077000041030d15004260000140d19010007614030d6c1501005d80014030d0c01002270000410d150100076000014030d00422260014030d10010042714030d6c7a1501008001411030d15010070000140d01002207614030d150100532280000141f0d10010060014030d1501004970014030da31501007
  | 8, 0, 2 => 0x1427030d7a1501008000041030d01002260014030d9415010070014030d6c15004271411030d7a15010081454030d15010051800140d6c15010007714030d151001002d800001403131001006000014270d150150614030d7a1501004980014270313150100714030da37a150100814030d1501004222800411f030d1501007001486030d1501007
  | 8, 0, 3 => 0x14030d1500420770014030d6c010022700140d1501002d0771476030d6c15010080014030d15012dab700004c030d150100600145403131501007000014031315012d600140313150100227000041030d150c0160014030d15012db87000014030d0100266001454030d4d010070014030d2115010070014030d7a10010070014030d1d1501007
  | 8, 0, 4 => 0x1427030d150042700001403441501006141f030d1501002d80000140d1001000760014030d1501005170041030d6c15010070000430313150100614030d151001005380014270d15010007700144f031315010070014030d150042b970014036813150100714030d150c01000781454030d7a15010080014030d1510012d70014030d7a15012d7
  | 8, 0, 5 => 0x14030d1500422270041030d15010007714030d151001004280014540d1501000770000140d15012d0760014030d01002d227149627030d1501008004541030d1501007000014270d100100600140d15010007bb7000014030d4d010060014030d100c01007000014030d7a019d6000014030d100042600140d15010007ba70014039e131501007
  | 8, 0, 6 => 0x140313151001007001403137a1501007147654030d15010080000030d15010500614030da36c1501008149654030d1501008141f030d150100538000041030d10010060014030d1501005d7004127030d150100700141f030d15012d7001427030d010022714030d150c0100228001454030d1500427000014030d152d42600140d15010053077
  | 8, 0, 7 => 0x1403be15010061427030d1501003e8141f030d1501004280014030d6c10010070014030d010022bd71427030d6c1501008004154030d1501007000041030d15012d60041030d1501002270014030d010053227001454030d010022700140d150100420770000030d1501005a6000014030d012d2260014030d150042bc700004c030d1500426
  | 8, 0, 8 => 0x14030d1001002d700141f0313150100700140d7a150100077001476030d15010071454030d6c1501008000014031315004260014030d6c15012d70014030d010042227001427030d740100700001413150100076001496030d150100714030d1501002d078000041030d15050060014030d010022bf7000014030d6c73006000014540d1588006
  | 8, 0, 9 => 0xc1030d15010060000140313150c0160000410313150100614030d1501005307814030d1501002d2280014030d15012d077000014031301002260014270d151001007000014030d19010060000c0030d1501006001427030d100100714030d15100c01008006a41030d15010070014030d1510004270014030d7a1500427141127030d1501008
  | 8, 0, 10 => 0x14030d1501003e70000140d150042076001454030d1001007000014030d10012d6000014030d01000b60014030d7a0100227145427030d1501008000000030d1505005001427030d15012d7
  | 9, 0, 0 => 0x14030d150042600140d15010007614030d1501009d714030d15100100714030d7a150100700140313150100614030d15010042714030d15017300714030d1501005371454030d15010070014030d15012d614030d1501002270014030d10010061427030d150100714030d1501002d714030d150100077
  | 9, 0, 1 => 0x14030d15018800714030d6c15010070041030d15010060014030d010022614030d150100507141f030d150100714030d150c01007
  | 10, 0, 0 => 0x14030d1501006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 68
  | 9 => 60
  | 10 => 52
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffdd8003feedd071002203e401122e0ee5ccd01a9664c071002203e401122fff00227ffc01122000ffdd8003feedde0ee5ccf39b97e7ca0aa544501a9460c
  | 0, 1 => 0xfffffff8c040a043181e3cb0f878fe03f80fe117c03f8891e0ee5ccf39b97e7cf8f00027c1c00022f8effddfc1bfeeddffffffffffffffff0000000000000000
  | 0, 2 => 0xe7ee5ecd3fa9774cf8e00007c1800000070f9f803e3e7f80fffffff800002040f8aff557c1bfce9da0aa5ccd01a9664cffffdfe7ffff7fae070002003e001100
  | 0, 3 => 0xffff9fa7fffe7fa21f11a332fe5699b3a7aa56453fa9570cf8f0607fc1c1006e070fbf903e3eff81e0e1a117398690a1070fffd83e3fffdde0ee5ccf01b96e5c
  | 0, 4 => 0xfffa5667ffe9572ef8fffdffc1ffeefff8e0605fc181805df8f0406fc1c1007e071f9fa03e7e7fa2f8f0607fc1c1807fe7ee5ecf3fb97f7cfffffff80006a0c1
  | 0, 5 => 0x70fbf983e3effd1a0a5a99d0196a8d15f55abbafe56b9f30001a11000168891fffe5eefffe9776e070f9f803e3eff91fff0627fffc1917ff8f0607fc181805d
  | 0, 6 => 0xe0ee5ccf39b97e7cf8f0607fffc1917f070f9f80003e6e80e0ee5ccf39b97e5c000f9d80003e6e80070fffd8003feedd0700020000000000070f9f803e7e7fa2
  | 0, 7 => 0x70f9f803e3e7f800005a9980016a8d1070f9f803e3e7f80f8f0406fc1c1006e070022183e009151ffffdfefffff7feeffefffdfffbfffdd070fbf903e3eff91
  | 0, 8 => 0xfff00227c1800000e7efdfcd3fbf7fccfffffffd3fbf7fccf8aff557c1bfce9dffffffffc1bfeedd1f11a330c6468183fffffffd01a9664cf8f04067c1c1002e
  | 0, 9 => 0xfffff777ffffdfbffffffffd01a9664c070e1e803e387f00fffffff8c646a1c307500aa83e403162585a343ac068c6735850203ac04080731f11a330c0068081
  | 0, 10 => 0xe0ee5ccff9f9fe7ff8fa5467c1e9462ef8e0605fc181807dfffe5eeffff97f7ea0aa544501a9460c0705ab983e16b9d10001a11000068081a0a0000501800000
  | 0, 11 => 0x710022006400102f8f02037c1c0802318102030c0408003070e1e803e287700f8f04067c1c1002e00000002fe5699b318102032c0408033fffffffd01afe6cd
  | 0, 12 => 0xfffffffd3fa9774c0000201800008051fffffff80000a0415855a9bac056a8f3fffffff7ffffffbfe7ee5ecf3fb97f7cffffffffffff7feefffffff8c046a0c3
  | 0, 13 => 0xf8f0203fc1c08073070f9f80383e7e80e0ee5ccf39bffefde7efdfcf3fbf7ffc071f9fa03e7e7f82ffffffffffe9776e000000003e401122f8effddff9bffefd
  | 0, 14 => 0x70f9f803e287700ffffdfefffff7ffef8f0406fc1c1007e070a16003e285700000e1c8038387e00070f9f883e3e7fc0fffffffffffffffffffffff806402142
  | 0, 15 => 0x701a3103e069181e7efdfcf01bf6edc070f97003e3e5f80ffffffffffbfffdd000f9d80383e7e80a7afdfc53fbf7f8c000fbd98003eeed1a7ba566507e9470e
  | 1, 0 => 0xe0ee5ccf3ff97f7efffa5667ffe9572ef8ffe177c1ff88bffffe5eefc1b96e5cfffffff8c040a043ffffffffc1c1206e0005a9980016a8d1f8f06077c1c1803f
  | 1, 1 => 0x70fbf983e3effd100000888000020400000000000168891fffffff80006a0c1ffffdfe7ffff7fae070fbf903e3eff8100000002c0408033e0e0000739801020
  | 1, 2 => 0xfffffffffffffffffffe5eeffff97f7e070e1e803e387f00a7afdfc53fbf7f8c5850203ac040807318102030c0408003fffffffdc1e9e64ffff04267ffc1112e
  | 1, 3 => 0xfff0223fffc09173ffafffd7ffbfff9d000a140000284600070fdfc03e3f7f8cfffffff8060621c0e7ea56473fa9572cfffffffff9bffefdb8ba7475c1e9c60f
  | 1, 4 => 0x1a11000068081f80ff557c03fce9d1811a130c0468083fffffffd0181204ce7efdfcf3fbf7ffcffffdfefffff7ffef8e00007f9801020ffaff757ffbfdf9d
  | 1, 5 => 0x70a16003e285700070fdfc83e3f7fdcf8afe157c1bf889da7aa56453fa9570c5f500222fe401122f8fe7cfff9f9fe7ffffffff80029664ce0effddf39bffefd
  | 1, 6 => 0xf8afe117c1bf88910050002800400062a7ae5ec53fb97f0c0000201000008001fffffff8c6402142ffefffdfffbffffdfff02237ffc09123a0abf55501afc68d
  | 1, 7 => 0xa0a040450181000cf80ff517c03fce91e0e0404f0181007c1f100220c6400102000a54400029460c000e5cc800396e5c070183000606018007058b803e163980
  | 1, 8 => 0xfffffff800286640fffffffd01802040
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2e7f8000bbfffd7fd1806bff44000c2cc180429204000013007f802c03ffffffd1807fff44000d6cff806bd3fc000c2cc180639307c78a9baf4454bebc204
  | 0, 1 => 0xfffffff960c18007eafc787f79f1fc07fc0fe007d43f8000ebfefc477bfbfe7c2830000140c00000fecff807fd3fc000fffff807ffffc000d6cd1806bd344000
  | 0, 2 => 0xd7cd1806bf344000fecd1807fd344000d7cf9f86bf3e7f80fffffff820000000fdbff447dfffc204a9baf7fd4bebffffffffffc7ffffff84d7cd1806bf344000
  | 0, 3 => 0xffff9f87fffe7f803d33e7fbd6dfbffffffffc47ffffc2042830607940c18004d7cffffebf3fff87c2cefffe393bc387d7cffffebf3fffffc2cc180639304000
  | 0, 4 => 0xfffffc47ffffc2042832e7f940cbbfff28006001400180002830000140c00078d7ff9ffebffe7fff2830607940c1807fd7cd1806bf347c78fffffff8200b8387
  | 0, 5 => 0xd7cf9fbebf3e7ffba9b813bd4be07dfb56450bbab4143dfb0002e7f8000bbffffffd1807fff44000d7cf9f86bf3e7ffb293067f942c1bfff2830607940c18004
  | 0, 6 => 0xc2cc1806393040002830607940c1bdffd7cf9f86bf3e4200c2cc180639307c00d6cf9806bd3e4000d7cffffebf3fc204d7cd1806bf344000d7cf9f86bf3e7ffb
  | 0, 7 => 0xd7cf9f86bf3e4200000003b800003dfbd7cf9806bf3e40002830000140c00000d7cd183ebf34407bffff9f87fffe7f80ffcfff87ff3fff80d7cffffebf3fffff
  | 0, 8 => 0xfffd1807fff44000d7cf9f86bf3e7f80ffffffffffffff84fc8ff007dd3fc000ffffffffffffc2043d33e7f9c6cf8387fffffffd6bebc2042830604140c18004
  | 0, 9 => 0xfffffc47ffffc204fffffffc29204000d7cd1806bf347c00fffffff9e6cf838702400bb820003dfb818a943c0b2a427b000000380000007b3d33e7f9c6cf8204
  | 0, 10 => 0xc2cc180639307c7b2832e44140cb82042830604140c1807cfffd1807fff47c788088100409204000d7cd1bbebf347dfb0002e7f8000b8387a9b810054be04000
  | 0, 11 => 0x3b8000001832830607940c180072830607940c18007d7cd1806bf3440002830000140c000000000000294143dfb2830607940c1807ffffffffd6bebc387
  | 0, 12 => 0xffffffffffffc204000000380000007bfffffff820018007000003b800003dfbffffffc7ffffff84fffffc47fffffe7cffffffffffffff84fffffff960cb8387
  | 0, 13 => 0x2830003940c0007bd7cf9f86bf3e7e00c2cc180639307dfbd7cf9f86bf3e7ff8d7cf9fbebf3e7f83ffffffffffffc2040000000000003dfbfffffc47fffffe7c
  | 0, 14 => 0xd7cf9f86bf3e4200ffff9f87fffe7ff82830604140c1807cd7cf9c06bf3e4200c2cc180639307c00d7cf9fbebf3e7ffbffffffffffffc204fffffff820000183
  | 0, 15 => 0xd7cffffebf3fc387d7cf9f86bf3e4200d7cf9c06bf3e4200ffffffffffffff84d7cf9c06bf3e7e00ffffffc7ffffff84000287b8000a3ffba9baf7fd4bebc387
  | 1, 0 => 0xc2cc180639307dfbfffd1807fff44000fc3fe047d4ff8004fffd1807fff44000fffffff820000003fffffff960c180040002e7f8000bbfff2830604140c18004
  | 1, 1 => 0xd7cffffebf3fffff000003b800003dfb0000000000003dfbfffffff820000183ffff9f87fffe7f80d7cf9fbebf3e7f83000000000000007bc2cc180639304000
  | 1, 2 => 0xfffffc47fffffe7cfffffc47fffffe7cd7cf9c06bf3e7e00d7cf9f86bf3e7f802830607940c1807f0000003800000003fffffffd6bebc207fffd7847fff5c004
  | 1, 3 => 0xfffd183ffff4407bffffffc7ffffff84818a94040b2a4200d7cfffc6bf3fff84fffffff8a60e0380d7cf9c06bf3e4200fffffffffffffe7ca9baf47d4bebc207
  | 1, 4 => 0x3b800000183fc0fe447d43f82042832e7f940cb8387fffffff960c18004ffffffc7fffffffcffffffc7fffffffcfffd1807fff44000fffffc47ffffc204
  | 1, 5 => 0xd7cd1806bf344000d7cf9f86bf3e7ff8fc3fe047d4ff8004d7cd1806bf34400056450802b4140000c2cc183e39307c7bfffffff8200b8204c2cc1bbe39307dfb
  | 1, 6 => 0xfdbff007dfffc000000000380000007bfffd1807fff47c000000607800018007fffffff9e6c40000ffffffc7fffffffcfffd787ffff5c007a9baf7fd4bebc387
  | 1, 7 => 0x2830604140c18004fd8ff407df3fc20000000000000000783d310001c6c400000002e440000b82040000000000003c7815038780860e038056450b82b4143d80
  | 1, 8 => 0xfffffffc2b2a4200fffffffd6be04000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 194 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 194 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 194 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 194 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 8 0) :: stateWiresD n (ids >>> 8)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 8 0) :: stateWiresS n (ids >>> 8)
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
  | 5 => 328
  | 6 => 1720
  | 7 => 3459
  | 8 => 1028
  | 9 => 25
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x2e559a6d2bcffcd52b2bc61129d23db126837b5d26812958267fbc2e260635462508d1ef24e4de7b241f0e412406c90a23fc687f23f2dc57237557472209ed3521fc5f7221bc5f5821b12547219396ce20de28bc2061dd691f8b70e31f4f0a301cb0fc151c4d30c31a8d412c1a5313e51a077bf2198e2b7c195f3eff1877bc3d17e373cf17d0a80f1746460417358305171aa973155b14a1148f4d1a148cc44612f8f98a111a0ebb105dadcf0fbf49090ea766580bbf80080adf83de09cab6ac087d68c7084c746a07af5bde0404670d03c917ae0361f800033133260284111d0276fee001c46f7b01b21677012ee4270091b6ad00787f1900125cbc00075eca
  | 5, 1 => 0x666f89e065be04796397df766384571062cbd7cb6198846760e5a76260ddc11c60d6893c5f9a04a05eb09e175df4e5d75d5ea0375bb1bbb355875c6054d174b053fb346253c02fdb537eb8d6534e83745110272e503ba88b5038e57b50185a1a4f2b30514f28365d4d0bc2944cb267f14c5564224b8f9fc64aefc2c648e2dc5348920c7f488bfa5a47caccea462dc1c945156aae446147a942148c3b4207b88841be9a3941a7dac0414619b340f3a2303f9875363f84ecd03cd7d6af3be2de0f396744123869de6d3782aee7376bf7c8372460ac36c8a82436a3816c362ee6a6359838ae33637bf4320a1e6f3187f220315ee2953106c74e3081c6092ffbca22
  | 5, 2 => 0x975265b8960b265995c46c35953bdbaf950363df943c47c893e4c03f935758da9286024b91ad3ceb91a3b17291262c6290909d7b902d6b178feb37578ed3fc1e8d87e15e8d0c552b8cd88f5f8b8676918b7716438ac04aec8a73ccf689b9c6338971be1c87bd4e1b86ca087f84e511a284dd2b5c849e77b1815e0a778059de707fdc59607fbed52a7e4b9ee57c782eb67c6032c37b7be7ec7a426a457974996c77cb72c477bf9a1b77a82aa576f7e7197597d92d755a3dfc74ad7d677468ba96740bb12f7334d12e72e8da907296dabb720bbc1971e4a200715f78176fec37086e8f243e6e8dd18b6cb102dc6b68da4c6b5219ff6ac00bfd6a0bc78268ec3c33
  | 5, 3 => 0xc66e20f0c4df8a00c44464f6c3c6cb4dc30b0059c2f32807c2f060fec19ba637c0ce1a6fbb19a1e5baeba737ba6ca5f5b8af2288b88f6f96b7bad9f3b71cd57cb688fd85b675751fb6757187b61ba326b4be3dcfb4a65656b47dc930b2e1b562b28c305eb289688eb21a8fceb159119fb0d7f99faf85e0d1ad17f0b4abbcb85bab0bd723aa42ad0ca9c59280a9671498a89de1f1a8787a6fa7b83a37a798be06a78156d2a7133c44a704f981a6ec5271a6dd80dca679faa8a55ca874a4899814a3628b96a26eb6b0a21c4e60a0e01fc0a08a055ba044fab69f7b522c9f4a01bd9eae73829d9c3bf799ed54e699a736069929b0f697f01d369775385a97657ef6
  | 5, 4 => 0xfc540cb6fb8f0000fac7e4b8fa210620f9097053f8eda7a0f6874ecaf4d9aedbf47851fdf31b3f33f26c703bf199b925f0db189cef4ef09eee83ca36ed5c8454eb3cc953eaa7fc18e8fc4468e8b5a1a8e7c015c8e73fa4cbe7179415e66532dde5f4cf53e1e41302e1e2ea60e1656550e12d5b4edfa13350df4cb610df2eecb3decb4037de61ae49de3a10e5dd3f1839dc51a627db2e43dedae7155ed927d1cbd7eed4ccd7d62fb1d7ce496bd6e11fa2d4ab8b88d44f2886d43ae3d9d16b1882d0da449bd0790b38cffbe1cdcfb4d31ccf3b7f10cf3414e6cf0b4163ce8e943ccdaf5712cc9a52d4cab0b82aca5a8d30c95c12b4c93526a4c8373744c761f5d6
  | 5, 5 => 0xffafe220fed1a2effeadd66afe6a9d18fe541ddffdbcf518fd33cb1bfd273c0b
  | 6, 0 => 0x8e15a0408c8803908c0292608424e7908265c8d0817c8050808261f07f3f65b07847178077cdeda07404ff407198c07071318a406e4120e0698e59d0696a9940692e446060d28c705fcea2e05e4ec8c05b64b5605aa968c0591db44058c6ff20548f0f70547a2ee051b0ca804f2b5e804e5250204d824ca04d4289c04b9736704a32d120498a6dd04956b2d048acab80458c48e0405da4703f7c6790371981803317d64032a54db031fab5e02fc841002f3a7a402e3a85002a534e2026fbc420250394e0240226302290e2801c8e18c017ee1480167322d015ddd810156f64301465a6000f8abef00ea1264007df880006f592c00287b6e001e0c290004a18b
  | 6, 1 => 0x1238ee341234937e1212edd911ef7e1e11ec247711e8158811c2ca8e11be5ae811bc19e411ac79cd11ac164d118c9ba911346f21112a394210ff56e310e7a1df10e606ae10a6464910864cca10419c46103942dc100eddf90feca8e60fab47800fab47240f4e7fc50f0e2e430f0710bc0ef6aa630ee8ecb40eccb7400ecb76120e97d5f50e8ab2d40dced17d0da5623f0da1f02e0d875dbb0d8463c70d74ef800d21209a0d1562450d12aafa0d10e6920d0a60820d042f190cdc70160c4d88150c3554290c2dada90bf16a830bca39470b9a95ca0b69e1090b0530bd0ad9e8870accda4d0ab1918c0a9d59cc0a69d6a90a0b49610989d749095960cd092a8a31
  | 6, 2 => 0x1ca208621c997e041c6528f71c5113411c4932491b5df9921b57230c1b378e5b1af7d5631ae554351aa3f2cf1a9f0fd11a937eaf1a3ad9cc1a32f3861a04aa9e19ffa78919b9c86819955b1e1973835919723b26191d129f18deba4d18d5ee4c18d18339188d8bba185ae16017802805174a85a7173ec69f1732758216d642f416cf6f1d16cab25b16b3d2a116133b9f160be53615fa3d5315e5691a15b08dbc1577b558156f3453154ecf811511879c1511258814ed8db514e6e8d314e36c1e14dc904e14a4a2a114809dbd147427dd14301a4c14230f8813f2ead713cdbddb13837e8c1370b76c1326851c1310735412ea882d12bc3ad812b16636126f9fae
  | 6, 3 => 0x293216bf291c3967290c396928f0b55928e48f4228551f9c27b5b4eb27add7e827a71efe275a0e7f27395056272ba4ae2712bb2a26d6138426be4a4f2653701b263f8ca3262d6bf8260ac48525c84bcc25a70d39259ae1112599e4e4258872d6255d47c1252b2e7d2521645e24b46c9b2426b6882417a42e23a9194323a8da942374b2842373bfe12369b8e622eab41e22cacfd322694c4522508f1621fa18be21f40ce021f1376b21b2ab7a215d35de2122c85e2118b4d320929a7920641b302050e3be1ff3335f1faec9421faa53541f62d09b1f56c3cd1ee906621ed30f541e8e5ed01e8c28661df6320a1ddd0f901db22ced1d4cc50c1d428ebd1d108069
  | 6, 4 => 0x3303810832e8da6932d3020c32aeb23c329f7ea4329039f63267de993262100c31bfdf9c31ad60fd3190fe98311a51a430f3082530c2e3c5305fe3e2305339d63040cf6a3030aecd2fed5c022fb9397f2f7fc0e32f6cf5bd2f5f2d232f2c82c92eeaca2b2ee623c42ece81212ea3382d2e1c27102e01b2272df3cc712def50a42d510c562cf6e1a12cdff8702cd5bee22cd0f1062c842b3a2c6c660a2c4c6b372c23645a2b8c46082b86667e2b74fef12b60ee832b5925ee2b2cf5852aed239d2aa9d8192a984fdd2a924e862a82788c2a3265fc2a0c930729e6f0ac29e2ff4229db7e5629d2549029d149bf29b56a2129ae9b762997f5bc29644f4829606817
  | 6, 5 => 0x3d0743823cd6190a3c8d0a183c8cf5fa3c8a86fe3c8208193c7454ca3c394efb3c2725a83be2ac813bcb6f1f3b737a9e3b5742623b0122d53ae2d13f3acce0573a8e0d6d3a8a63ff3a660fdc3a606af23a1f91de3a12a5df3a1239b339c5dc0939c5bb5a3953639139089bc638fa6fa738d5b4f038b0c664388e2a4438359fe2381fe68638173dc337e5eb0237cee68437aceef03758fbf336cb516a36a977e4367e494a366b37603637201b361bff3935ba5fee35b2ca9f35abe40d358c05e9357bce53352403bf34ec94d534e70c1f34d11a5634b61ad334b3e96a344889b73416f3363414302633f3a4c533dafd6a33d88edc3322ce80331c16cf33067afc
  | 6, 6 => 0x455e0328453e554d453d77c744dba8fb44b1d3e74459c9ea44504dfe4439001f44296228441e71a943cef3b343c454ee439947d04388550343754f4b4333cea943189950430ef89d42cbe24d42ad9c65428b92a6424195f5423ae24b4205de2541f4427a41d0308241c305b141ae6995417ecd76416f45d8413051204112808540fb828340f8129840d8dedc408b2c3e4064933740126f09400dc8cf4003b8283fddbbd63f9875363f9227633f8ebffa3f7832113f36f89b3f3613ed3ef73fa33ee583af3ed8b4853ed60da53e92e8ef3e91306c3e6ebbf43e6cb60e3e677d253e50a07a3e44edc43dfd46173df3aa1b3dd396ea3d9ec4b73d7b1e3a3d7ac91e
  | 6, 7 => 0x4e6aeb9e4e31d03c4e2b2b394de269824de1bf624ddae8964dd3f7ef4dc510204dbe27cc4db870874cb19c2c4c72aa314c5489dc4c2f60cd4bd0eb074bbaf05f4b70540d4b6882954b5c0cb54b38ba964b01817c4aeccbd24ad9b8844ac0ce974aa8ccaa4a98b27f4a789b1f4a6770994a1405f949d343ad49b2e01949994f244973cff9492a98bd491c78564910c48d48cffa60489953d84879d90d481af571481938234815f39d4812562e47dbdc2c47cdeb86478e2b2147741cc447732a2147576cb44756bd5b474e10504729811e4728c6164727ecd74707d72d4668b685464ff956464df62d4633d73b462dc1c94629c5f345eef59445c66935457980c5
  | 6, 8 => 0x57101bd956f16e6156ea164756d78ad456a4b3c256722566564852af5602dcce55f8580355d4c65f55d02e4655c977bc55c1ac6055bfecab559d0f65559652f1558d926e5587201655781842557643a855239fa45516105154c1582d54a7180b54696f955415b54f535f9149535e976352eebdf452691c36520f5e71520b450851f336b151eebae451affe5351a7d299518d49c8515010df5105630b50f5c29750ea83a950df62b050d05b4650c7476b50c3d9a85078cfa6504bd5775043da79503e14e05022ce9a4fdecd1d4fbb861d4f9a737c4f8bb0484f85d0be4f85cab54f72cf644f725c844f5697284f2244814edcb80e4ed5b6274e9b56a84e9257c4
  | 6, 9 => 0x5ee0b1b85ed901e05ed6be5b5eb1dade5eaadb095ea128205e751aee5e41f3575e38490a5dbdf85c5da62f275d900afd5d4cd9e25d2e59cf5d2613095d0aa0ec5d0806065d039d425cb7be005cb030a45caa9c9f5c57ab605c1939e35c0f77955c0972355bc3e91a5bb55b165babe27c5b8375505ad61d1f5a4f42775a35522a5a1e62f45a0cd1af5a0aaa165a015b7859effd2659b8942459b234df59af2fc2599a2d205987c7a3597b3893593588a7591d406c590ada4358ee083d58eba0d658df611458d60a9b58b353aa57ea170657e6fbda57cf3c8a57a5cc03577be8c7576cb5d9575237d0574b9734574a7bf15749e29d5738c896572238c05712abc3
  | 6, 10 => 0x6963d63f6930cedc68b68bbb689c050168675671683b8580681ddbe9676b91d167639f95675b2aff67338066671916b667157be266ad06a56671b9ba6661d57b664711fb66427f5766147f4d661467a16601916365f5ecd865d2696b65ad58e7657e37b665616cc865411c1d652fbb6065040be864eb336364e09c2d64d1654f64b360cb649d345c649108cc64712aa86461098d6460810d645af87463b561706397df7663776ad96332ba5562c8e0d762a28c70623f9dd461f8dd5d61f01afe61e7c872617a335e6166670261486c146106adc260de31e060d5834a60976a0e6096804e60787bca606dc52260660d8f5ff54d285f3f91b05f3c4d2a5f16df6a
  | 6, 11 => 0x71a8d4f071a238b07189ce21714b2f0f7134537070e79fd670e595f870de731870c44dfb70ae213070adc0e170992e667072a74970721471705c84107020915d700d937e700b35ad70019e786ff548506f5260ee6f3abeb66f2dc9df6f10c1346e9b95976e7c58016e785cd46e721f376e6920526e660f2b6e4f17a16e1370396dec821f6ddad9536dd9a90c6dd672446d9510de6d6917e56d4d08c76d3293086cfd15946cd7b2c16cb5921b6c84eaf66c6359356c36e7cc6c1345916bf9ec0e6bf942786ba10c006b98aad76b4937636b2757176a850ea26a6abaa56a4935166a3f3c0969ee5fd469e5a73c69cc204269bbd06a69a24dc169904ec969766448
  | 6, 12 => 0x7c2cfebf7bfd57787bfaa3357bee887e7bd5ad517bc38de97ba83d377ba536437b91d9b57b822b077b6806867b41106d7b40c9a17b3832d67b20e4f77b1216037a997eb17a5913e27a4411a97a2b6c9d79b283787994ee8c797782827975cf4f7930aab2792266e079200ff078fc36c878f82ac478deae8a78c7d28f78b969db784e65d0783f1841782cad85782415f177e0608877d7f989777d3b3b777bf3f9776e750a7721d81e76eb9d0076dc8cbd76b516e576a7f6c1764d3db57618091275e880d375569534751bacca74e52aef74a3c98974983fd67477d0907464174c74297a2b7397d8a37396142572d9f69a727041d372548ab071dd707d71d3622f
  | 6, 13 => 0x877fc2998760d37c874dc8238747c2c386de92f1864a015b85f7990b85ef853e859fd04b858a6808851f2d3a84fccbd184bb6a6b84a020b38496d44e8485fe988449924d84204561841fd86184105cb983afbf9a839ab12e833bb76a8337c39083254c68830677ff8305193682efd65982a092608289be2d828059f082763cb58274852e826b919e823172d88215e02b81bde50f818f753d814f55718137d4c7812dc40f80e5ff9c80971ea58029e7c97fd297607faeb6ae7fab4cbc7f1d5e307f1457067ecb9aad7e5fda727e2781c97e0521cf7ddb61167da8e9147d896dec7d836c957d5fef987d0a44837cfdb1167cd3b2747cc954447cc6cccf7c473df5
  | 6, 14 => 0x91824e7b913cc9a991225a239100e75b90f3eca99084553690736784904fc7a58ff1b1598fc745ec8f7e14098f74bf5d8f4fe6b68ef3b1fe8ed3fb8e8ec5c3078eaafc8a8e8e7b448e46a6508e448a5c8e3ea6498d1551f88d03c3ee8ceac1a68cd844d18cd493898c66c0b18c0b847c8b9ab91c8b9384e28b756ea88b7095cb8b5ca17d8b37f3058afdfdf38ad8552e8ac04dc58aa5a94c8a79c1498a7619e08a666df48a467c3b8a34f76c8a2f77058a00fba389de9c3f89d5a527897ed0dd8960d7088937f31f88fcfe5588fc49b188ea9da388e8713588e4aceb889d021c888e700e887d23f888797bbd885feb4d88497d2987fee78b87d82a2e8793f79e
  | 6, 15 => 0x9afb9c289af832859aa761019a8808849a70d4d29a653ad39a6448309a5e34079a43e6d29a4202fe9a1a9f2d99f6edd199b5bdfa998a7148998362759959d4949948ba8d9943680799411765991b170a98cebf9c985913db981da5f497f73a7797a0902d97957e6597416c0d9726024896f06c0b96de492e96b70a0296b167df9664b3399630984b962cde2295d39f4395ce1225959fff26959d3c16957cb0b5955cffc695323cca950b87a39504f98894e3a66894ad8b70948c8cf89488aaef935f69249355b1469306bb3392fc82f192ca9add92a2befb927d0435926b5a289253cc70924e06d792463d1d922816aa91e85db291d7f7ea9184861a918406fe
  | 6, 16 => 0xa42301a3a3fd2e82a3e4fa6ca3d0e09fa3d080bfa3c17955a3ab3414a39928dda37ce8b4a36afe13a3593c72a349756ca33cf386a3333e67a314224fa313eca9a311d179a27fb12ea27cce57a276eecda1b1ba2ca19a14e6a166c7c6a122ee4ba1154832a10eb0d3a0d38791a0cc06a5a0b764cea0614d47a059fd58a046a8359fd9ac6a9fcdf9b49f9759039f66334c9f5ccbd99f45a7eb9ef4ec909e98e8f19e7eac049e587e229e2ad6dd9e29d8a59e19642c9e179df29dfd60ba9cfba1089ce633969cdd57e49c92f63d9c8a6d339c6aba419c5e743a9c1bb6cc9c152aac9be825fb9bd763c99b9b45a39b81ea879b7ca57b9b7b5e399b4865e59b27dcd0
  | 6, 17 => 0xaca352eeac99c6eeac8ce203ac7b3b89ac70719dac6c56a2ac59270dabfe51cbabdcbee5aba471b9ab7f2cd9ab6eb99dab603dbcab40c0d3ab10e7eeaa8d3b09aa84c811aa4ba25eaa496b9baa368889aa1356cfaa09eb3ba9a2a3a0a985e276a97c057ba93970bea92ce3d2a920c8f2a9167547a8fc3611a8f9609ca8d8f110a8cc5a0fa8c87fb1a8c67f96a8bad4aba883f5eea852714ea82b8fa2a820de04a81fafa1a8120302a80fc6f9a7f1931da7ef9f95a7ae5a6da776b124a768b603a6d02a43a6ce72b2a64fb572a5dc14f4a5c1ad00a582eb26a5373f07a4e454c0a4e0dc78a4dfd8f3a4a0ea3ea49df977a454ee3da450fcbda44c728da42ccfea
  | 6, 18 => 0xb6969b86b688fd85b6608407b6562fd1b63e4ecbb6396c22b5fe7579b5d89775b5d7622ab5a7ca9ab549165ab546632db51ceccdb4ce3857b4c345eeb46b516db469c111b44f31e5b3f7cbd1b3dc33b4b3c6a159b35841c1b2d43ff2b2c52d47b2be1327b2a76d6db269dee7b243786db2118895b1e8c0dcb1d10019b18aa1bdb114bc38b0efb35eb0bf2bc9b0aecf4fb0aabd60b0aa975cb098db70b0791249b057a5b7b0512c3ab0246298aff92415afed5dd7afe58b35afa14eb3af893d8eaf7a35b8af62e7ccaed6390faeaf482fae76141eae65d834ae4283f3ae1de573adcd8467ad7e3b1dad406086ad375d5fad1c8750acf95e3bacf671ccacf2eb48
  | 6, 19 => 0xc060a091c05fca4bc037ca44c0209ce5bfb8ef95bf984df5bf9820ffbf4f9341bf47d025bf098e89befb0668bef6f779bee3a46bbeb73b7dbe435112be187526be035e7abdd5c701bdb5283abd704f3fbd4824cdbd2a85c4bd15572dbd031c76bcdf7de3bcc6ca82bcc2d6a8bcaa0efdbc936bd0bc7a0e7cbc6d261abc51b67abc1d1034bbf998a7bbd94387bb3258d7bb0ef9f8bb085185baec1949baddb36ebab0d21fba51fdd2ba30028bb99e24b4b97e6701b95c9134b95c6a06b95a9241b931ca15b8a6366eb889fe32b8742d32b86f55c5b84947d8b847e413b820d96fb7fb3156b7cde474b748f89bb72f2769b72b9ec1b7122782b6f8772ab6df53a5
  | 6, 20 => 0xc9fb4418c9d019fec9a44f84c98cc068c9867295c96417adc93bb148c935ebafc8ba6245c8b66442c87ffd37c833babcc823c28ec7adf1c2c71a983ac7138c8fc70cbdc8c6d99631c6795b8ac6598444c625474dc5ec0c19c59c39abc5917fcac527379cc4ecdd46c4d62125c4c4803ec4acc54ec4862eacc482f24fc4682510c466ba13c4596798c448c592c42f1af1c411d521c3f248f0c3bf0913c37c7dfbc3633280c338ff00c32f098fc328268ac2e39759c2d5330bc2ae9337c2a383f1c27e1644c276f442c25f196dc21bff2dc2129d8ec209e758c1d50988c1451793c143a6ccc12f5e37c11a62e4c1048e48c0de4fb4c0db8ca4c0bc66a1c092607d
  | 6, 21 => 0xd5014904d4c650fdd4b2b0f2d480934cd47c9e6dd41ee21ed403029ad3f147bed3ea1cadd3e4f575d3c9acb4d362520cd29c6acbd26435e6d24f82ecd20562d5d1bafe9bd184b154d138a639d137ceffd128afd4d0ded2a9d0db6cded0d35d82d0a66f49d09da2d2d024a187cffb6292cfd2ebc7cf5d6ddecf393da4cf297331cf244953cf1e1ccecf1a474bcf07bd43cee9870bcec80515cebec352ceb59ab2ce978d00ce965452ce87c5face82f7c4ce4cef78ce389e88ce31aa4fce2950e5ce1b7673ce033412cdb11bc8cd9eeedaccd87711cc68a091cc65a5becc1e704ecbf55e94cb885292cb69a1a7cb01019bcae06342cacc7e1fcaac3c77ca596f20
  | 6, 22 => 0xdd379a4add27116adccb3a10dcc9d591dc7e6cd9dc51f517dc496d0adc39a2fcdc2eb087dc15b40bdc0bc5cddc02a2d4dbead9cbdbdbbbb2dbcd1d99db51095cdb3ee56bdb2b0901dae464b1dac78e1cdab74a4adab26848daadeaafda941d77da898c0dda67ba7ada5fee47da14dabcda072c6ed9f9fb5ad9ebfdafd9dc78f9d9cc9570d9b70fd3d999d43cd94865c9d8e0a34dd8d75f02d8cbb2cad7e52dd8d7e3913ad7aff11dd790a2d2d787f25dd6e13681d6deb984d6bd7d67d6a6d7add69c7eefd65ec059d6514aadd6496a5ad62cd579d628e19fd5fab44cd5f63745d5c8ab90d5a2736ed591b06fd565a33dd55ba823d55324bed52f4678d50c74e8
  | 6, 23 => 0xe59fba26e59a4bdce5692e69e5539146e54a1c88e54481d3e52ec877e521c370e4dd538be4bbd0e1e4ae5858e480f87be453c9c4e412ca1de3d49a62e3d17399e3b859d5e39955eee376b9bde3757345e3410be5e31a21c7e2e7e945e2dae1cae2b16f43e2ae4dbde2874929e272e821e26d77f7e245e7c3e228a5abe217e931e20f8debe1fd7feee1e5824ce1ddebabe1d2aa66e1909c65e18978a6e1727f4be1576ba8e12fc458e10286b6e0fab65ae0ddee2be0c61494e0c1bf10e08b6078e079e3c7e0595a4ee02fe543e00d52b1df57dec0df3a5626dee43e10dee2e951ded7307fdea5caa2de79ce7cde4cd016ddf23f78ddab379add8b2cccdd4e82da
  | 6, 24 => 0xee6c7c48ee138399edf013deede95094edacac0ded987f10ed2150faece0d81fec8faf72ec7d85e2ec58b372ec46f81dec23a41dec0c3519eb9e1ad9eb9cda82eb99dd50eb813c55eb4f1585eb0c2808eaf74023eae8a009eadd248aeaba5282eaa654ddea869c74ea74b8f7ea30cffbea2c2a3fea213204ea175907ea130488e9f1c781e9ee638ce9bc24cae9a5f7ffe990ea0ae987f37be9758540e950fc8ce91d038ee904c4d9e8825c8fe8662453e85c76ace80a276ee803160be7f1b330e7e79541e7be87c8e7bcb78ee79ea97fe76c9fa4e72e73cfe7144774e6d49d4be6cd700de6a351b1e68c76d2e664e034e636d8e9e6095198e5ce97d0e5b4834d
  | 6, 25 => 0xf7c3717cf7b5ea12f6e58808f6cd7526f6aea8bff69a594bf67e384df6021a1df5dedc51f5a4a97bf572d0e6f5520250f53695f5f5281a14f524d58ef49d0d12f4998b8ef46b5a0ff3db3bfcf3b04063f3af31c9f3aa6df7f3a61b76f39a93b4f38e1134f35cd81ef338a7e4f337c644f2e7a545f2cb481bf27dfb49f24c59b8f2456beaf240686ef220a9f6f21a3daff1c1cdcbf1bfa95ef1b2c03bf18a0700f1499c31f11bf4ecf10e2764f0e85920f0bf3a26f0ae2e5df084304ef0664bd9f064abbbf01dda8ef019aeedefecbf17efa42e32ef7727a5ef714d2cef5f6455ef4a5889eec881d8eebd4b86eebcd098eebace89eeb5a789eeace534ee6dc38a
  | 6, 26 => 0xffa2471dff9acc0dff6a265dff3b6f66fef2b251feef6fdafeb6b48afe704ae8fe515bcbfe1444fcfdf9659afdf4a2a0fdf3c631fdb3413afdaefc54fd424bcdfd41691cfd3a89aafc813e75fbf55e50fbf027dffbed5420fbe49818fbb3c4f7fbabf2bafba5559bfb9dfe45fb7ff9c1fb6e1384fb62f215fb2ddc00fb2190affb2009f3fb13cca3fb10cdb0fb00e508facc73f7faa919c0fa806645fa5939cffa14a002fa0b234df9e245e3f9e21fcbf9c14852f9b644cff958ea92f9111629f8eda7a0f8e68dd0f8e3f264f8e12f54f8da1f3af8c57653f8285d16f7edbf29
  | 7, 0 => 0x5a7c76305a60b080583d111057b19b90564e0a305640497053be41f053880890532d237052f18ed0505d3fe04ea58ec04e70ca904e3ea0204ddb57304b1bc0e04aa23970468f2350463370a043b15610438fa7d040dd74d03fd6d8e03c1e6e303a7a7ad039a82b7037c7fb6037a645a03693863036321e0035dd96e02e42d5302d338cd02c4fbd302c256eb02ae59ff026aed280230117c022445db0214279f01eb76ea01bda42401bc27bb01b60d15019d10e70178a597016dcd98016c2921016b2607015f40100146f394014657c0012ea7810129179e0118105d00d64fc3007eb388007d530d007d1f41002f67f000252651001528ba0014ac100004a18b
  | 7, 1 => 0xa200d4a0a0eeb570a08b6a309fc7bbd09ebf6d80993718c098a34cd098807b8097f4255097b206e0979a5d30976de250964c4c909646595096007a6094b9571094b711c09375b9d093090060904fa14090422d808fbb0f208f0655608e5089808bd92c008a584ed08a39466089d8c4e0895d5190892763f086df8bb08667a420864153d084e74ff0828fed7082470f70812e9d20808261f08028ac808026f1307c6446507c3669907bcbd6707a1618d078c5152074a9e1907292a59070b6e2706f5814206afa0d90694c235067b1f670674bcee0620bd3c0612365d0610f64e05f6b71805eac08505dba0bf05cff7de05c7dc9b05c6c8a205b78e4a05b2eac5
  | 7, 2 => 0x1056c74b104d8af910020f270ffe34a30feca8e60fdbca3f0fbdc5bb0fb89c5c0fae00fa0f52683d0f511aab0f50499c0f4449ac0eeac9300edabba70ed4fd100ecd4aac0ebcc9260eacf7b40e8522c40e7ab3440e68f5ce0e5684bd0e4dacfa0e4ce4f90e499dbe0e3ae2880dd2cc140d92815a0d3bb2c20d2ccb870d20e65f0d1a20270d03424d0ce8d0e80cd020e50cc6ddd90cb7cb8a0cb53b8c0cb2e1170c95bc360c9328990c8b4e210c7772010c3025590c0104af0bdb042e0bc929da0b84a54b0b7298ff0b49b0210b4723af0b0530bd0af1588d0ad79ab60acc9fe20ac3db090a75aa570a6f4d0e0a668a080a3f344e0a3a77c00a2d480b0a28d6d9
  | 7, 3 => 0x15653d68155fb92d151f94c71515e2611511f02a150114e614d5572214c1c479146dd678145be6f1145b541c144955d91425a526141f8fdd1419704e13e34d8013a474e1139e8f9613991b621382f6bb135b0b8e1357233a133bd6551332ca0112ed65f812e220cf12dd98a112dcfa0d12d7b18312a15cce12935df61288b04612819f61127f9ba21272468512600cad125842a712566747122eb87a1227f09d122391de11f45ddd11c9fc59119bc962119a20571194d57e1182c6e911754435117527941157991f11319c931130784d112ec5f510fafe6d10f31c5810ee709e10e7a1df10d90dc3109959ad108dfb001088f6f010886d161067de2d1062d6d5
  | 7, 4 => 0x1a69fe841a3c6d051a28899f1a0fd8341a0397ba19f749e419f1274919ec9c7819e4b47719d881f519cd5f5419b9c86819b45c241999832f1995aa991990580c19872eb81986bcf1196c97d4196926bf195ca64419324a8918f84f9018eea0fc18da7e6718bc18ae18b2b605189eabce18917f94188d8bba182c609a17fa190117f65a8a17ec8ed517e2fc4e17ca4d5817c4103717c0481417bc20f017a41e7e1769b970176707ad175a93f81747ce40172893b71714a0de170706f51700e99016f7617a16f1fadc16e53d6716ae4cb716a7a1ad16a2410f16a0d74d16838c39167ebc1d166b912e163d5ab7161b607615d9e63015bf0bfb15b2eedb15aaf6f5
  | 7, 5 => 0x1ebc9cbe1eb906901eb69f321ea9cc221e6345d71e415a871e4065cd1e3063461e25b6101e1146c01de527be1dd9276e1db5b3771da4e0dd1d7722761d45fa171d2b40a61d1ff9bc1d1a40901d134ea11d0c61251d0839f91d05f3ec1cd5ba521cbc51791ca347471c9476741c8c110f1c87ecbf1c6ef0421c6686f61c3444581c05c4e21bff47e41bfd31021bf579eb1beeb5211bec1d871be441041bde7d8b1bc135ad1bb8628c1bb5a1481ba9074c1b88399b1b8240731b6b542a1b67bfdb1b5aa7ce1b52f8441b464ebf1b454d681b23c71b1b171bf21b0c122d1ae27ec01adbedb41adb9ef91acfc10e1ac426e21ab687241a939d131a8dde0a1a6dd143
  | 7, 6 => 0x2461748c245dbecd2457de7a243f3275242a74e02414ac9723e95a4623e9137a23d3141423d2805323a8da9423946e73238a2adf237b121b236a0aa52346b737233bab09232c0fb722f961c622ef836722edaba222ed363622d28a4e229dfb6c227061a4226e339a226d7d3c225d60d42242c7d022272e9b222383cc2222d26421e75e4d21da3c2021d3984321b82f6421a0749d218b094a218a64562181ace62176133c2171d80121701c68216f8e38215e08fa2133656e211bb9722112506520f0bca520dc7ec920d4f75e20b14afe20a83bda207d81722056771b2043f5dc2016bee31ff874121fe198081fce16b31f9c44651f984ee21f4c24721f46511d
  | 7, 7 => 0x293216bf29286183291ac24329199ff829095e4728f8e7e628e6c93828e13c0c28d427a828c6e80f28c3a7c328bd484b28b9a246289b69732898a3ce289694e7288b90f02889e91d287ae1392870985b286eb3dd283c9c4b27f1371a27d6774d27cb969d27c003a927bf8f032773e486273446c7272ba4ae2726dd472718f8a726f3c2d426ea434826dc3ca926c65b7f26ad6ba8269d048526941af3266a5768262499502613f6fd260f77ff260e7d4425fd3b8e25fb5ca025da1d6025c7bf3b25c5d19325b758692579079a257063f8255eaa502539909d253677042520705924d6cd2e24d5ba0324cde72424be02e524abe43724ab94aa24a5a151246a0b8a
  | 7, 8 => 0x2dc87c632dc672312da979d22da71c4d2d903f452d7eac952d675eb62d5352e92d505d862d3658d52d0d30ff2d0865442cfe434e2cf45da32ceb468f2cdf28f32cd48a3e2cbad45f2ca651be2ca409f32c80b1582c749e832c60eef42c42fb072c35d6762c25c0b62c1be5ab2bed68c52bc334592bbc490e2bb32bcc2bb1623b2b93415e2b862f342b5e9dd12b5b02fd2b4d82e32b48e44f2b32ee6b2b32a9b92b3208062b08150f2af131462ae3339f2ae321d82adf7d9b2ada82fe2abf74ef2aa41e8f2a861a0b2a6bb0532a556fe22a4fab1e2a4fa76f2a3a66b22a2940d82a20277c2a1fbbbc2a03539a29f1b85829ebfa5729c95011299661de295f0df3
  | 7, 9 => 0x32ae93283274ee69326ca84c32681bf4326494f832516932324ad9dc3220606e320f02f831e1e8f431af429a318eb2df318ad8e131890730316e769f313a811e312ec516312d2bf33107d3ae30fab30230fa2b0830f28d1230ec4ec230e763cc30dd2abe30d26da530d12663308ead5a308719c23086291c3082ffd1304dfaaf304cf6a4303ac828302f8f992ffd292b2ff00c9c2fe2e0532fd90f922fca91772fb4080e2fa75c792fa0d4092f8dba172f840f8b2f775b232f63e8272f2b863b2f2664432f22a2ff2f11aa292ef8c3142eb3210d2ea15e5e2ea07b222e80ed852e73ac012e70df342e481a242e2cb24b2e1f778a2de6fe182ddbe4da2dd5e411
  | 7, 10 => 0x360686e435f5e97c35e7bfcb35dcad2b35d968a535c4726635ac22d8359c705f359ae37e35907712358ad93f358231293578c84e3574f68835747c403572de9c355289e23545db6c35140e90350e8fef3508451a35017f8434ea9d8534e70c1f34d1c21a34d143a234c3851934b61f7934aeaf2434aa393b3490cfe2346473883458ce583457b94234541a51344f1141344725933434cfff34116b3533fc13df33ef841b33eeb11b33e9f55d33ba360733b8069c33b2c29e33ae464c339944133395cf30338a1e1933809f07337d6d6333725b2e333e8cec332b6cf0331102a833036e7132f5b1f632e8b81232e0ac8132dfb21b32b42ae132b100d232b01489
  | 7, 11 => 0x3bd23dc43bc37a773bbb8b303b7bc3343b6671ed3b4b9e023b43414d3b27fdf73b22fa393af3c39b3aa0418d3a936fb93a8d07313a7a01a03a70e42a3a6372fa3a2a98543a1fbb533a046aa139df295439d5a7ea39a4c26739a03bd239785a103977cb6c3968dd1939626ac13946c71739424cbb3928b26a3922fce7391bb15d3917e595390a721138f267cf38db6def38c17d2738c12eb938bdfb4538b3f8173897bfdb3887ec9c38879a0738610513385f36ed382293d138127b37380d240237fbd57d37f61c1837f131a537ccf07c37975ddb376a4f693722316637159745370638d336936f68368109a136804b8736727dff366071743655c5133622fc1e
  | 7, 12 => 0x408b7b4f40811af040429616403aa2ec4032f258400008423fffd0063fea76db3fe0c39e3fdde7cb3fdb3b543fcfecc43fbcee743f9f33c53f872d273f6b47a13f66d0453f5b35893f4469d73f313b653f23db193ef2c9303ee60e733ed8ed253ed723943eb167ca3e9e9afd3e964f9a3e845f2a3e6d3b833e51fe3b3e4848ff3e4585ef3e26d9273e134cfe3e109cd53e0301fa3e0296363defb6c43deb65933da80a963da22b0c3d98ed6f3d93decf3d7577cb3d658f233d35d18c3d32bac53d084ce73ce624ee3cd54ec73cd4cbae3cc98e253cc8afe23cc6eb813cc208833c8cf5fa3c83af333c5fea2a3c4e2a8a3c32dd7e3c25f26d3c16fdc53bd43d0c
  | 7, 13 => 0x44e3171544b0b53e448b58424488eff6446609b64451e62343f4dd9943d0d33c43cbdc4843c5ff0c43c35a3743bcd98743bba05e43b5b26643a70ae5436f3207436ab128435ff13d434f22964345c1104338ecab432b505b4328f2a3431a8d5c43174d54430c645b42fc4e1d42d7bbc842d4034742c2e90642bfc82842b870d042b3fddd42af24ac42a5c7fd42a47bcc429bb670428d25894266f78e4262b0174258c7cf424de89642496c59421393b5420dbfab41b7690441a44b1d4197cdb1417af1b141770975415419f5414f9a654128248d4109a47a41055e2c41015db440ee780340e4609540e06b1a40d4f50340ccdda640b605e640aca414408d200f
  | 7, 14 => 0x49313e4e4909972048c7cd2948b7e8114894d02c488f5106488edf8448787f07486c5377486b9cc54860daab485e935b485d290d4852601f48335e00481af57148185d25480e7d2547c2ddf347beaac447a969a647a37985479899714793c308478160ad4772a5be477294e6475e4f684752b584474faf6847462177473de1b2470e4f0a470b4f5746f92f8646f3f1d646e9f3ff46da15bd46c1ae0546ba482546aab0fb46a5aa934695e5d2466a846246644e45466217a946591730464f4da14646e00c462698db462101e545fbd4b445f4d7b245d9ec3a45bd00e645b799a4459ded53459a7aba4591ff1b453f5dcf453591d2451f4596450d57a545063bcd
  | 7, 15 => 0x4d32e5ea4d2885244d08351d4ce69ba94cd3f7294cd391e84cba213e4cb2d9fd4ca53e9f4ca4a68f4ca3de694ca0b7c64c9ad3b34c89535d4c6118ec4c4a69b74c4172b64c324ec64c1347ec4c0633844bf1bf454bef9b8c4bd0eb074bb6a0f34bafb81c4ba363834b9c124d4b9779ef4b8f344c4b85183a4b816d644b5da2624b46dc7c4b4480574b36c4a04b3675aa4b3414874b2f321b4b2d2a544b1f7aec4aee95694ae5e7da4ad3d9e04a7fa04d4a7deab24a6b23fb4a4d04654a3d20264a1b18154a0783ad4a04bd4649dcdc0e49d75a5f49d03e8749b6faac49a4fa0f499b5245497e8ab7497d21a249632d98495fe91e495faea7495a2b5d49348298
  | 7, 16 => 0x51e1ba9751db4f1a51d54e5151c75d8e51c45c5651bb968e51b4f3b75172d85e516ea89f51451f35511a1aa450fc017750fabb2750f4e59f50eb246750d681b750c6eb7b50a3743350816807507d8f715073a83150448b1c503e3f2250337b985013ea8550069a49500480924ff72b754ff445c94fe034684fddcc1c4fd48d234f9b32ec4f6fc6d44f2d2da44f25ad804f1c75a54f1147d84f0a25424f0945814efa29254ef1dd984ee29ddf4ee201a54ed160d14ebdb7684eb232304eac70544eabf50f4e94fe3a4e828a574e7a19874e60594d4e4605504e3bf0d24e1a86b44e142ea64defb77c4deb64974da171e74d962f9e4d86f4174d7c1ea04d3f20ea
  | 7, 17 => 0x55352bdc55293f5f552679ba550f9dbf550d954955073dee54f0103654d7e45d54b21510549d984f548e179a548cc5b5548a6016547f701d547db453547d82545478803b54768c985469c3a65450ce92544cbfa354254a83541b1969541a35ad53fbbe5e53e6805853d9ee5053d6fdcd53d40c6f53b931c75399193c5396465d5371ab6f5370cdef536fd197532e71fa5322836b530dd695530af064530646c952f219fd52dfc42352ddea3952c780f052b8d9aa529decf7529b370452857735527be4be527727995271f78f5270f6e45266b9425260a9645253a77f52446afd523c138c52368d01522e33975229d1e152277d2d52212dd7521c231652162d28
  | 7, 18 => 0x5985e044597460c8597165865965dafd594ea2b9594545ac5943b1655931dfdf58fc5c9c58ef4d3d58e7d52758db78f258cb33af58c2ef5958a76e4c58a40ae158a0143c5874c9ef5847a61458304ff058039e4a57d3de6e57cefdf257bd1bb157b5072c57aab698579b647d5771098b57418df9572aac1e5718f8f75710d06857106ce8570cca155702d8b156f54e6356f51c3656e18b3456d1b67056ac94615698c5bc5697767c56951586567d3480567d17e4567c05d556713ef9566d9dc5566b82695669189856498a45560e63b155fd7d2155eaa36555e8aa5f55e828a755d54b6255aeacda55ac70c55588717055825803557cecda557334945539a68b
  | 7, 19 => 0x60834f8b605c2bfe60255cad6022e05c601bb43c6013f4555ff7d54a5fd16aad5f9ed8945f8feac15f86da455f8387e25f66e6445f48864b5f2bf4dd5f149bc95f043c6c5efbcf2c5ee698a45e44364f5e06b7485dfd04b75dd47c0b5dcb1cfa5dc5933f5dc0c5455dbdbdf15db8f9435d9a56e85d95a99a5d7039375d4631575d3995e85d0c7e285d03b9ec5cff8ca15cb8464b5ca38f0a5c8704475c85aa775c7c04cf5c6954b95c46243c5c2f34475c1389b15b86f3285b7c89cb5b6d297d5b10def85aef23a75ab8a9c85a910ab55a757c235a63a30b5a5fdbb45a24f22f5a0cd1af5a0c64f75a07365859da571959d8d2e559d2e09259af2fc2599470e7
  | 7, 20 => 0x653bb5a9652b96bf651a057865190eac65156ff3650c780065090eba64a411526485f38d647d6f336438425e643765ef64283d6e63de931563b72ebb63b09b5e63ab3a9463946322638a77bc63877279638697676376351f6373978063668026634d4b7d633cbe4b6322425c62ef52b262bc2e5c62adb27b62a89ff7629e053d6293f6f562796e4d6245d4796242cc3c623567bb623465e0622d0e096226b0da62264367620866096202dc1a6202cc7461f7222a61d9161e61c7627361b0ce8d61a7f2f1618f83aa618040f4616dfee3615a13dd61597ca76147a2cc613b3a4360fd5a8260fb4c5660e58f2e60a49eef60a3fb5560a2177a609ba710608f820d
  | 7, 21 => 0x692e705169273a416916a892690c7e8568ff83c268e6746468dd154568d267d368cb043f68bee2ec68b81a3668ae8ce668a40cea68939ee06889474f688509b6687b6b5e68565b77684f1d1b683607a26807007067fda5b667fcab5667f84fa267eba76467eab27b67e20fe067d6a2c867d44f0c67cc5ab667cb4688679e3ab867729a9d676e9c47675e66dd6722ad006709bfad67059b8f670425a966e0235866cab0a766c18c79669592f0667cc29c6678e4496658320f665731e3664bccff664ba436664841496623e8106611dad8660a87d765ee170e65e93dc065a6a686659a57926579ce55655c4e5a655534b0655258d66551e0456551bb75654f933a
  | 7, 22 => 0x6cf10f6b6cee2f236cdf4af96ccf66e66cb4bf456cb455396ca787ef6ca57a336c9140786c784cc76c6b07056c6767be6c54c6686c453e1d6c42b8326c24c7d46c24c4ee6c1345916bfc9fd76bf497796bc738476ba8875c6ba70ca76ba2e3c56b98f7886b8fc9dd6b86d8da6b78b4ba6b58ac7e6b3c1e276b21f2666aefe1a56aeaffb16ad97ffd6ad077f16accd4e26ac1261e6ac0491a6ab9dd9c6aa02f9d6a981a826a953c8d6a8d10a46a55e1356a51184f6a38ec4f6a08220869cae70769c1909169c0cc8069be6e3d69bc6b26699d812669999e6c69935f1e6991695b69904ec96986998d6983d67d69548d24694eff3a694c79d0693abd9f6936cf3e
  | 7, 23 => 0x721fd5077219f0f47206812871fe46de71ee52ba71e9018971c6dce271874d1a7162ac1e71541dde70fa750570d9558c70d5ec677098f8c17090df7c7080d12b707dcbb8707381e270397887702759d9701117cb6fff00cf6fef05cc6fd9346f6fd553446fc2e2136fb5b6716f9d17036f93c2616f8e9e8c6f6d0f5f6f658ee36f43ea976f0d44416efa600f6ef35b8f6ee69dbb6edfd3306ed9489e6eb39fd96eaf552a6e9fdaee6e991aae6e9455f26e899a276e7c897c6e74d7686e6dbd796e62b4746e58ddea6e4bc5dd6ddc464e6dccbd086dbdca856da19bfd6d7d23706d6cbf2a6d652fc36d5f535e6d4f0de56d42e0626d3293086d2cf7b16cfba4ef
  | 7, 24 => 0x77c666a777af7d44774dfec7773d6e78773ab3cf77300fd3772b419d7711717b76eef22276e595be76d3771076ad33d276a6eed27676ce8c766eb71a766b152f76607724765a45a976584ee07616873475c3c69675c3a85d755f51a9755f44847555a315754e7ee37545d43b753c1a057515aaed7514a1db74fb6bb774f8aee274f44fdf74e4177e74d7cef374cc570674c5b53c74ab750f749a7c357480d247747b826574653a047438a398742b12507419a07b741138a873de7fd073d2f70573a910e4739f2b39739605b47374c7f873722950732194cf7319f258731225907301141d72bc21e472ab5f4f726716a472648e5c724c41d1724ad6d27238611e
  | 7, 25 => 0x7d291a647d11458b7ced1b407ce68dd97ccb306a7ca027e27c9f7e7c7c9266867c86e3807c843bf97c723b297c2e85b57c2a65757bba2dba7bac4d1a7baac0557b8055d47b7c8fb07b7c656e7b5f19c27b3cbb0d7b38ee6a7b2a79de7b1eb6897b103aa87b0259c67afac6a87ad120b07ac3e1087ab0ad127aade3e47a9a49fd7a8cb28a7a8490a17a831aff7a5ac6337a5716df7a129f107a11990b7a0be2f679fca01379aeecf4797cba9a797a4160795b7577792435887922799579200ff0790e21ff790cff8978f708f978ba6f2e789ffcfc788c2ff578826ff6786dfc597864331b7862d689785ddb12785978f0784fc85f7803e34177c708b577c6d812
  | 7, 26 => 0x82752d9a8261ddd8826157308206218881dc083d81cce06b819c32b2814ae3fc8128f3f3811dd05a81109599810ac0a18103242c80b8c97c808d6ce0808514b7806fcaa4806e40e8806c43f7806943d18061f03280583af6805460df80500fae804b096880458e7c8032d8128012f3f17fe568997fabd2ba7faa46a77f87035d7f821f9d7f6c93bd7f477c067f45c3837f295a5c7f1dbf9e7f18940b7ef9981a7eee8de77ee6b2347ed12b787eb814087eb7f9e87e9e811e7e9610ab7e7ba7e07e78efae7e6fdc217e5cb7727e2ed4767e1f317d7e151cff7df44e697de5e2f37de22fbb7dd824b97dbbec7d7da992dd7d82bb8b7d6e9ad67d4a419d7d477b5a
  | 7, 27 => 0x873c288b871d499c87198e6186f9555e86ed1c2486de1e4486bb989c86b2459186b129c286aa9d9c86a924ab869a8951865fd91e865a602686453eb9862df0da85fefde185cf5b4385c712c585b9eee2859f9ced858cc6998574e55285748fba8573a2b885721f6a8555b30785475d7585437c80852dea2884fab69684f3169584e7adbf84d6fa6084aaecad8498ca8e848eec4d8475d574845b963e8455f6958428a1a984135e958412639f84117ec0840206a983f73f8a83cbd3c083bf71ac83b31a7d838cae8a83665084835f8c5c833c7e948338168483324e8f8328c4a28320ada883114e2f83079e2782e41c9182910ce7828b485b828ac9e382771924
  | 7, 28 => 0x8b832ba38b34a47b8b33bd8c8b2f2b7f8b27eabd8b226ac38b187f278b08e6068b0074e58af4dc708ac1d3288aac4b6c8aa2abe88a7de23e8a7a9db88a70cca28a3a09258a1656d28a03962689f2d53c89df2bd489dd480289cf4ea789c21aea89bdadc089b75f9f899d86de89947873897ebe32897227b0896faf758952d794894e9e1a8931b3178928487389148cd389141a2d88d6051288b59c8a88b2a04888ac191588734f388869664f885bec338827a7ae8820d2418808037987f2185f87e8ed2d87e29fff87de143587d82a2e87bf553887b698fb87ac2b4a87a221e28786dcb987867ebf877cf993875926028758335f874beaca8748d75187410439
  | 7, 29 => 0x903d90e99007b8408ff96af68fb809908fb464b68f8c10978f8b65ae8f7e14098f75b67d8f533e868f4a04488f46518d8f3b88678f381db08f34c0ab8f2f8aec8f295bc48f17c7668ef1c3928ed88acd8eb931e08eb6e2ca8eb498868eaca93f8e8f7bad8e578ffc8e191c068e032ec18dfdaa738dd424298dd247838dc036c08db99b488d9ceb668d915f9c8d7d71178d7869e68d6a82288d612d218d1edf1e8cffe9608cfc139d8cea01ea8ce6acb38cbb13f68ca1ca418c7ce43b8c74d8708c6c2dc88c6c29718c5fd6378c5f40998c491a168c3afb688c1775a48bf4bc308beb11a48be74c568bd60d088bcaea408bc200e88bb24cc88b90331e8b89a518
  | 7, 30 => 0x954d6df6952d57ed952c1b279522500394f4901494f20c5594d8a18b94ad78179495692c949410e39481e9869475b1e39474261b946f1f6a946ba31e94545cf49442272994129d71940c7cb49403b00c93f67c3b93d352ba93d18929939c8143938b73e2937ec4bf937c995e936a0d26934f2dc4934eabff9341301993384e8a930bf36e9309a0c39301392e92fb6e8992f74da592e4a40692cf05da929274fd9289a99a9274a52892646ea3924e3119924e0271920e5c769202320891d7069f919509529180cfe5915e5992913a6042912299f991109a519100688e90f7d1fb90f42009909b800090962ebf908d554b908a0b7e9081cf049061903f90568634
  | 7, 31 => 0x995d02aa9953b2339929f7319917b6ea990ffb6b990e95b29909283a98f04ae198aadf4f98a8b7b398a4197098a20661987437cd986710679839f57d9839707a9836ef26982a7c9098267747980f33cf97fd596997fafd0c97fa955c97d861f897b2375997a3ebd597a1d34d97956ff49783268b9773f4429754ba51974a5a399749d62197499882971f8fb6971f7fbf970d6c989700e1dd96fce5c696f5482696e103b996bb290b96ba0c6496b648e896b628d996a90ab696a51654969c892196919a6d968194de964c72dd96305e1095fefb6695dd264195dce18f95cc8b0495c7433b95c31af895a98edf958785a495776ced9553ce269553881e95522fc3
  | 7, 32 => 0x9e0b4d369de1f3ca9db4d2679daa7bcd9da9a9399d64c3bb9d3f16bb9d216f409cf729b79cd5fbe69cc380299c926e6c9c7675b69c72a3fe9c6f54319c6d66999c670a5b9c6395789c50d8e09c4f9bc39c13384c9c0945a09c029e899bec71be9bea9eb89be75a369ba462de9b9009999b6f9ad19b65def89b52b2589b4d69079b3cd8b89b3ab4b69b2dce579b03d58e9af3a5179aee5c629aeb76b19ae4fffe9ad2e1509aac9e129a84bbe69a759f419a67f3379a66c7f69a5e5fd59a56ee569a4f57ad9a4ac63a9a4707359a43ff869a373f869a317a7c9a2873fa9a25efa49a1aac1999e092e299c93a3e99ae8cb8999b87279996391b998ee07199724e86
  | 7, 33 => 0xa2fb2a69a2e072faa2dd25e5a2cab7aaa2acc598a2abd7d4a29f09e9a28a69a4a2845a4ea26c1df5a26ac316a269922ba259f743a22ec675a21e9bbda214873fa207c741a1d3bbeea1c22db6a1b60c82a18ed7a9a17945e4a1778e08a1697d75a13bd84ba1394afba0e5f819a0dc82a6a0cfbfc5a0a58af5a098813da0915b31a07a6a93a06bbb55a06a0ba9a060d4e7a05bb1f0a03a73baa02d0125a0230024a022a277a01eb416a010042b9fe7e6bf9fd4e3529fc4aff79fb1a18e9fa61d779f9f4eb09f8bf1c29f8a2bb69f892c1d9f7a716c9f75beff9f67cab99f1dec7a9f1b26d59ed629319e8c1cca9e6f30de9e56811f9e4ff7719e3bb3879e20502a
  | 7, 34 => 0xa837e8f9a8255610a8120302a80a659ca7f85bfda7de7870a7b0650ba794af6da7916477a77f35a9a778c454a76b4f4da768b603a754e387a7454648a745388ba7352dc1a7147ac5a7070867a701de77a6e386d1a697cd48a689dde2a6768364a65571c8a64757e6a628f1daa5f5aab7a5e53203a5e44e77a5c8d365a5b762c6a5976470a5904268a55abc42a5438ba2a527ab10a50155e6a4f8a110a4f6c58da4cc6d29a4c66c60a4a447efa497b14ca497a2f7a46dab28a46a78e5a4626ff5a460b76ea455c670a44c728da42ac53aa41314efa406231da3d38329a3b74bbea39c9fa5a3949242a37df0daa37cc80ea3736baaa3731f65a328b01ea317fe4b
  | 7, 35 => 0xacbf819aac7a27b3ac6a27a0ac657ed7ac5b47e2ac553eebac3663bbac2c1e29ac207a85ac203c81ac08d977abdd7e75abd9c73dabd61055abd18288abb40d68abad731dab7b52adab65e7feab647f1bab53d44dab29ab5dab1cd5c8aaa2f2ebaa82d705aa816580aa7f968daa668231aa631bb8aa5f8a46aa56082aaa4ba25eaa2bd1bbaa0f7c06aa09eb3baa018af7a9ffdafca9f55f67a9f3f6c0a9e63a45a9925c3da9907e58a98829aaa9820edfa97728eca9744f92a9536d8da944cd73a91417a0a91175a5a8fa0dbca8dbc174a8d17e70a8d0e661a8cc5a0fa8c67f96a8b16bd0a89fcae9a884b31fa8798f7fa86f31f2a8515f69a84a90f6a84315e6
  | 7, 36 => 0xb1d2d40ab1b90588b1a60c98b177d426b15d9913b13fcd78b126a788b0e12fb9b0e0351cb0c8226bb0b3c1bcb09c4034b08e6291b0772feeb07148bcb040f069b03b1c5fb0374f66aff9baf9afebb45aafe9653dafb22933afa392a4af8ad50eaf87e2dbaf782256af6a54ceaf639d3daf44ec52af3327ccaf31501aaf0c320aaf0b96e6aef78c3baee9412baec80350aec5bf2eaea90596aea31d38ae867ecfae80b05fae7a07f8ae49084eae45eeb5ae34b9cbae288fb8adf95653adf473f8addc392fadd68ec3adcd7a96adbb5be8adbb0c5badb48d43ada685f3ad9e7681ad7f9a2fad6cb7a6ad61bd40ad50f9c3ad444677ad09eef0acf3eaaeacc9f0f4
  | 7, 37 => 0xb6fa6d05b6f675c9b6eb0984b6e2d1dcb6bcea04b6af85aab6a9b0c9b677b576b657f013b63e8ff7b615226eb6142983b60754e6b5fd182cb5e0fc76b5e0ad80b5ca4c10b5b811d7b5a438bcb5a15830b59ed08ab5902909b58f234cb584b9efb57154edb52fe6ddb52ab44db5176176b4f848e5b4d870c0b4c0d9ecb4aea82db49b4dc0b4728320b45aa15eb43d5ea9b4122ae2b3d6ad3db3b30757b3842a74b35f22cfb33dffa7b338b889b3167abcb3129c5ab2ff93feb2f88354b2f591f6b2e664a6b2e307eeb2d363d3b2cbded0b2bc2bc8b29e475cb287f546b2831dfdb26a3914b2664893b21631a8b2110892b2069b61b20248e0b1f1e989b1ea3e9e
  | 7, 38 => 0xbc3d97dfbc3736febbf2c6b6bbf0a1d1bbe6e79bbbc7133abbc07883bb9554cdbb92d206bb49c479bb1e13f6babc6497bab30febbaab3868ba905f61ba7dee50ba5fba56ba47a138ba3e134fba2fc850ba2c9558ba1ffb5cba042ecbb9dd9279b9c6ad7bb96f6ca5b95bf854b94ec803b949501eb91232bfb90a9123b9008a16b8db78a7b8d80bcbb8cf998fb8cdf5b9b8b4c543b8a485f2b85605a0b84d6c69b81c86e6b802dc33b7fafb32b7fa2cc9b7f8ed28b7e9c390b7d2bcfab7c51bbdb791368db78c2781b78bd479b77e2effb765a26ab75c209ab751f800b74e163fb749d50ab7401fceb737b8cab73008afb72bfc32b70b5daeb70873a4b6fad8c9
  | 7, 39 => 0xc02871dec0250ef6bfee1807bfebdbfebfe816b0bfe71078bfdda1e4bfd051d1bfcca165bfcadd86bfc62476bfc580dcbfba1f09bfb3622ebf9fe90cbf939fefbf8fc338bf7e8ccdbf65910ebf654938bf653cc4bf625b31bf5c2514bf52f044bf033fcebeeea0dbbeb019d9be9f0fa5be9401d4be937088be8db2f3be6f6822be620193be3a576cbe302c54be159bfbbe00dfbdbde10f89bdca9e0cbdc5a021bdc47c07bdbed79abdbc3f11bdb9d175bd9e2a49bd9047cbbd88ba3fbd71b8c6bd5c6ceabd569d44bd2dda18bd24638bbcf80b4bbce0ee17bcdb163abcca9800bcad8935bca06b93bc8cd216bc82876abc7ca571bc7607b4bc6f13e9bc4e049d
  | 7, 40 => 0xc50b0f03c4f17c22c4ef64edc4e571b1c4cf2a05c49d09bbc46975e9c45b15b3c4552e72c4359a57c42e7276c406c3f6c3cdfde0c3bba153c3970a15c38bd864c37b4137c368bb42c34a894dc34759aac3248b03c31f26f6c3077362c2ff5a7cc2e023dbc2daf057c2da97f7c2cf312ec2be33fcc288da54c27fbc9bc27935c8c26e9b1ec260275fc2551927c23da4f7c23508a6c22b236ac1fd94bec1ce592cc1ae0f8ac1a671b8c1a3a769c17e3825c16eae9ec1667777c158b17ac13bbc25c11b76cfc111efd1c10c93d2c10adb92c10593c9c0e86e36c0e50554c0e4714cc0de4fb4c0db1b10c0c437dac0a7fd53c091d8acc08bbe84c06ea933c050716d
  | 7, 41 => 0xca011952c9fba24bc9f8ee7ac9f3d846c9e8e892c9e49c43c9d7625fc9cb1237c9a9e27bc99c5a94c996ceb0c9932e8cc9901028c95b1a9dc93615f1c8fd0e1bc8f322f5c8da031cc8b4e4a5c8971b8cc87d0e7ec86fcb15c861da35c85c4326c85530b0c84d3f00c849e1cdc83d4d94c8357a45c8047a66c7f170b4c7ec89c6c7e69b45c7e56deec7e4a5b2c7cc2551c7b58e37c771f056c766568bc76227bbc727fe7ec722c4afc703088cc6e14c64c6d9a3e1c6beb72dc6a708a9c69e7be3c693e6a0c686c8f2c673f56fc66c1ee5c66b8835c657cd7fc6073181c5f9252cc5ead896c5d82793c5c197f6c59c7d5ec580cba4c53eb494c53b428bc52a3a92
  | 7, 42 => 0xce6b0b63ce5b4dccce5003a2ce4f5712ce4aed5fce317d5ace0ef06ece07748ece0158b7cdf21d30cdee4f33cdc9ae37cdc23ebfcdc18071cd9e0f03cd76f6accd66305ecd63cce8cd52d7cdcd3bad64cd18a10accde85f8ccc52a17ccb29ddfcca51854cc7a28d9cc6e980bcc684041cc5e9a47cc5cc0d2cc5b0663cc54468ccc51631ccc3dbb03cc397d76cc2a050dcc1f5d50cbfe1d98cbf50b6acbebf870cbe57219cbacd557cb99d273cb8b3933cb83eae4cb7d8f0bcb7d4e04cb69ce5ecb649484cb50d9e6cb4ef921cb3c41cccb349801cb0c4a42cb01ac37cafc3a61caf409afcaf0ddcccae1ce13ca86cefdca54dc08ca478972ca3cd449ca04774e
  | 7, 43 => 0xd277150ad25db1ccd24d8852d248728ed24558f5d2367bb5d22df939d227a095d210ee89d20f7cd6d20eddadd1e2be24d1dfabf6d1cce4d6d1c71241d1bac628d1ba769bd1aafba8d1a93217d187f6b8d18613e3d16ca0bed1617a4ad1592998d1566dadd138e84dd1231a39d10c1a82d0dd76bed0c56c7cd0990cd0d076dd05d06fa9abd062548ed03cabc9d0390299d036f19ed00d9c6ad008a737d00843b7d000a979cff609b7cfb6afd6cfacdd5dcf909c8bcf73c5f6cf686e09cf65523ecf635938cf208656cf1ee104cf196a7ecf118c2ccef9f3e1cef553f0cef4bfddcef33960cee27a34cec3eab4ce978d00ce959d2dce846d20ce7c1fbfce6c81c8
  | 7, 44 => 0xd61a4d78d60e0d7ed6005950d5f879b1d5e14379d5cf0959d5ba5b61d5b41e40d5a576d8d57f7a4cd533aff5d52c7513d52b8dc9d4f73f97d4f26931d4f0f799d4e9720fd4da8e58d48cc0c5d466f399d4574702d44d07cdd442f792d43a869fd437b12ad41c3bccd41a1202d3fcff7dd3f92539d3f88ffed3f4423bd3eb1e9ad3e8b119d3e6f896d3d3e2c2d3cb818cd3c5c492d3bd3c1ad3a8e0f7d3a2fce4d39eec29d38d0da1d37632c6d36d52f2d35f2e92d34c97d7d34b22c5d3464cdad338bdb8d336ac8bd3285fffd325a334d31e59f0d30500dbd3041200d2f274dfd2e347b4d2db6bbed2d200f6d2a6e32cd29b1db0d28c47b6d281ea23d2818fff
  | 7, 45 => 0xdb074bb3daf5e009daef14cddad6de3adad3212ddaa9d18edaa7b70ada77fac8da5b5082da46e11dda2d469ad9ed98bdd9d510f8d9d3059ed9c9b650d9c9159dd9ae803cd9acb6abd9a61628d98f9349d95b6233d959f241d95402cdd9365cc8d91af303d8fab1e4d8f816a5d8efac19d8ed43cdd8c624d8d8c3bfbfd8c0442cd8bf1d00d8b7b395d8abfabdd896af63d87cac0ed85c64d4d823951fd80e38fad7f17e9ad7ed1838d7ebd4a5d7e15ad0d7899138d785b8a2d7816621d7800a5cd776cafad7695bdfd75e8d0fd74cb44dd73822c9d73241fad71460e3d7047ca4d6e85d99d6deaf05d69896cdd687bc3ad6827ea1d67605d0d6576e93d62d9ca3
  | 7, 46 => 0xdf130c3cdf0bc77bdef80f00deef174edee4c313dee110afdedf69f4dedc2fb3dec72b17debea4b7deb1fadbdea1b0b6de9849e3de90e7f2de808106de8060e7de7f0b8bde7d5890de7a3adede5f4253de49630fde486e55de33e284de1ab4d7ddf7daf6ddd97f6fddc760c1ddc1ad65ddb0341fdd94deaedd3dc04edd31dd94dd2f3cbedd29ad5edd27b2bddd27116add1157f7dd0967ecdcfb68a8dcf0d390dcc9e4eedcc8f24bdcbf3d0fdcbc79ffdc7f4948dc53f17ddc468c75dc15be7adc0d1a39dbebde8cdbbe7eafdbacc59cdbaaaeb5dba5c180dba270bddb94eee6db62b326db5a845edb41ab40db3dab48db24685edb1db9b8db18c5bddb08856f
  | 7, 47 => 0xe4db98e8e4c12274e4a63fcce4966ad9e4247936e414a759e3dc344fe3d77857e3cc3cd6e3a96caee399e8fbe396b285e38f2d78e37f5dabe37cbfd9e33981e4e33831ace330b0c0e3106e12e2c273b0e2b96760e2ad358ee2a87334e29557f5e2874929e282c1dfe27552aee2616bd3e243723be22e14dee22ca676e2293bbfe21dfef5e2069f06e200ad7de1fbad6ae1f74cd8e1edd638e1df1b87e1c5cac5e1bb3677e1ad3903e1aa5206e1560784e12cdcb6e1004a8ce0f44cd0e0b154cfe0b0c46fe08e82c0e08e0975e0890187e068b406e04d6edde003a76adfbfe2c3dfb96348dfa83d6ddf8c7657df85cadedf7d1576df739b43df138139df1332b2
  | 7, 48 => 0xe996270de9942c9ce985e137e984f115e9840b59e974286ae9734aa5e94e81b1e94cb292e93d90ece935373ae9060583e8f9f3b6e8e13f4fe8d744bee8cf8ba4e8bab8e2e8b45f8de89acd90e87e77bde85a7ff3e851780de844a62de843e245e818f2fae7e5d496e7c060b3e7bc1e00e7a0eca9e79dfa21e75621b1e748fedbe74840b9e744830ee7253829e71705cde6feac3ce6e489dbe6d7cebbe6d3c175e6cd35a2e6c8900fe68d9f52e67be0c3e666e665e65bb776e6352adae626c786e6262370e5f93c5de5ebd21ee5eae77de5ac919ce5a19da1e59a4bdce57896c4e56e18dee54f234de521a50be51c9ea3e504fe09e4e8984ce4e17872e4df26f8
  | 7, 49 => 0xee0b492fee091bd4ee064d01edf34286edf00c4cede9b39eede84c89ede6024ceddf7a71eddbee4dedd61e0dedc3ff5fed9dbc21ed89bb0ced7dc820ed75d9f5ed35b18eed34ab78ed34212bed2cc7bfed135a16ed12b108ecfc2b7fecf958ccecb2e4e2ecaefd5dec99ef6dec962599ec7800eaec6e369fec6c9ec7ec4191a9ec20b13cec1d9924ec15bfe8ec14d0d3ebfeca63ebf3a490ebf312b0ebe60585ebd032e7ebccdb32ebbd167beb9bfd5eeb7e1f2aeb406b8feb222eefeb1b9a9feaebb36beae7f42beae7b25feadc660deab5d4d8ea9c8c53ea94a516ea868e03ea2ee938ea2a6b8de9e47330e9dc4c2ce9d791d3e9d12c5be9d0ea74e9b73b90
  | 7, 50 => 0xf25dce30f258e8c8f25261f5f23f1f4af21bf636f205f8cef1fe0360f1f95734f1da7bf0f1b3849bf1ad4a04f17d3ad9f1784439f175666ff165d328f1479f2ef1411580f13c68bcf12222e6f1167821f101fc6ef0fc6b45f0f73096f0ded38df0d31038f0c49457f0be3d76f0baa007f0a5f076f0945cbff0799319f06e2c73f064dccbf05e0487f054a301f047ce9cf037eb2ef0296f4defed77cfefa50aa1ef95be8def93a419ef5e84a8ef57b8faef335fc1ef311449ef2a08c4ef1a6b4bef07fd09eefa63afeeea3911eedfda63eed4229deed100bdeeb53332ee8a19aaee894606ee774f8eee3e8716ee35adf1ee2df6c7ee28865dee21ca9eee1ced85
  | 7, 51 => 0xf6ebbdfff6d37512f6cffb88f6c4084ff6a9cb55f690dbe6f66b780df66671a5f65c75ecf642186cf635a2a4f62b4b74f60aceadf6091c5af6028940f5fb6d68f5f16f3af5eca566f5dbf51af5b4f1e4f587c478f58760f8f577caf5f53308fff5314c65f50fb9ccf505a54ef50583edf503c4fcf4c930adf4a6bcb5f4a423e9f49f418ef4934d85f48d5e3bf4782ca3f4738a10f4619775f42435d0f4168d58f40827e7f4081177f3ee0630f3ea28a4f3d71628f3a9cb55f3a77070f3a4b43ef38691cff3733036f37209e4f36d449cf3305146f32a4c71f322e576f3141e33f311585ef2f30256f2d6ebbff2ccc65bf2aa3685f2a2d6cff280ddebf265fd7f
  | 7, 52 => 0xfb9149cefb88fb78fb656536fb62f215fb50f6a5fb461b56fb26bad0fb185e60fb16741ffb152cbbfb0a0772faf397f8fad3ffe0facfb439fac3d065fa85838afa5c6d5cfa554296fa44015bfa146545fa12ce2afa0187f4f9ffdd1ff9f82676f9f779d9f9d4a4e0f9cdc7b6f9c44b15f9b38880f9721adff96ffaddf967a173f9611aa0f9530003f92dd199f9208f7cf9158fc7f90e8f31f8fafb7bf8eda7a0f8ec7033f8c23d46f8c0b716f8bf77a1f8b7daf9f84bda51f848f742f82e5cddf821a1bdf81aa65df80b64f7f7ef4ae1f7e49f46f7ddd509f7c43d1bf79cbb55f782419cf7771c07f7717167f7712f20f768559bf75ec937f75b3d8ef74c0217
  | 7, 53 => 0xffe4f2f3ffaa18f5ff945926ff926020ff86098aff7fd4adff58e3f3ff57afedff4427feff3d1588ff115a90ff083ac1fef815ebfef7e429fed3200efece9c84fea37156fe949126fe8c9768fe6ec95afe69f639fe5df694fe509ed8fe3cc758fe24198cfe236c5afe02b8adfdf0164bfdeaed64fda28674fd8afa16fd73f514fd73a413fd536d0dfd274992fcfad091fcf85d4afcf0eee5fcef1659fcecae0dfcd05c09fccaddc6fcc3aa8ffca61c72fc967d23fc8e1f15fc8bca0cfc74430afc656da1fc37fc8cfc20dd5afc1fb50ffc19bd6cfc0ef661fc02cecffbf9ae36fbdaa587fbd83e39fbcc8b3cfbcb2562fbb66340fbb3721efb9bbf1ffb9707cd
  | 7, 54 => 0xffff0634fffc633cffe6c897
  | 8, 0 => 0x10eee49c10bcd6ce10af5719109989db108a8de8106602d21026e8da0f52f7e70f1c517e0ecd7e060eb2ba8a0e9187990e62c7b30db3a33c0d4c5b2b0d359d660d2e3d660d2c2e290cda57470cd4669f0c5bdf350c041eab0bedd9ed0bcc5a030b8daa5b0b8bbf6b0b198ec00af1fed60aeb16150ae68dfb0a9f6c030a5133e10a4a180909efeca509d69a710907828d08cb2a35082f241e0801277907f0d02407e641970790ca2a076fb91e0769545207540f0806d33f7405c078cc05b64b560544cdf604e56c6204e466b604be9b5d0499b2c10474ad560402104d02c7e1c602b51b88028b04db021cff93020fff7e01c0cf2f01737d8800f8abef002f4827
  | 8, 1 => 0x1c1160c61c02e4e51b9b06e31b92f38f1b54b30e1b36540e1ad3e37a1a9cd5361a6beff41a52295d1a51558f1a507ec01a4426601a28899f19edd2a919e4b47719b15e68196926bf194d07b419269d1718dc0caf18bc18ae18b98c20189246be1867ad141851019617c02815179ba5681773f915175be9b21742223f17416487172371541703b38d16ff67ae16c885cc169f5cd9168319a4167ebc1d167506e11658ec5615dadce1159b56a61568bc1b155b070714f312d414c25be7147be17a14755aa7147387c8144456111439cce4140ddc3212fd05a512c7ac7e12b5374512a036a6128177ed126f593f126ac74e11f546a6116093e1111d5c611106cdc7
  | 8, 2 => 0x2c9d909e2c33b3742b5379482ad2a9b42aa950482a9cb8fe2a339e2929e93d172990644b293de185292e66d9292c0d9728f2496d27a4a978276f815f26c74c06268e2ccc259565192572009525029ba3250036df24ba3ed6249d63ef249231972491509123fc0e4423d4986c23937e85237a559e2358f6eb2315feea22f2b390226d9e5f225227cd2238b79e2222d264220a9a9b2209c14921da3c2021d460ea21b4474221a9023c2140d9ce2136416c212bd53220bd10b41feab86f1fbe639e1f96edc61f505e561eb180c41eaec2be1dbf2e791da0f8bb1d7d6fd81d42c60e1d22f2e51cdca4e31cc1ea541c91f0b51c8d2d2f1c7f660e1c3bd1d81c1a7329
  | 8, 3 => 0x3cd4cbae3cc117773c8ae61d3c79d3023c5cd0913c394efb3bcc4b8e3b9517d93b6b92a33aefec363aa5adab3a2919be39c37352391c69b5386dc6753860df7e382614fb380b1a5e37fc88ca37a8b67b37a1d1e4377463e7376a4f6936aa157736a016f7363bc04335a833393578c84e3567276734d1c21a34bd92e334bca48e33e83ed833e1e4f433c0c90033ac49493354954533513a6032db8bcc3265f7993263f9b831c32ec331b30d7c315f0dca313507a630c2219f30a6803d30a331313092a0e2307f0a6530797d6f30452eee3044248c303ac8283028a97a3002663c2ff1212a2f21b87a2ee5f83b2eb8b4e82ea7d59d2d8044ba2cf45da32ceb381e
  | 8, 4 => 0x4dcff4e94dabcdca4d476b1d4d2e4be94cae6cf64ca3de694c8d80f44c6125d84c50a0f34c1021324be20cd84bba97004b550f714b43cfa04b36c4a04a93910d4a0c99e049e5240848be36e947c093684749554c4716cec6470ecdb246f3f1d646cd9c5045d1eda1458b6160455fb1d04541e84844aae8624488eff6440fed9243fdcee443ee7c4343cfd02243cc419643a4cbbe434d744142a809fe424b4c73417604ab414c63494133469f412582f0411da5b740fd5c8940f62fdf409e34a4409e09bb400015073ff1a89f3fc0243e3f643da43f521ef63eca17bc3eb72f933e0da1cd3e0800243da3a9703da141243d9f9c853d9cd9ed3d084ce73ce7d84a
  | 8, 5 => 0x5dece3b65db7a25f5daaf8da5bf8a09c5bc1505f5b8b47325b8a9b545b7badac5b5cf9ab5b1760205ab5abb15a9a33625a4482815a24f22f59bf3e1359428c4e58bcfd2358652e3d57c46348572b3dcc56cff38d56cdce4e56a65876567ab1f456713ef9564fc878562852a05619d07f55fdc57d55e7a0d655da7180555e780a5541a428552f3dc754bb1162545907f85400b90d53fc1e2653d9433553ad13b6533d435d532b31af52d41b9452c780f052c6dafb52b2351452652dd551d26b81516466395111b38450c1bb7d50ba5f8b509f8ca3509cfade506e3a1a505960925046c44250429db54fed6a864fc5f4ae4f85907a4f4e6d214ed13bb34e2dd3f5
  | 8, 6 => 0x6d42739e6d16df326cd46e566cb455396c8deaf36bf5ec266bf2d3266bbf6b7e6b58cb236afb3f026aeac5db6a866f276a20792e6a0e5a806999900369904ec96986998d694eed63694152886940e6c4690b818468f8c50e6874221a685bd80f67af13ba679b211f6722ad0067108e5267103ec5664b1a33655e0be1655be55d6502a58764d6e24c6448c29f6430b85d63ff7f4763e020e463716914630363cc62a89ff7620d6f8d61fe340661be9c1561b0ce8d619f6a456131850560f5b64260c081b760965ffb608a602b603fd01260364b426001d5a75fecffb25faaa4325f3a646d5eec96da5ebd6c475e7cdd7a5e6214035e4f53365e471a635dfdbd4f
  | 8, 7 => 0x7b9abeb87b4367897ae964887ac3e1087ac297f57ab727867a7938dc7a5ac6337a51c30479fc07f679b86a157985c097797a416078e4f5a278d7caf178ba6f2e77b733fd779b444e770282c076e1ad9c76b73a4776abcfae7663a7c6764401fc75b7bbb075a337077596bf2d75910ad3759045d87584e2737545d43b7515aaed74e1c74f749a204b745985b3742c1b037414985b740279ad73f742fa73d320ba73a4843a7391a15173793d24733d135672c1bc4472675a3b724ff73c71a29ed371801e44712a2db970e422b070821968704ba8336fef2b266f9675c96f321f156f1f7e7a6ef402f46ee55b736ea16f056e84119e6e3ca8b56e160c566d97aec6
  | 8, 8 => 0x8c5ba5cf8c53b6888c27a7848b9a7c8c8b659dc48add29228969c355895dd9a188f2ca4188c8f86088ac191588a3b6dc87abe57287a84624877f470c86bb27768646d6de861a5c8185e77d9d85db428985cf5b4385b3ccb1857f3777855c728484d2c17584d0ab2d84a42b8b842625b58402ce3784013fe783b31a7d83974926838f9fac836a9b7e83490ab082fc96368260f229824f20f6824ebd7681f4635f81d7164a81a9d2f781a2fbbd813bcdaf8128f3f38124f5e7811ec7de8112770580b185228077f719804dee4d7f82a65d7f2d59fd7f1e4fa97ed5e67c7e67abc27e4497577dd7bdf57dc3c7c37db0481d7c40e7c27c3a52057c1b05047bdc910e
  | 8, 9 => 0x9c17a61a9c08a19f9bed4a379bea8a5f9bca85189ba44aeb9b87d20b9b4c7f429b0132a19a8d182a9a80d3c49a31aaa69a02cdee99f9d8c3999e3acc98fd6fd798d247e09839f57d97b3be8397a2ad889790a9e0977c745d97181da9967edfc8964fc4fc960bbbd995d47bb295cb9afe95a70165959b5dd2958aec45956af0e49542aab194ffe11f94dbd1b49492ddb294213f9093a06ffc9353153f92e1305c92a935379244de8392427637923c767591ffdd07917f8e9790dec3a290c13cd3903af60b8faa1b9f8f9730f68f95124e8f75b67d8f66a91b8f0950aa8f0252678ef8c9ee8ec5c3078e5c135a8e349d828d8425078d4f66ca8cb80d3c8ca1ca41
  | 8, 10 => 0xab7128a0ab2fae5aab08b705aabb0592aa7319c3aa70fe3daa6baa8ba96bd003a92e1f67a91c00b9a906a98fa8fdcabba8fa3d0ba8f48ae1a8dc75baa8aceb64a888922ba84f9619a837e8f9a77db8c7a7697e48a7420870a70cc526a6ea9da8a6bea662a64e8b36a648124ca643b4c5a61c3eeda5ef21d7a57263d1a553fccda54e664ba4c92733a3dc3944a3bebdf8a3ac4ce7a38e18eda304b735a2c6670da2729855a26835d3a203df1fa1eb8460a1ea2ffda1a94993a185d949a184c90da156df12a08ce91fa07a6a93a039bc45a022680c9f9b20929f36c9de9ee8568d9eb318869e34edaf9deb9d439ddb52d89dc6e8679d717a869d3b975e9c6b500d
  | 8, 11 => 0xbb32f41dbab4727abaa031c9ba322c81ba2b822db9c192a0b981579cb96ac126b93bfb01b93140c9b8db3bf4b8285278b7f96484b7c3fbc4b7ba7b55b7b328feb7acf0edb7aa7e56b7794bf6b750509fb6f09d56b6e02c80b5f481dbb5ec2866b5c668b8b5bdd37bb5611d4db536f93db535655eb51da5ecb3ef6d88b3b19fc6b399a266b35ff266b2c52d47b275c1e6b1d8d9dfb19f34c8b19e29acb1838f47b1447d4bb141b29ab0bd8805b0b06ff8b0316723aff87daeafe37ca7af99e6ccaf0a244eaedcf6e2ae9fb3e9ae6ff2a8adf473f8adb8d1c0ada97aa9ad70b361ad1f9a1cacf9e6a8abf80939abae1b32aba7945fab8e1314ab858806ab75d046
  | 8, 12 => 0xce16f6e3cdc8ba32cd9702facccd458fcca5cfb7cbd6d1cbcb884e68cb78c448cb694c08cb41d630cad7f953cab0ad57ca8c625dca3cd449ca1e5d15c9ad816cc98e47ffc972257ac92fe007c90dcec6c8bac5fac88323f1c8357a45c7b80108c7abb727c77d5d96c753aa54c74aa3c2c6dc9e7ac6457565c629c73fc613a061c5eaeea0c5af49adc58557c3c5825014c5742e9cc5547d17c52d073fc5164b1ec4d9d7b5c492f2f4c3827a75c3753fb4c2d474bfc1ad5ec7c18ac36bc1645d2cc1522335c0edcc81c09467eac08ae272c02126d4c016ba9bbfd6d0e9bfa320febf75efa6be769f18be2c3e52bdf9dc12bd541193bc41653bbc327097bb553d6f
  | 8, 13 => 0xddce86eeddae2572dcf66048dc9be9a1dc5b1b28dbff73e2db7c6105db27b5cbdb0d61cedae1e332da8a437ada70651bda5e734eda067d68da025fd3d9f67adfd9e2caf7d99ad6ebd992242bd80e38fad7fdd228d7dfee19d7c1c93cd7b87841d753c3f4d749a837d71460e3d7000549d6f25df6d6a4388cd69e5019d676da41d65b2656d5e14379d53fdb85d533aff5d519e096d5053b33d4b4a79ed48d31c6d45050ead428db12d41a1202d4034cd6d3f99519d3f12e28d3c303add3ba0645d358ca24d2eeb599d277431ed23eabb7d20f18d0d1e2be24d175aa0ed11942a1d118e234d111535ad0bc3a17d07dc621cedaf033ceca0d03ceb7c1d8ce63f497
  | 8, 14 => 0xedacebaceda087bded71f1d3ed6973f8ed070007ed03ec8becf3ebfdeccf062fecc677f9ec9f0221ec85e6b5ec663512ec58a0dbec4ae460ebe13684eb7d2b56eb500845eb1c83beeb05af72eb047504eade399aeacf38b1eace13c6eaa4dc92ea5d0618ea36d74ae9f6ba3be9e3dfc4e9430aa7e8a202a5e892c0b4e7baf5ffe78c552be7311744e72b167be7125d9fe6c3db03e6a45857e6918e0be666e665e62388c3e604fcffe5f93c5de5685c65e4ee680be4386609e3cc9162e3412cc1e286305de27df1c3e2760958e2182b15e1f09bdde1edd638e1df1b87e1c02f6ee042b81de03fa7b4df1b03fddf0b1436deae0fc1de7c5035de139a83ddf5fcc6
  | 8, 15 => 0xfee73185fee14d72feceb7ccfe87aae0fe09dc14fdb187fafd210eb2fcc46471fbadfa39fba0a51cfb8cf931fb7afc57fb25dc2ffb1f7172fabb6945fab21684faa3a2ccfa5ed6e4f93fa945f9306dbef8dc5f91f8437cc5f8350b36f8037aa5f7f3cd67f7af6be0f7a272fef78cfa2ef779aaaaf6b22f67f63e7977f63b5758f57b24d7f542c7dcf50962c5f4da989ff4c886ecf4b6683ef4643038f452118af3caa704f3c7c4c5f32ada54f303e5cdf2dc4118f29f8f19f29bf981f26d989ff24622c7f1de1c4af1dccc71f1af9c79f198da04f13196a3f029aa86efb5a3deef2e9b0feee28738eecba126eeca28f2eeb98278ee9b0dd6ee5d7784ee18b783
  | 8, 16 => 0xff89d50dff33d146ff257e59ff123350
  | 9, 0 => 0xfe971ab2f61649e1ee12c54deab44034e5f2c308c708d5a6c68acfd0c0a94172bc1d1430b40748eeb158ad0fa4234630a0e187958302b3d677cbd18269904ec95d017f515b40b6ca4e31041e481af57146d957713ba45360358f846f1957081117a485a0
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x80000104304818006c8080918100000000061060000000000001c4404d402900590c22020120080101420043020f3088081c8020032144404c0400c420a021810018542004302000000000420c0061101038c04000000001082079844040a4010000062200400000000021040c000028880904001080101230200310a2202602000000020041000a428860981000000000a10400000001882069561101039004000000003082000000000e103000080b2106044132144405004000000020082000c101012302
  | 1 => 0xe22020b1908024161101029004000000000003800003000a20564034a2202803d93001630500400000000000180141304c8301ec9000b102802000001201081fb28002c80a01000d90100a3020032a840086044161101039004000000003081b04c851101401ec9000b1028040000100018800000d1aa02181711010280e401000004880440ec93214440500400c422a0218100000310c0205e4182a2202802000010003880000001086010280000020022070022a840086040030404028c08000d288809808000032002207
  | 2 => 0xe2202010148020061101028c0400000a20110380188514c13020000805024605c836544405004000000c0110380109420043020030860814604000000e00881c00200140918100188404043026c990a22028020042508100c0b888080407200f64c4058c5401ec9080b10a8020035508010c08000222805181720c5511014010028aa4182604000000002840fb28202c82a017648405885402000808a014604c86110103900400c2182091810018835404302000006000c40a0025404048c080060a10021810018804404302
  | 3 => 0x88084040000000304418004c82c8298100188454c1302000000000c20a0000000000024004a80c07180800c9404c8301000000101c4020000000310414000502c80980800000280220100000a22024020010440048c08000102c8418100099050123020021001024604000000030041400000000000100189304c83010012a0101c60200000003104000020a8880980801195050830200210a21826040042040048c0b90a6a8880a008004005908302000000200440e00000d52048200000014011038000000000008
  | 4 => 0x202a41826020046406028c04000000007080000001000a202000822001c6020025406048c08006aa1020181001010180a301001822081460400504c1420c0800849828418100105420063020030a840826040045508100c0800c2a1003181000c8058c1301001800b1826020030508048c0800000000000280119058c5301001b2a099060200000810108080000000808840018440402301002322001c602004040a038c04002088005180800004200620200000002002000030548404c08000002c609010000000000006
  | 5 => 0xc0501c6020042041048c08000018202101000000100a202000000102440400324c8018c04008a99003180800c140508302000006a8084040000004048808000028a6090100002058c83010010aa22026020025501038c04004c82807180800000000610000182a420a6040000000008420006a9902018080000510c12020020a80a106040061508008c08008a990201808000000081106000004aa004000000000210414008088207180800853050830200182050246040030508018c08000018a801000018830406301
  | 6 => 0x84008404000000002841400002026410080000420412020000c0b19060200068c1048c08008082c84181001943140a3010000c8a01460400000c8104804002088005181001495110130100000030044020010416304c080060a8284181001884544130200132208246040003816404c040000202021010000605908302000000b0084040030402048c08000000040884001944140a30200000001822100000108100808004a98209181000c8008063010018280990602000000020440c008280409181000c110412302
  | 7 => 0x1900b2026020042016304c0800031a80518080101058c8301000000000820a0030508104c08004a88009181000c835002301002108a00460400000400488080080882051808000000002105002100b2026040000002028804008c82805181000c80080e3010032a840806040021016214c08000000003084000000500e201001820b1906020031544404c04008c828071808010142002302000000000c2140000041048808000021001101001190180e30100310828046040000006048808008c88209181001010180e301
  | 8 => 0x140b182604000000000000400c420a031810009951101301001900301c6020036414028c040042a1003181000991040a30200192a2202602000014042480000030140918100000504c82010023260a106040030402028c08006082c84181001094200630200202640046020026416304c0400609900118080000104022010032a840826040041402028c08008400c09181000c15110130100310628046020000016400800004c82c809810008151101301000006401c4020036440048c080000004051010009500812302
  | 9 => 0x182828246040026454038c0400011a80518080000000c1103000008480840400404c8038c040020990201808008500812302002326a00c6020000000038414000100c091810018530412302001b20a02460400304c8018c04000019001100800c151508302000048a0146040000041404804004c8a80918100188314063010031280a1060400000410288080020a1020181000840588530100000030144040036544404c04006c82805181001191040a30200000848804040021501420c080080a1003181001944040a302
  | 10 => 0x140030505028c08004002c4098100000000021030010a01014604000080a038c04000100c05181001853040a30200192640046020031016314c040000000208818008005881301000002aa00400000080a048c08008c90a011810000004802202000002001c4020042508008c080080804071808018830402301002320b10a6020041016414c08000002c809008018840402302000006aa004000040548314c0400ca18205180800d91000a302002026400c6020000014028804004c82c62980800020180e301
  | 11 => 0x22a6090a60400001010388040000212409000000001002202000002081c402000000001842c0020a28051810001a5150830200000048084040045508104c0800ca9824298100100059013020020a0b1826040025508104c08008c92803180800c1214123020018203024604000000a0088080060a10011810014530508302001828a0146040041406048c08008080405180801054200230200000428084040040545420c08004a882091810014552101302000000b10a40400404c8104c0400a6a8880980800020180a301
  | 12 => 0x160061509018c08000001407100801013500a301000b20b1026040062101018c08008ca8a60981000005200520100000828084040000101028804004282c60981000c141508302000000b20a4040000041028804004280c09181001190500a3010010a840046040042002018c08000000c071008018530508302000008a8084040001816304c08000012a0210100041028123020021284082604000000000841c008c88005180800853040a3020018203014604006214d404c04008280c051810005905901302
  | 13 => 0xb10a4020000095104804000022a40100800003240620100000628044020000115214808000010a03101000003050820200000608044040000041100808000018a62100800004540620100000000242000000000010408000029080901000002048020100000a29024040000148314804000020a4290100000520c1201000006400c4020000101104804000008220100800001500e20100000001802020000101420808002082c84181000002540e2010030a80a106040000101014804004280c051810014152105302
  | 14 => 0x8480c40400000850288040000182031010000021412202000006281c4020000105018808000010a0110100000521052020000080982402000010140080800001aa409008000045440202000000502440400000d5200808000010a4210100000454c0201000006082440400000d5400808000021284101000003140a20100000a2990402000010504880800002928090080000324c82010000080804402000001620480400000040310100000214842010000060990402000000000840800001aa201010000025412202
  | 15 => 0x80902402000008502880800001aa201008000000040101000006090240400000c900880400002020310080000058c8201000000b1024040000000424400000020242900800003040a201000000b21040400000940188040000102051008000030501202000008480440400000c50188040000102641008000000080101000000100c40200000c1414808000020a841010000020480202000008a880402000000020040800001a805100800004150420200000030144020000108048808000020262900800004040a202
  | 16 => 0x8220400000163148040000102031010000000100102000006a00c4020000114028808000010a07100800004040620200000000042020000081008804000020a01101000004140a20200000408244040000000028400000018220901000000000e101000008a00c404000008142080800002828410100000404c9201000004a0044040000101048808000000001080000001500a20200000608044020000105204808000018260100800002544020200000a2a104040000000038420000002c60900800003040a202
  | 17 => 0x429024040000141414808000018a641008000035485201000000a0244040000085008804000029a80900800000000a101000006090a40400000d510480400001020510100000524c1202000006080c40200000d400880400000a8091010000000006102000000a01440400000c1038804000010a641008000020402202000008a8824040000094008804000020201101000001500a2010000060a124040000040028804000010a841010000025440201000008a004404000008501880400000008088080000454c1202
  | 18 => 0x108204000000041440800000000508100000000c91010000000188202000000021440400000006408080000000c1102000000021020400000000484080000202429010000000101102000000000a20200001054048080000000208808000051501202000008a90240400000001004080000000408800000032040201000004a88240400000164048080000000408810000000006101000000010220200001091048080000128031010000050485202000004080c4020000000304404000029282901000002040e201
  | 19 => 0x851020000000108202000000041040800000008488100000000c5101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x2019068190441805c160541404c120441003c0e034010300b028070240801c060140400c0200400
  | 5, 1 => 0xa027098250440a0900d08c1e01c2208408044210801003c1f0781d0300a0700f01c0706c0502811
  | 5, 2 => 0x843501c1f018340cc010c80703c310b004028110c02f0b82d0282c0ac070282a078040281f0a408
  | 5, 3 => 0x43e0b0310f40a0003c034190ec1e0743a0c405044080501c0041e094250b81e0e438098370d81f
  | 5, 4 => 0x44210040a108040600a07011028410281e0ec2d03c0f0040d0200603401004320780a1003f02801
  | 5, 5 => 0x138110284d1304201c4b1280112448034070e40a0842e020040784703c4603c451102210c080d008
  | 5, 6 => 0x15855150250440709811078530280a1483b098490100803c5104c510c40f0a8120e45013c0e04830
  | 5, 7 => 0x445f17c441080f0785e01c060284a0081e0205d118071700f16c211183c1683f164580443113457
  | 5, 8 => 0x1c2f1900a0a01e1083c094410944304c4e18c1e0106207813048011840d1445b028040b85818031
  | 5, 9 => 0x1c0a0281b028390e8310200801c5301c0a0d465084080280305c31048370780e020110280f1200a
  | 5, 10 => 0xcc5019c0613c1719843
  | 6, 0 => 0x347d1f07b0446a1e8791e00a1dc041d8751d0081cc721c4081c06f0100a1b86d1b06b0286a1a468
  | 6, 1 => 0x234841f8882301e22c0a228890283122087010860200421411210830286a2088103401020801fc7e
  | 6, 2 => 0x70832649805811070970781f07c961f85e254940289306c92244901a8260441c1a80423c470488e
  | 6, 3 => 0x1ca82787b2a46a2a0a729812178a503c1f028771a8a4078a3288a12809f0349e0589d2700a26c9a
  | 6, 4 => 0x4cb02dcb61b41f1f8b52200a2d0a62cc0a07cb2220b12c0af034042b8ad0582e2b01e2ac312a8a6
  | 6, 5 => 0x1a4c23041c1b0b01f8c0010bf218be2d8bd1b8a61ec1b0280a2f01f07c6a044bb274ba2e4780e4b8
  | 6, 6 => 0x33cce230cd084082741f2fc792601e1bccc04ccb3287e324c831cc607c1e31477310a80e40430c11
  | 6, 7 => 0x1e4db154b2044da364d835caf0206007c0a1a8d6354d432411148d3294d2034b61a8d1180d029860
  | 6, 8 => 0x394c93900a2746a38ce20209d3841607c13324b022031044e00703129c08020df06cde374dc2281f
  | 6, 9 => 0x1f8ef0787e3b4c8028123b8b0070623b4ec2a0391e49d1f8eb3a81f3289d1e8e93a0e702821010e6
  | 6, 10 => 0x3e81f2cc39058f93e00a324f70581e20cf6178f5378f43ccf20e4f12ecf01f8a6298390447720cb0
  | 6, 11 => 0x2d9020e5013d0070286d3081f400e5310ff3f8fd3f01f20cfb01cbc0289d028b9390160e40407c07
  | 6, 12 => 0x34052f50b42909420a81f8f641c1e0f4974180d414602c0bc2a0f807d042c08940c3d3e10023c08
  | 6, 13 => 0x44c313f8392241344911170e21ad102982143c6b20016020081d0f4438814347e29cdf2750c378ac
  | 6, 14 => 0x44bc0700a0700d2a06d0591b2411a3b519460752b117459151ac9b034112c0073241f4500807cf7
  | 6, 15 => 0x1a81c488112b8110480a485203d00447c9d1807d47811474111881f4011c028111b46a2d81c020f5
  | 6, 16 => 0xc52a2000a07cfb2a4a84a49e2c1281e82e49c6a2a8112c126494b049123028132802136c0a3f093
  | 6, 17 => 0x1a8732e81601489070c94ccff2341f4c8b21a531034390209a1dcaa4c12f4b92d4b1124aca51b90e
  | 6, 18 => 0x4f06801d3b0141f270e42213a1ec7e034124e45e2a00a4048a1a8c24e0a64dc1f4d8d2029353c934
  | 6, 19 => 0x50439020831b9404fd1d0780a3b49d07c1e048ba278640e4314f4214f93d1a81f3a41e028ea2fc88
  | 6, 20 => 0x28161b88d0f49d0292f2701e2381f1e8b9028b631811308392f1455100450c0a508fa05888500ed
  | 6, 21 => 0x221481a8790707349d470285e30c961a8110780f4d4131b00807805248072c0081b87b2e47729946
  | 6, 22 => 0x180c90591b4e8a81a88b2c01f2a00837c6e524d31b80a0780a2140d20c13098110c4391a87b47839
  | 6, 23 => 0x53c7a0841e530b036cb85394d0214c52c310e54a4dc080281f1f906200391f8af20c6b07c1f1a8bc
  | 6, 24 => 0x354855d56554040480804c9d070390e40855100045530211b50c8d028c7549515411b458214ec5e
  | 6, 25 => 0x56866324ed028883a95b568900e41330d5933158390ca1f8123200d044794a4134b0122b54655c0a
  | 6, 26 => 0x5783d5741f364b03b408034b01b87e538c5078fb29d0d0e4b3298c51e8070281f1780757069078ce
  | 6, 27 => 0x378124f46a584081a8bc1f8ac1e95a5345e0c4b04014d078120e46a581521a94a04c6d5807857d00
  | 6, 28 => 0x1f964034163341f1ac7b02159550390346b07c080449d58c6e1d13e1b8161e962078b020c084c489
  | 6, 29 => 0x2a07e06c39274113dc083241c3955c5952f078e207cf436d080b89d37ced360a83b5402c09d0e4bd
  | 6, 30 => 0x3f01e275004dc13299315a81f0e5263ad6904c3945d6859c1f044aa1b80a1a930598fa034e2400df
  | 6, 31 => 0x21c7e04573035723fd71099264246a5c01c0e40a5bca61a8112a53a0481f2a16e5b56c29d025ac12
  | 6, 32 => 0x2c0ae5d51307cfe2c89e021121780a1a8f40285e01174049621f80a37cc7450310280d1781101080
  | 6, 33 => 0x5dc1f044122e46a078f807d5704c13210c73780a07cc91a97607c7a04c1c0840a0280a4e48039075
  | 6, 34 => 0x180a622169058a85e4715a4211786920c0f1c0e45686a5b412071780440723cdc298390201c04839
  | 6, 35 => 0x318c72981f07ca62a011058e51ed04178825387c5e81b044b74c48b4940d2981c2b8693395a1ac3d
  | 6, 36 => 0x2c0761f86e5f57c5841f2d81b2d0b90200801cb42c57b0212f548115c52d07c1146cb00787a1f889
  | 6, 37 => 0x268c654069028a307c8049d7f07c7e1acb72680a2041137c0726401255275f8e62241e3d06a3254d
  | 6, 38 => 0x1780d07ca82100a4c9441780a0780a2a0bd6040a2740a4b0c21a81f2d4a62b8111ac710202101d80
  | 6, 39 => 0x4a008034790201f20d860c47e614b0308130b939334de6106e60d82558de02879400802983950c39
  | 6, 40 => 0x5009e61c263d0da0e46a01d480111c07c0804821044393b5162dc124f4044f8c0028df200a60485e
  | 6, 41 => 0x5847e0786a078b0028911a98907cb6471881bc7b1dced014c5378071ec040201207816274c554106
  | 6, 42 => 0x78f007cd407c1f640c21818f200f0368b25498e6358c62cd720c0a1781229c6907d8a2054e34483
  | 6, 43 => 0x1ce85b06a0280d5c5062b41127592078e30445e3acc20f5820480a04c8307d9104c16598042a01f
  | 6, 44 => 0x41cb704c7e37cfb65c08314a8414072f00a6592a2a14c034393106f59413654fd31194629930341f
  | 6, 45 => 0x638f82750d4000a2c55d4343945ca62213104c6a660113ccb40201e3c439571075b88707c7237839
  | 6, 46 => 0x4209b020c92007a664e35680f1ecf41b46d20cde1a4080e40a3b41c338830e47720d1e55c0a1b956
  | 6, 47 => 0x2c8391e88038c3125c1f4145e1a883589573a0a7044ee2a00a0700424080468ae1e59b1c4b2668a8
  | 6, 48 => 0xe483440e00c4083001f2b8125b9603ec113b51f5e0d40e50f028316701102021028082345e0b8d3
  | 6, 49 => 0x28e43787e0480a4550e6780d2246e4b40a011282e51a3919d3d8160e4bd274e5411112805c52c0f
  | 6, 50 => 0x7ca84581c2a0ba1f4b95b4160781f5acf93bc1c2a05e020161ac8009954178072f0041a86220016
  | 6, 51 => 0x4c89d5d1a36899007d7b0705c2d8bd07c5e2fda1275a067d201b8830597e07831324ff3489d2351f
  | 6, 52 => 0x43da527c6a268fd0719c3246943c162986a1a81f308c929cf03c141690080492b0786e0e40a028b4
  | 6, 53 => 0x2880640393a40a044a605985354bf04ce02c0d22680a04c0a4ccf004545
  | 7, 0 => 0x6c1af06c7e2017e01c1f06dae6b41f6b0800e5146acbb1cc3906c312000449daa6a5496a0f269da6
  | 7, 1 => 0x201ae394396eced6e87e6e5b8235b76d9936d41b01cd66d0a806db4181b32c0314a8f26c8806c411
  | 7, 2 => 0x7dc07101b1ddc33b1c2201b4700b06d4081cc803b5c149dc03c877201493c8606fdbe0e5b66f5bc
  | 7, 3 => 0x72831725b82101b1801f2edc807c801cc392001b0e46d7200a5081b200071806071dc64048071480
  | 7, 4 => 0x2001f7401b200ae1cc1b6751e7381b634c773ca673c3973880181cd711cc72c314501f1a81320131
  | 7, 5 => 0x395c36e0f2181d706cf607cc9720dd49c137581107dd51a9c77508074c1b749d1359c031c1f2346a
  | 7, 6 => 0x770c232473180607001176dab3c9ad181d31dcc90e5b12001f769d9201bd1ddc33c9c5699d82d407
  | 7, 7 => 0x49d3179cb07981f79413181b61801f07c1f7903978c1b788e5785e077dde74460200dd70dce7741c
  | 7, 8 => 0x7ac1f06dea0208053d013c98d7a5e33d81c7a1dd06c1b06c7e1b5922001f6341b5f9e34a9012c039
  | 7, 9 => 0x7dbd181b52ec7e07c397c9c04781b7c5cf06db9659f07bc77325ee1a81f200397b4317acbb04dec
  | 7, 10 => 0x7586007c8d649f64c4de7d4802b81f3758d774f27d1ab6e06d2b81f201a47cc800e5d604cae6d408
  | 7, 11 => 0x6c0807df97701b47839371f8181c406ca806cc60292769039201a9728dd741c0070086e1f758c1b
  | 7, 12 => 0x1cc390709d7f5fc49c1b7b5ce7e9c1200807edc57e01f7e8777746079dab04c1f7008071483201d2
  | 7, 13 => 0x6c01c06c80805da04dd707c8018083394801f8de201f86ac8d72cf4225b8180b007e007fd7b7f9bd
  | 7, 14 => 0x818dd6e080236051a86073de801c808120307c1f809e307c73404ed39503224310700a210dc3d9bf
  | 7, 15 => 0x20080234112340a760ed20209820606581c201a60209d7bc801808d451d407deb202076b9034041f
  | 7, 16 => 0x7dd08346a6e1a606c60831cb07c04225fb82cbb7841f820f41a9a45247e3c9ce71dd08288070dac
  | 7, 17 => 0xe6126920b205017ce118401f76060691a87081b3b4dc180086ac8983c1b6adf306c1f6d1a480e0e
  | 7, 18 => 0x4c61778c3906c1f8587e0701c0701f8001b06e0504c6a0e41b2d48006e156e81f1f8808500a84ce2
  | 7, 19 => 0x71c606dc1f8007307c606f4605f88006e196e0807443902218325c87581b06c7307c9d2014907c1f
  | 7, 20 => 0x7d9d2c1ea028040e5c707db40e4802701f6dc1f181bd1cdf306ce571077275db2001b2c21a028ec
  | 7, 21 => 0x181e51807363480201492006d6f4f22021949c80318e270039788bb874f23b0392ee1c3c8392a21b
  | 7, 22 => 0x2013104c1f200137e41f889e7634801a9d28862087c6006ca840deb8780a0e41f7f93104d4f181cc
  | 7, 23 => 0x71411899ac78e256d09c070802006a07e11206082a1eb7b88d7881f691aa790890e49d7411e89223
  | 7, 24 => 0x234807a5c7405b780cc97046d8001f71c735708078d7e711d007c6a658dc4062207e0f2347721227
  | 7, 25 => 0x455c748806b8c9691036a07b789b58a41f1f8390e6286f4607421e759cb7b5e12ec0a450111dc13
  | 7, 26 => 0x6989d201a41801b8a1fe011f32347e2022b2a1e46dde707c1f07c7e8517e234842008d8a873835f8
  | 7, 27 => 0x744f253c398a81b7e5142ec1f07dfc07d317adcf201ce8b4e5201e51813106cb078e2c07ce20e411
  | 7, 28 => 0x7d8396ac60210e206e0b2341f07c1b4c4608c01f719920e4b5201e5634b08bdc48b8c207dd807c1f
  | 7, 29 => 0x6c480202286dca8844dd2358d022313b46d06c6d07e20201f306dca06db86981f06c731f839325b1
  | 7, 30 => 0x6ce28a1966b89c8c1e28ac39235ac775e71f86a200ae6c47e7081f07c1f6d4ed1821f829a93b5ab
  | 7, 31 => 0x7c600e5c41808007c392000a7f2333b4b0788a88c8d67e99304c77182052001b0103973c800e460
  | 7, 32 => 0x201552003906c80235b131dc10c62f73477769e7021bd6b8e52241b07c9d1821a7814270da604dc7
  | 7, 33 => 0x723549db41ddbc374732001f200bb2a2137b228748113881f8d0ed275c1274734f0c707c0701c8d
  | 7, 34 => 0x20039211b7236098dd318d81307db46d5dd89413795e2764606e07306c1f235d32123106c607908d
  | 7, 35 => 0x236091f8ae63411029e807c392c01c07c607901b6e9bd201e706c8301c0706c088e08d07def20de8
  | 7, 36 => 0x3c9ac2c0b0730c72a2391a8806a46a1ce34508dc4c5d870480858136347302996205de0e5b406e15
  | 7, 37 => 0x211de0e5317c9276a41b1b5c24c5e56990106c6d0701306c088741f800396b1d806c3907d493b077
  | 7, 38 => 0x7ce2399e8180c978e2e8f08d021f873ce589d8d2b98d84c1b8e9ac89a1b6981f8ee3a78c1f6d0ae
  | 7, 39 => 0x700133c9a6180772750371c1b40de1021c887a036d20207c1b5f9e78fa12325d88f41f2341b224b0
  | 7, 40 => 0x1a9b12ec6a2123f634a81801f07df57201f874802341b7641f201b67881f0114f659aa0287e3b480
  | 7, 41 => 0x2341f7040a7e460225c37881f63413729e72001f692334c4bb1f81b79480740f6775319019d63501
  | 7, 42 => 0x6e00905eb701ac571ab0e4136acae2003106e0907da68b4393b41b7201f1801c6748d201ce869a8
  | 7, 43 => 0x2d5f2835ab8091e701a63701f478801a9a70e404658847e01b1a9b007c805f9b43b58d6c08d404ed
  | 7, 44 => 0xe5276b8390e4608e48d1a8e558d14479ab79243764f67a1e32ec39359f447880909c57612707e00
  | 7, 45 => 0x9181f915cf2001b1a9ed760dd78e441f9a90701b07e2187c8d6a41f06e1406c077481c0e57e1801f
  | 7, 46 => 0x49da47e5a60e4d6224dd740807203907c1f710807f13170c8920039275c372dac7808006dc33b01f
  | 7, 47 => 0x75cb00e59d202472001b06cbb6913170c1f7a81f4788d07dd12101f3ca020e4bb1b4080e6001801f
  | 7, 48 => 0x8d5bb181d620c80029272101b9040820039798606900453def735b4236171cddf045a4844807e407
  | 7, 49 => 0x1dc8076c9d830801ddcf3789d73c7706ced58c601cc1b234603c8891a83907db87e01b52625405c8
  | 7, 50 => 0x5fa119162a388391cc7e324396d248181f31806007de36d4606f41c2a0bb07dc5675f23940781407
  | 7, 51 => 0x181316994f0e41f071fd7943978e2307c1f2ecdd04c9d80c737fe315241b3c8a8200a806c800e439
  | 7, 52 => 0x205e36c8c20e59d6346078c392ee3506c131b48407c1f7b8802740882480775c27ac39926298e881
  | 7, 53 => 0x6e21c0e596235f02c01f674807a58d4a9a9739f43957e0c501478a880cc9690117ae008683907c1f
  | 7, 54 => 0x7ee07234801801f2b81f200f204db36f4b0859b06764a0441f2c01f0715f6ac6d2eddc3081f0e4e2
  | 7, 55 => 0x2701f1803907c8d7c439555a4319fa2b942405f30e6323088d07c07399a41ce076e1e68160989813
  | 7, 56 => 0x2108006de48f48007c3969d31200ed8509d79e057941c38931748805f8814047e7e64b07c1f40c80
  | 7, 57 => 0x2001f011b62001f8b6112008d78cc7044736340807dc5201b96ca3b2009d70d7e6c5bf046257e19d
  | 7, 58 => 0x1101202095eda42241b1a9aa07c397e9c78a5b72b9c8744dd201d9324396581f78c1b200138046a
  | 7, 59 => 0x741d86acdd2007a900e56901b7fe036586007e096d4808347a2012702a4c07dab318802b9ec1a89c
  | 7, 60 => 0x73dd1180e201005299ae0e5c477c9d7008d06c1f06c800281f201ac8c07e395a46b4806e01b78c1f
  | 7, 61 => 0x6c800e41f70da9378ed2a2058ddd68e5b18201f6d23007c1f7a480200113b480029e76d89d23477
  | 7, 62 => 0x72dea3246093473011146a81b7da03200397e0601f8394049d06cb01801b04c390288007e254060f
  | 7, 63 => 0x8b9f8478d674c1c748392006a7224b3d08d0e549854112049d0e6172a01b04c1b4c62606d1e0e57b
  | 7, 64 => 0x2c01f07d8d8147b04cb0800f22a2056f24e7901f07dd27adef325aa31dd87748d2341f6de2a86c04
  | 7, 65 => 0x1f9c23ca4f744398248006c1f06cbb57dac0e5012246085c1b0e59d7357e274f4325b47dc806a5cc
  | 7, 66 => 0x6e33729d2201bb0e48007d2706db2224802022f6eced180601aa5074e091806d6587749cf22c0c6
  | 7, 67 => 0x7e5d107e11200116e877234a82c0771cc1f2c01127407901e493e036d1f304c1b899a6201be7641f
  | 7, 68 => 0x73dbd405ac789d106e2b838846d17e201962018d201cf9381f225c86d8e204c0a07c8d06dc606de3
  | 7, 69 => 0x180800e41b028396dc808a06a7699d6d01b236153981f404737f99d5f9273d8a81a9f85f8c28441f
  | 7, 70 => 0x28bb70d310e6171aa3d75460201aa7952a635ab309b1704132a243180831f8dd07e2d3b48007c80
  | 7, 71 => 0x3c9d90722d07df82108d06cb063527830138dce573e0d04ddd4c61a8541f2001f6c8397381f6901b
  | 7, 72 => 0x7cc9201b26d46d201c06e9e3070bb06e1c3883906e39020e2399c078de81f81f1fa4c7923c7e5ab
  | 7, 73 => 0x73c31829922364e0e41b6c1b406c1f1801b761966746a5f9cf2b9ae2741f701ab071aa07c317481b
  | 7, 74 => 0x691d407dd0804dd6b91e275311f9318c87e85c1f205c9699427755f1cdce0101f06dc407dab7201c
  | 7, 75 => 0x7740806c1b06c136d07e58c0470c1b2008018196399a46d08040d8d3962707dc107c6079c1f84c1b
  | 7, 76 => 0x3b47b2006086039201038da291b4892c0801822406c1f20060235e5524b06341c3c9b075a007e527
  | 7, 77 => 0x211ac8b202275b0021b69499207ce50e41b06dcf6e17b8f8b02241f0e5d62ba5107dcb01c392241f
  | 7, 78 => 0x3d81f045b06b06d210801807373c8d2007a200317d0088141b201a92008d6ade806dc3405fd200bb
  | 7, 79 => 0x6f0080e59607e0c235c01808071c6a181b18ea211ddf018060200396acb078c6a07e057a5b61f839
  | 7, 80 => 0x3c81b06c3921013759b62ba3c7001b2748d0108d2c1c06ec1b201ae2341f201b46c1d34041b07da6
  | 7, 81 => 0x1a9d540c6d2001b851dc6a9c11801f234396ba3a7988070ce6180e5738ed4c62f6981f06d496e200
  | 7, 82 => 0x9020e3b4396348469e1a701ca2a1c16f9f6201eb07c1b0701f3241f2c1c375c9d7c40a2006004c39
  | 7, 83 => 0x815ec07ce23b596028bb06cc7800806f4800201f3c9e84c59606cc978c1b8008d07c6006c1f0e4e5
  | 7, 84 => 0x2341b02877691ab81039045d87248d70202071b907db540c1f4a8601cc801801f6a9ac2701f85cf2
  | 7, 85 => 0x70807fd238ddda698ed4c4e506c1b2a01f07de56c01f78d5f200801dc11200806a080864c22001b
  | 7, 86 => 0x570ae4c5ae06cc9635e37e08018200070776c8ae6ac1f2048907c1f90dc020c1c3746006c9d3247a
  | 7, 87 => 0x6dab234ed40480201a93b41f40dc26ac110e5274aa038397e6dc1c3088d834392008d8f48040439
  | 7, 88 => 0x6c81f7ac806c1b381cb082daa70e227cc9d844077ac0a1cd960c5d86e1cd938608141170ced75a04
  | 7, 89 => 0x2008170dc07e41b854087808085c1b1a8dd06dc51f9aa845930e43980d9d6901c40de465a2437200
  | 7, 90 => 0x2b91e869f970e0088c1b180b0932172ec1b374608a47e2c0ae1f81f201311a81f6b9b57ae4c0286a
  | 7, 91 => 0x8a8112001f6d08d200e5825ea31a1a2d5c44a83972ded6dde371514010e580dc379c04010b07ea35
  | 7, 92 => 0x70042008094c802a0771b5491f88d38a270e47707db107c397701b8a8137e08007ce24787b7a5ae
  | 7, 93 => 0x86e2c0e5aa022111ccdd6ad14734807141f749b20160018073201d09521286c1b738601ce4a07cc7
  | 7, 94 => 0x7e41f6b1b41dc6079c8006dd82041107c1f200c60e41f395cb20501868110709d8d08039a3288dcb
  | 7, 95 => 0x1b41f674bb044bb23480201496ba033c9cd4786007c1f201036e60b8dce26901f1dc9c0e43937460
  | 7, 96 => 0x4786d27632691d30224b76e4402a327b0606d08006c1b0e5d82a2300e41f2c0802341f1801f06df5
  | 7, 97 => 0x235c806dcd7ac39846030e4e51ddeb8341f7a62c389b706c897fa203948020060204800e40a6e839
  | 7, 98 => 0x915c76d8731dcb51f9f17443907c80200778500a2a01f1a88007e0707e4c235b7824802c1ab4a86a
  | 7, 99 => 0x7046d881271b5ac4c4a8299ee1a9b84c5b407ca86c57e235ea7946a8459d07c1b1dc80478ae77c8d
  | 7, 100 => 0x741de40480858f24f18d8d8833960a865b4200c2939032b81b8688d27637071b18f49d1a80888c60
  | 7, 101 => 0x6d1e274e156343964cc93989d0e4dd07060388844c4602a09d1807e20149858f2636014c41f201c3
  | 7, 102 => 0x11ab6c41c2007e7c81f201e37a01b9308d6d4bb224f2274801803907c80749a4379fc92d7b04c1b
  | 7, 103 => 0x1fa5507d14200818d2181b622021c1735ab71dc93b41b6a6405f9967dda67006a0281f0e5cd234e2
  | 7, 104 => 0x49dc7864e206dac06e4e7d6095247a71ce5809d38c4132257b69a2c9286d06cb506db01dcdd8b8b0
  | 7, 105 => 0x845011cc808ada48ec6020080309c406de81808d40e4e6b8607c21e738e507e2507def0446074c84
  | 7, 106 => 0x1b4ed8683907df80c43107c1b90dc37e480201cb3700573514200c907da46b81f69c802351e7424f
  | 7, 107 => 0x7dfe04dbc74c73710ed07d271a860234831f8847cc808009d8cdcf1ce1c770607ecae071d838880
  | 7, 108 => 0x23b0e602
  | 8, 0 => 0x926568c25d9521007e5c7f25b06e5a8408070a5785e59962518c25747a569506007e51922541b630
  | 8, 1 => 0x97e4891de693a1707c6d8e23869e5c9221090a1095a4970a1f95da79265706e5d85e5e06c80971c2
  | 8, 2 => 0x7e6306e1c7f262840801b6420e6587b01b92257976109201f9243996e619681f8c08007e5196660
  | 8, 3 => 0x91e3870a5d69e1c2025718039975fc920600e46007e1706e59964397981b180609465470a219465c
  | 8, 4 => 0x6c8097c1b0e4600e64e69e5d885a7479ec0e480180808e0602025c9781f971c22006d06e5997a61
  | 8, 5 => 0x95a518e0807081b06c6097de61824e06e1797e5d2025496c6d95e1099249884801825e97c80939c2
  | 8, 6 => 0x96e2196a302011e85e42979c28e2108e25798a6006e64976492341b962178425e202388c01f0e5fc
  | 8, 7 => 0x6e10984807086d8c06d9461c93880886639225f968399386006c1b07e1f98dfc06c809641b95a48
  | 8, 8 => 0x799a79225b9681b8e1ec06e5c8c08096c6d96a1c964808c25706e4987c1f964390e43991e428e080
  | 8, 9 => 0x9581f06e609701b85e588c25f98a64202380e4800e41f870808c2640e460944600e5a795a610e41b
  | 8, 10 => 0x886611824820217200800e66307c397f2429746006e1069dc29465d96e62969e62008006e1f06c8d
  | 8, 11 => 0x886489625707e599265406e4706e5c06c801b61c9766085e579225b96a3806e5b96a309586d97a38
  | 8, 12 => 0x9601f9648020217180609225995e592024785e108e21787e5679a568e24e8865890a5798e10841fc
  | 8, 13 => 0x95c809241b07dc290839182541801b06e1f2011e20221976589581b0e651181c207e3087dec92080
  | 8, 14 => 0x7e579764906e1c8425820060840607981b69e59798809221707e611801b1b6599224295e5c92610
  | 8, 15 => 0x986427981b2021096c6096a1095e6007e177986093a387b2179501f85e5e989c207c60992601801f
  | 8, 16 => 0xe6578c2490e6108e2592025990a47202421824706e5e1826306dfc06e5a966622026497e569224e
  | 8, 17 => 0x945fc984800e621982480e61706c1f201e68e26087e177b25b2025a85c1b18238966592025d20060
  | 8, 18 => 0x6c6d95a308e06007e560e4390e65c2025e708808701f0e65d2026307dfc96e5698a649581f98c1b
  | 8, 19 => 0x966639823085dfc1821795a178e01f8e2302001b87c392021087e5f9383969e608c1c20e61c20217
  | 8, 20 => 0x90a614788095a578421c7b2637f21098dec7f21c9465406e5d4788006e1f9865970a5491e6192260
  | 8, 21 => 0x9221f06e3047a4806e5907e6207e47922648725496a591801f96e5a0e65618238988802021707e17
  | 8, 22 => 0x9843997630970391825d9461f47a42202301b46047a21181c20e61f7b01f921c2946579763095a38
  | 8, 23 => 0x975c21801b0e64890a5d182549741f9701b98e5887060990802006d181a707e5f06e5b8c21720259
  | 8, 24 => 0x8e1fc9226106e6299080962102025e70a609766397e4e1b46d9226087e4885e108e01b07e5695e5e
  | 8, 25 => 0x7e1006c801826479a6096e5a85dfc9661791e108e25f70a4e8e25106c609761706e57926560e663
  | 8, 26 => 0x9781f9648d7b2470e4600e4392001b97a5407e5170a5869e42975c298c1f201fc9224e201ec0e65c
  | 8, 27 => 0x991a72008d479ec4786006c8079a591b61791e5f2025c9381b47a629666491c802006095c8098a64
  | 8, 28 => 0x9586d8c25979a471801b2026306dc206c399206d95e568e24907c6006c8007e10182307b11e18262
  | 8, 29 => 0x8e06096480982479665d98a6491e1706e60202177b23896e21968608408007c1b2001b69c1f8425d
  | 8, 30 => 0x47a3895a5107e5f06e4e2025695e6306dfc06c390e480921ec87dec9511e9201b07d1e97a3095dc2
  | 8, 31 => 0x4786069da7708601b6580e4608725906e56972101801f9665707c8007e1070a302024e985c290a21
  | 8, 32 => 0x2011e06e48
  | 9, 0 => 0x6d4786d4786d4791e4786d4791e4786d4791e4786d4786d1b46d4786d1b51e
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_62 roots_62 7 s ws hint
  | 1 => checkCutEntry dom_55 roots_55 9 s ws hint
  | 2 => checkCutEntry dom_31 roots_31 9 s ws hint
  | 3 => checkCutEntry dom_29 roots_29 6 s ws hint
  | 4 => checkCutEntry dom_28 roots_28 5 s ws hint
  | 5 => checkCutEntry dom_54 roots_54 6 s ws hint
  | 6 => checkCutEntry dom_43 roots_43 6 s ws hint
  | 7 => checkCutEntry dom_23 roots_23 7 s ws hint
  | 8 => checkCutEntry dom_59 roots_59 7 s ws hint
  | 9 => checkCutEntry dom_51 roots_51 6 s ws hint
  | 10 => checkCutEntry dom_27 roots_27 6 s ws hint
  | 11 => checkCutEntry dom_11 roots_11 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 10 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 10 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 0 = true)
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
private theorem z5_112 : ∀ i, 112 ≤ i → i < 117 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 112 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 117 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112)))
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
private theorem z6_432 : ∀ i, 432 ≤ i → i < 447 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 432 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 447 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208)))) (range_split (range_split (range_split z6_224 (range_split z6_240 z6_256)) (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320))) (range_split (range_split z6_336 (range_split z6_352 z6_368)) (range_split (range_split z6_384 z6_400) (range_split z6_416 z6_432)))))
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
private theorem z7_480 : ∀ i, 480 ≤ i → i < 494 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 480 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 494 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split (range_split z7_112 z7_128) (range_split z7_144 z7_160)) (range_split (range_split z7_176 z7_192) (range_split z7_208 z7_224)))) (range_split (range_split (range_split (range_split z7_240 z7_256) (range_split z7_272 z7_288)) (range_split (range_split z7_304 z7_320) (range_split z7_336 z7_352))) (range_split (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416)) (range_split (range_split z7_432 z7_448) (range_split z7_464 z7_480)))))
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
private theorem z8_160 : ∀ i, 160 ≤ i → i < 169 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 9 160 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 169 → Z 8 i = true := (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 23 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 7 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 23 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 6 → Bool) : Bool := (17501588708424557175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 0]⟩, ⟨.and, [4, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [0, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [12, 11]⟩, ⟨.or, [10, 3]⟩, ⟨.and, [7, 14]⟩, ⟨.or, [13, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_128244__k11_aux

theorem PEqualNP.Outside.V_meta_128244__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17501588708424557175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17501588708424557175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128244__k11_aux.upper, PEqualNP.Outside.V_meta_128244__k11_aux.lower⟩
